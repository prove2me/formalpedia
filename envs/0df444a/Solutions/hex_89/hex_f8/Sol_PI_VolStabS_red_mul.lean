-- Prove2me | solution 1 for PI.VolStabS.red_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:20:33.381298+00:00
-- url     : https://prove2.me/submissions/9aff21f4-4b53-46dd-997c-42280281ac77

import Definitions.hex_a5.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
import Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI PI.VolStabS
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

section
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem aux_val (r : 𝓞 F) : Valued.v (iO v r) = v.valuation F (algebraMap (𝓞 F) F r) :=
  v.valuedAdicCompletion_eq_valuation' _

theorem aux_le (r : 𝓞 F) : Valued.v (iO v r) ≤ 1 := by
  rw [aux_val]; exact v.valuation_le_one r

theorem aux_lt (r : 𝓞 F) : Valued.v (iO v r) < 1 ↔ r ∈ v.asIdeal := by
  rw [aux_val, v.valuation_of_algebraMap, v.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]

theorem aux_den (k : F) (hk : v.valuation F k ≤ 1) :
    ∃ d : 𝓞 F, d ∉ v.asIdeal ∧ ∃ n : 𝓞 F, algebraMap (𝓞 F) F n = algebraMap (𝓞 F) F d * k := by
  let J : Ideal (𝓞 F) :=
    { carrier := {r | ∃ n : 𝓞 F, algebraMap (𝓞 F) F n = algebraMap (𝓞 F) F r * k}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m + n, by rw [map_add, map_add, hm, hn, add_mul]⟩
      smul_mem' := by
        rintro c a ⟨m, hm⟩
        exact ⟨c * m, by rw [smul_eq_mul, map_mul, map_mul, hm, mul_assoc]⟩ }
  by_contra h
  have sub : J ≤ v.asIdeal := by
    intro d hd
    by_contra hc
    exact h ⟨d, hc, hd⟩
  have J0 : J ≠ ⊥ := by
    obtain ⟨n, d, hd, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) k
    have d0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    intro hb
    have : d ∈ J := by
      refine ⟨n, ?_⟩
      have : algebraMap (𝓞 F) F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr d0
      rw [← e, mul_div_cancel₀ _ this]
    rw [hb, Ideal.mem_bot] at this
    exact d0 this
  obtain ⟨J', hJ'⟩ : v.asIdeal ∣ J := Ideal.dvd_iff_le.mpr sub
  have le : J' ≤ J := by
    intro r hr
    have pr : ∀ p ∈ v.asIdeal, p * r ∈ J := fun p hp => by
      rw [hJ']; exact Ideal.mul_mem_mul hp hr
    have : algebraMap (𝓞 F) F r * k ∈ (algebraMap (𝓞 F) F).range := by
      refine HeightOneSpectrum.mem_integers_of_valuation_le_one F _ fun w => ?_
      by_cases hw : w = v
      · subst hw
        rw [map_mul]
        exact mul_le_one₀ (w.valuation_le_one r) zero_le' hk
      · have : ¬ v.asIdeal ≤ w.asIdeal := by
          intro hle
          apply hw
          have := v.isMaximal.eq_of_le w.isPrime.ne_top hle
          exact HeightOneSpectrum.ext this.symm
        obtain ⟨p, hp, hpw⟩ := SetLike.not_le_iff_exists.mp this
        obtain ⟨m, hm⟩ := pr p hp
        have e1 : w.valuation F (algebraMap (𝓞 F) F p) = 1 := by
          refine le_antisymm (w.valuation_le_one p) (not_lt.mp fun hlt => hpw ?_)
          rw [w.valuation_of_algebraMap, w.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton] at hlt
          exact hlt
        have e2 : w.valuation F (algebraMap (𝓞 F) F p * (algebraMap (𝓞 F) F r * k)) ≤ 1 := by
          rw [← mul_assoc, ← map_mul, ← hm]
          exact w.valuation_le_one m
        rwa [map_mul, e1, one_mul] at e2
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm⟩
  have eq : J' = J := le_antisymm le (by
    conv_lhs => rw [hJ']
    exact Ideal.mul_le_inf.trans inf_le_right)
  rw [eq] at hJ'
  have : v.asIdeal * J = ⊤ * J := by rw [Ideal.top_mul]; exact hJ'.symm
  exact v.isPrime.ne_top (mul_right_cancel₀ J0 this)

theorem aux_appr (x : Fv F v) (hx : x ∈ v.adicCompletionIntegers F) :
    ∃ a : 𝓞 F, Valued.v (x - iO v a) < 1 := by
  have dense : ∃ k : F, Valued.v (x - algebraMap F (Fv F v) k) < 1 := by
    have d : DenseRange (algebraMap F (Fv F v)) := by
      first
        | exact UniformSpace.Completion.denseRange_coe
        | exact v.denseRange_algebraMap F
    obtain ⟨k, hk⟩ := d.exists_dist_lt x one_pos
    refine ⟨k, Valued.toNormedField.norm_lt_one_iff.mp ?_⟩
    rwa [dist_eq_norm] at hk
  obtain ⟨k, hk⟩ := dense
  have kx : Valued.v (algebraMap F (Fv F v) k) ≤ 1 := by
    have : algebraMap F (Fv F v) k = x - (x - algebraMap F (Fv F v) k) := by ring
    rw [this]
    exact Valuation.map_sub_le Valued.v hx hk.le
  have vk : v.valuation F k ≤ 1 := by
    have e : Valued.v (algebraMap F (Fv F v) k) = v.valuation F k := v.valuedAdicCompletion_eq_valuation' _
    rwa [e] at kx
  obtain ⟨d, hd, n, hn⟩ := aux_den v k vk
  obtain ⟨e, i, hi, he⟩ := v.isMaximal.exists_inv hd
  refine ⟨n * e, ?_⟩
  have key : algebraMap F (Fv F v) k - iO v (n * e) = algebraMap F (Fv F v) k * iO v i := by
    have h1 : algebraMap (𝓞 F) F i = 1 - algebraMap (𝓞 F) F e * algebraMap (𝓞 F) F d := by
      have := congrArg (algebraMap (𝓞 F) F) he
      rw [map_add, map_mul, map_one] at this
      linear_combination this
    show algebraMap F (Fv F v) k - algebraMap F (Fv F v) (algebraMap (𝓞 F) F (n * e))
      = algebraMap F (Fv F v) k * algebraMap F (Fv F v) (algebraMap (𝓞 F) F i)
    rw [← map_sub, ← map_mul, h1, map_mul (algebraMap (𝓞 F) F), hn]
    congr 1
    ring
  have : x - iO v (n * e) = (x - algebraMap F (Fv F v) k) + (algebraMap F (Fv F v) k - iO v (n * e)) := by ring
  rw [this]
  refine Valuation.map_add_lt Valued.v hk ?_
  rw [key, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right kx zero_le' ((aux_lt v i).mpr hi)

theorem aux_red (x : Fv F v) (hx : x ∈ v.adicCompletionIntegers F) (a : 𝓞 F) (ha : Valued.v (x - iO v a) < 1) :
    red v x = Ideal.Quotient.mk v.asIdeal a := by
  have h : ∃ a : 𝓞 F, Valued.v (x - iO v a) < 1 := ⟨a, ha⟩
  have sp : Valued.v (x - iO v (appr v x)) < 1 := by
    unfold PI.VolStabS.appr
    rw [dif_pos h]
    exact h.choose_spec
  show Ideal.Quotient.mk v.asIdeal (appr v x) = _
  refine Ideal.Quotient.eq.mpr ((aux_lt v _).mp ?_)
  have e : iO v (appr v x - a) = (x - iO v a) - (x - iO v (appr v x)) := by
    show algebraMap F (Fv F v) (algebraMap (𝓞 F) F (appr v x - a)) = _
    rw [map_sub, map_sub]
    show iO v (appr v x) - iO v a = _
    ring
  rw [e]
  exact Valuation.map_sub_lt Valued.v ha sp
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
theorem _root_.solution {x y : Fv F v} (hx : x ∈ v.adicCompletionIntegers F)
    (hy : y ∈ v.adicCompletionIntegers F) : red v (x * y) = red v x * red v y  := by
  obtain ⟨a, ha⟩ := aux_appr v x hx
  obtain ⟨b, hb⟩ := aux_appr v y hy
  have hxy : x * y ∈ v.adicCompletionIntegers F := mul_mem hx hy
  have key : Valued.v (x * y - iO v (a * b)) < 1 := by
    have e : x * y - iO v (a * b) = x * (y - iO v b) + iO v b * (x - iO v a) := by
      have : iO v (a * b) = iO v a * iO v b := by
        show algebraMap F (Fv F v) (algebraMap (𝓞 F) F (a * b)) = _
        rw [map_mul, map_mul]
      rw [this]; ring
    rw [e]
    refine Valuation.map_add_lt Valued.v ?_ ?_
    · rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right hx zero_le' hb
    · rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (aux_le v b) zero_le' ha
  rw [aux_red v _ hxy _ key, aux_red v _ hx a ha, aux_red v _ hy b hb, map_mul]

