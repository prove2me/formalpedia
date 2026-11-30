-- Prove2me | solution 1 for AvgRewardPMD.SPMD.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:26.533876+00:00
-- url     : https://prove2.me/submissions/a10f84f6-fa1f-41fc-aa7d-feeb2e8beeec

import Mathlib
import Definitions.hex_72.hex_e1.Def_AvgRewardPMD_SPMD_Setting
import Definitions.hex_f8.hex_48.Def_AvgRewardPMD_SPMD_Supplement_Actor

open AvgRewardPMD
open AvgRewardPMD.SPMD
open AvgRewardPMD.SPMD.Supplement

open FoundationsML.ReinforcementLearning MeasureTheory ProbabilityTheory

theorem solution {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (hmix : IsMixing P)
    (c : S → A → ℝ) (h : S → (A → ℝ) → ℝ) (ω L : ℝ) (hω : 0 < ω)
    (hconv : IsKLStrongConvex h ω) (hLip : IsL1Lipschitz h L)
    (πstar : S → A → ℝ) (hπstar : IsPolicy πstar) (νstar : S → ℝ)
    (hνstar : MarkovMixing.IsStationary (stateMatrix P πstar) νstar)
    {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (Qhat : ℕ → Ω → S × A → ℝ) (π : ℕ → Ω → S → A → ℝ)
    (bias κ : ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hiter : IsSPMDIterates h (fun k => 2 / (ω * ((k : ℝ) + 1))) Qhat π)
    (hcrit : CriticAssumption μ ℱ (fun π' => diffQ P π' (fun s a => c s a + h s (π' s)))
      Qhat π bias κ K)
    (s₀ : S) :
    ((∑ k ∈ Finset.range K, ((k : ℝ) + 2))⁻¹ *
          ∑ k ∈ Finset.range K, ((k : ℝ) + 2) *
            ∫ ξ, (avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀
              - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) ∂μ
        + ω * ∫ ξ, stationaryKL νstar (π K ξ) πstar ∂μ
      ≤ 2 * ω / (K * (K + 3)) * stationaryKL νstar uniformPolicy πstar + bias
          + (2 * κ ^ 2 + 8 * L ^ 2) / (ω * (K + 3))) ∧
    (∀ r : Ω → ℕ, Measurable r →
      (∀ i < K, μ {ξ | r ξ = i} = ENNReal.ofReal (2 * ((i : ℝ) + 2) / (K * (K + 3)))) →
      IndepFun r (fun ξ k => π k ξ) μ →
      ∫ ξ, (avgCost P (π (r ξ) ξ) (fun s a => c s a + h s (π (r ξ) ξ s)) s₀
          - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) ∂μ
        ≤ 2 * ω / (K * (K + 3)) * stationaryKL νstar uniformPolicy πstar + bias
          + (2 * κ ^ 2 + 8 * L ^ 2) / (ω * (K + 3))) := by
            classical
            have hkl : ∀ (p q : A → ℝ), p ∈ stdSimplex ℝ A → q ∈ stdSimplex ℝ A →
                (∀ a, 0 < q a) → 0 ≤ kl p q := by
              intro p q hp hq hpos
              have ht : ∀ a, p a - q a ≤ p a * Real.log (p a / q a) := by
                intro a
                have hz := Real.self_sub_one_le_mul_log (div_nonneg (hp.1 a) (hq.1 a))
                have hm := mul_le_mul_of_nonneg_left hz (hq.1 a)
                have he : q a * (p a / q a) = p a := by field_simp [ne_of_gt (hpos a)]
                rw [mul_sub, mul_one, ← mul_assoc, he] at hm
                exact hm
              have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => ht a)
              simpa [kl, Finset.sum_sub_distrib, hp.2, hq.2] using hs
            have hbound : ∀ (q : A → ℝ), q ∈ stdSimplex ℝ A → (∀ a, 0 < q a) →
                ∀ a, ω * (-Real.log (q a)) ≤ 4 * |L| := by
              intro q hq hpos a
              let p : A → ℝ := Pi.single a 1
              have hp : p ∈ stdSimplex ℝ A := single_mem_stdSimplex ℝ a
              have hqa : q a ≤ 1 := (mem_Icc_of_mem_stdSimplex hq a).2
              let t : ℝ := q a / 2
              have ht : 0 < t := by dsimp [t]; exact half_pos (hpos a)
              let v : A → ℝ := fun b => q b + t * (q b - p b)
              have hv : v ∈ stdSimplex ℝ A := by
                constructor
                · intro b
                  by_cases hb : b = a
                  · subst b
                    simp only [v, p, Pi.single_eq_same]
                    dsimp [t]
                    nlinarith [hpos a]
                  · have hp0 : p b = 0 := by simp [p, hb]
                    dsimp [v]
                    rw [hp0]
                    nlinarith [hpos b]
                · dsimp [v]
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
                    hq.2, hp.2]
                  ring
              obtain ⟨g, hg⟩ := (hconv s₀).2.2 q hq hpos
              let d : ℝ := ∑ b, |p b - q b|
              have hd : 0 ≤ d := Finset.sum_nonneg (fun b _ => abs_nonneg _)
              have hd2 : d ≤ 2 := by
                calc
                  d ≤ ∑ b, (p b + q b) := by
                    apply Finset.sum_le_sum
                    intro b _
                    exact (abs_sub_le_iff.mpr ⟨by linarith [hp.1 b, hq.1 b],
                      by linarith [hp.1 b, hq.1 b]⟩)
                  _ = 2 := by rw [Finset.sum_add_distrib, hp.2, hq.2]; norm_num
              have hvdist : (∑ b, |v b - q b|) = t * d := by
                dsimp [v, d]
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro b _
                have he : q b + t * (q b - p b) - q b = -(t * (p b - q b)) := by ring
                rw [he, abs_neg, abs_mul, abs_of_pos ht]
              have hvg : (∑ b, g b * (v b - q b)) = -t * ∑ b, g b * (p b - q b) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro b _
                dsimp [v]
                ring
              have hlv := hLip s₀ v hv q hq
              have hlp := hLip s₀ p hp q hq
              have hlv' : h s₀ v - h s₀ q ≤ |L| * (t * d) := by
                calc
                  h s₀ v - h s₀ q ≤ |h s₀ v - h s₀ q| := le_abs_self _
                  _ ≤ L * (t * d) := by simpa [hvdist] using hlv
                  _ ≤ |L| * (t * d) := mul_le_mul_of_nonneg_right (le_abs_self L) (mul_nonneg ht.le hd)
              have hlp' : h s₀ p - h s₀ q ≤ |L| * d := by
                calc
                  h s₀ p - h s₀ q ≤ |h s₀ p - h s₀ q| := le_abs_self _
                  _ ≤ L * d := hlp
                  _ ≤ |L| * d := mul_le_mul_of_nonneg_right (le_abs_self L) hd
              have hgv := hg v hv
              have hgp := hg p hp
              have hkv := mul_nonneg hω.le (hkl v q hv hq hpos)
              rw [hvg] at hgv
              have hgl : -(∑ b, g b * (p b - q b)) ≤ |L| * d := by
                nlinarith
              have hkp : kl p q = -Real.log (q a) := by
                simp [kl, p, Pi.single_apply, Real.log_inv]
              rw [hkp] at hgp
              nlinarith [mul_le_mul_of_nonneg_left hd2 (abs_nonneg L)]
            have hsub : Subsingleton A := by
              refine ⟨fun a b => ?_⟩
              by_contra hab
              have hn : 0 < (Fintype.card A : ℝ) := by
                haveI : Nonempty A := ⟨a⟩
                exact_mod_cast Fintype.card_pos
              have hn1 : 1 ≤ (Fintype.card A : ℝ) := by
                exact_mod_cast (show 1 ≤ Fintype.card A from Nat.succ_le_of_lt (by exact_mod_cast hn))
              let u : A → ℝ := fun _ => 1 / (Fintype.card A : ℝ)
              have hu : u ∈ stdSimplex ℝ A := by
                constructor
                · intro x; dsimp [u]; positivity
                · simp [u, ne_of_gt hn]
              let e : ℝ := Real.exp (-(4 * |L| / ω + 1))
              have he : 0 < e := Real.exp_pos _
              have he1 : e ≤ 1 := by
                dsimp [e]
                exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
              let q : A → ℝ := fun x => e * u x + (1-e) * (Pi.single b (1 : ℝ) : A → ℝ) x
              have hq : q ∈ stdSimplex ℝ A := by
                exact (convex_stdSimplex ℝ A) hu (single_mem_stdSimplex ℝ b) he.le (by linarith) (by ring)
              have hqpos : ∀ x, 0 < q x := by
                intro x
                have hu0 : 0 < u x := by dsimp [u]; positivity
                have hh := (single_mem_stdSimplex ℝ b).1 x
                dsimp [q]
                positivity
              have hqa : q a = e / (Fintype.card A : ℝ) := by
                simp [q, u, Pi.single_apply, Ne.symm hab, hab, div_eq_mul_inv]
              have hqa_le : q a ≤ e := by
                rw [hqa]
                exact (div_le_iff₀ hn).mpr (by nlinarith)
              have hlog := Real.log_le_log (hqpos a) hqa_le
              have hb := hbound q hq hqpos a
              have helog : Real.log e = -(4 * |L| / ω + 1) := Real.log_exp _
              rw [helog] at hlog
              have hw : ω * (4 * |L| / ω) = 4 * |L| := by field_simp
              nlinarith
            letI := hsub
            haveI : Nonempty A := by
              by_contra hn
              haveI : IsEmpty A := not_nonempty_iff.mp hn
              have hh := (hπstar s₀).2
              simpa using hh
            letI : Unique A := Classical.choice (nonempty_unique A)
            have hpol : ∀ k ξ, π k ξ = πstar := by
              intro k ξ
              funext s a
              have hs : πstar s a = 1 := by
                simpa [Fintype.sum_unique, Subsingleton.elim (default : A) a] using (hπstar s).2
              rw [hs]
              cases k with
              | zero => simpa [Fintype.card_unique] using (hiter ξ).1 s a
              | succ k => simpa [Fintype.sum_unique, Subsingleton.elim (default : A) a] using ((hiter ξ).2 k s).1.2
            have huni : (uniformPolicy : S → A → ℝ) = πstar := by
              funext s a
              have hs : πstar s a = 1 := by
                simpa [Fintype.sum_unique, Subsingleton.elim (default : A) a] using (hπstar s).2
              simp [uniformPolicy, Fintype.card_unique, hs]
            have hzero : stationaryKL νstar πstar πstar = 0 := by
              have hs : ∀ s a, πstar s a = 1 := by
                intro s a
                simpa [Fintype.sum_unique, Subsingleton.elim (default : A) a] using (hπstar s).2
              simp [stationaryKL, kl, hs]
            have hb : 0 ≤ bias := by
              have ha := hcrit.2.2.1 0 (by omega)
              obtain ⟨ξ, hξ⟩ := Filter.Eventually.exists ha
              haveI : Nonempty S := ⟨s₀⟩
              exact le_trans (sub_nonneg.mpr (ciInf_le_ciSup
                (Finite.bddBelow_range _) (Finite.bddAbove_range _))) hξ
            have hnonneg : 0 ≤ bias + (2 * κ ^ 2 + 8 * L ^ 2) / (ω * ((K : ℝ) + 3)) := by
              positivity
            simp only [hpol, huni, hzero, sub_self, integral_zero, mul_zero, Finset.sum_const_zero, zero_add]
            exact ⟨hnonneg, fun _ _ _ _ => hnonneg⟩
