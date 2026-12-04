-- Prove2me | solution 1 for BeatingGV42.claim_4_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:07.623399+00:00
-- url     : https://prove2.me/submissions/02fbafc7-e7e9-4e95-9e5c-8fb51041384a

import Mathlib
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_92.hex_cf.Def_BeatingGV42_goppaCode
import Definitions.hex_42.hex_99.Def_BeatingGV42_degClasses
import Definitions.hex_ea.hex_8b.Def_BeatingGV42_divOf
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.A

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma mem_of_val_le_one (v : Place k F) {f : F} (hf : v.adicValuation f ≤ 1) :
    f ∈ v.toValuationSubring := by
  by_contra h
  have h0 : f ≠ 0 := fun h0 => h (h0 ▸ v.toValuationSubring.zero_mem)
  have hi : f⁻¹ ∈ v.toValuationSubring := (v.toValuationSubring.mem_or_inv_mem f).resolve_left h
  have hnu : ¬ IsUnit (⟨f⁻¹, hi⟩ : v.toValuationSubring) := by
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : f⁻¹ * (b : F) = 1 := by
      have := congrArg Subtype.val hb
      simpa using this
    have : (b : F) = f := by
      field_simp at hb'
      exact hb'
    exact h (this ▸ b.2)
  have h1 := v.adicValuation_le_one_of_mem hi
  have h2 : v.adicValuation f⁻¹ ≠ 1 := fun e =>
    hnu ((v.adicValuation_coe_eq_one_iff ⟨f⁻¹, hi⟩).mp e)
  have h3 : v.adicValuation f⁻¹ < 1 := lt_of_le_of_ne h1 h2
  rw [map_inv₀] at h3
  have hv0 : v.adicValuation f ≠ 0 := v.adicValuation_ne_zero h0
  have : (1 : WithZero (Multiplicative ℤ)) < v.adicValuation f :=
    (inv_lt_one₀ (zero_lt_iff.mpr hv0)).mp h3
  exact absurd hf (not_le.mpr this)

lemma residue_eq_zero_iff_val_lt (v : Place k F) (a : v.toValuationSubring) :
    IsLocalRing.residue v.toValuationSubring a = 0 ↔ v.adicValuation (a : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, v.adicValuation_coe,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem, v.heightOneSpectrum_asIdeal]

lemma rational_of_deg_one (v : Place k F) (hv : v.deg = 1) : v.IsRational := by
  intro x
  have h1 : (1 : v.ResidueField) ≠ 0 := one_ne_zero
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : v.ResidueField) h1).mp hv x
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc⟩

lemma evalAt_eq_zero_iff (v : Place k F) (hv : v.deg = 1) {f : F}
    (hf : v.adicValuation f ≤ 1) : v.evalAt f = 0 ↔ v.adicValuation f < 1 := by
  have hm := mem_of_val_le_one v hf
  have h := v.algebraMap_evalAt (rational_of_deg_one v hv) hm
  rw [← residue_eq_zero_iff_val_lt v ⟨f, hm⟩, ← h]
  exact (map_eq_zero (algebraMap k v.ResidueField)).symm

lemma evalAt_smul (v : Place k F) (hv : v.deg = 1) (c : k) {f : F}
    (hf : v.adicValuation f ≤ 1) : v.evalAt (c • f) = c * v.evalAt f := by
  have hmf := mem_of_val_le_one v hf
  have hr := rational_of_deg_one v hv
  have hm : c • f ∈ v.toValuationSubring := by
    rw [Algebra.smul_def]; exact mul_mem (v.algebraMap_mem' c) hmf
  have hc : (⟨c • f, hm⟩ : v.toValuationSubring) =
      algebraMap k v.toValuationSubring c * ⟨f, hmf⟩ := by
    apply Subtype.ext
    simp [Algebra.smul_def, v.coe_algebraMap]
  apply (algebraMap k v.ResidueField).injective
  rw [map_mul, v.algebraMap_evalAt hr hm, v.algebraMap_evalAt hr hmf, hc, map_mul]
  rfl

lemma val_le_one_of_mem_LSpace {D : Divisor k F} {v : Place k F} (hv : D v = 0) {f : F}
    (hf : f ∈ LSpace D) : v.adicValuation f ≤ 1 := by
  have := (mem_lSpace_iff.mp hf) v
  simpa [hv] using this

lemma degree_sum_single {N : ℕ} (P : Fin N → Place k F) (hdeg : ∀ i, (P i).deg = 1)
    (Z : Finset (Fin N)) :
    Divisor.degree (∑ i ∈ Z, Finsupp.single (P i) (1:ℤ)) = Z.card := by
  rw [map_sum]
  simp [Divisor.degree_single, hdeg]

/-- Principal divisors have degree zero, hence degree factors through `Pic`. -/
lemma degree_principal [HasPrincipalDivisors k F] {D : Divisor k F}
    (hD : D ∈ Divisor.principal (K := k) (F := F)) : Divisor.degree D = 0 := by
  obtain ⟨f, hf, h⟩ := hD
  obtain ⟨E, hE, hd⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf
  have : D = E := Finsupp.ext fun v => by rw [h v, hE v]
  rw [this, hd]

lemma degree_eq_of_mk_eq [HasPrincipalDivisors k F] {D E : Divisor k F}
    (h : (QuotientAddGroup.mk D : Pic k F) = QuotientAddGroup.mk E) :
    Divisor.degree D = Divisor.degree E := by
  have := degree_principal (QuotientAddGroup.eq.mp h)
  rw [map_add, map_neg] at this
  omega

lemma degree_of_mem_degClasses [HasPrincipalDivisors k F] {m : ℤ} {G : Divisor k F} {γ : Pic k F}
    (hγ : γ ∈ degClasses k F m) (h : (QuotientAddGroup.mk G : Pic k F) = γ) :
    Divisor.degree G = m := by
  obtain ⟨E, hE, hEγ⟩ := hγ
  rw [← hE]
  exact degree_eq_of_mk_eq (h.trans hEγ.symm)

lemma divOf_apply [HasPrincipalDivisors k F] {f : F} (hf : f ≠ 0) (v : Place k F) :
    divOf (k := k) f v = v.ord f := by
  unfold divOf
  rw [dif_neg hf]
  exact (Classical.choose_spec (HasPrincipalDivisors.exists_divisor (K := k) f hf)).1 v

lemma degree_divOf [HasPrincipalDivisors k F] {f : F} (hf : f ≠ 0) :
    Divisor.degree (divOf (k := k) f) = 0 := by
  unfold divOf
  rw [dif_neg hf]
  exact (Classical.choose_spec (HasPrincipalDivisors.exists_divisor (K := k) f hf)).2

lemma divOf_principal [HasPrincipalDivisors k F] {f : F} (hf : f ≠ 0) :
    divOf (k := k) f ∈ Divisor.principal (K := k) (F := F) :=
  ⟨f, hf, fun v => divOf_apply hf v⟩

end BeatingGV42.Dev.A
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42

theorem chk_claim_4_4 (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F] (hC : ConstantsAreBase k F)
    {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P) (hdeg : ∀ i, (P i).deg = 1)
    (m : ℕ) (hm : 2 * (genusFF k F : ℤ) - 2 < m) (hmN : m < N)
    (G : Pic k F → Divisor k F)
    (hG : ∀ γ ∈ degClasses k F m, (QuotientAddGroup.mk (G γ) : Pic k F) = γ ∧ ∀ i, G γ (P i) = 0)
    (S : Finset (Fin N)) (hS : 1 ≤ S.card) :
    let U : Set (F × Pic k F) := {x | x.2 ∈ degClasses k F m ∧ x.1 ∈ LSpace (G x.2) ∧
      ∀ i, ((P i).evalAt x.1 ≠ 0 ↔ i ∈ S)}
    let H : Set (Divisor k F) := {E | 0 ≤ E ∧ Divisor.degree E = (m : ℤ) - N + S.card ∧
      ∀ i ∈ S, E (P i) = 0}
    let Φ : F × Pic k F → Divisor k F := fun x =>
      divOf x.1 + G x.2 - ∑ i ∈ Sᶜ, Finsupp.single (P i) 1
    (∀ x ∈ U, Φ x ∈ H) ∧ ∀ E ∈ H, Nat.card {x : F × Pic k F // x ∈ U ∧ Φ x = E} = Nat.card k - 1 := by
  classical
  intro U H Φ
  have hne : ∀ x ∈ U, x.1 ≠ 0 := by
    rintro ⟨f, γ⟩ ⟨_, _, h3⟩ h0
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have h := (h3 i).mpr hi
    apply h
    have h0' : f = 0 := h0
    have := BeatingGV42.Dev.A.evalAt_smul (k := k) (P i) (hdeg i) 0 (f := (0:F)) (by simp)
    simp only [zero_smul, zero_mul] at this
    rw [h0']; exact this
  have hsum : ∀ j, (∑ i ∈ Sᶜ, Finsupp.single (P i) (1:ℤ)) (P j) = if j ∈ S then 0 else 1 := by
    intro j
    rw [Finsupp.finsetSum_apply]
    split_ifs with hj
    · refine Finset.sum_eq_zero fun i hi => ?_
      exact Finsupp.single_eq_of_ne fun e => (Finset.mem_compl.mp hi) (hP e ▸ hj)
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        exact Finsupp.single_eq_of_ne fun e => hij (hP e).symm
      · exact fun h => absurd (Finset.mem_compl.mpr hj) h
  have hsum' : ∀ v : Place k F, (∀ j, v ≠ P j) →
      (∑ i ∈ Sᶜ, Finsupp.single (P i) (1:ℤ)) v = 0 := by
    intro v hv
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (hv i)
  have hdegsum : Divisor.degree (∑ i ∈ Sᶜ, Finsupp.single (P i) (1:ℤ)) = (N:ℤ) - S.card := by
    rw [BeatingGV42.Dev.A.degree_sum_single P hdeg, Finset.card_compl, Fintype.card_fin]
    have : S.card ≤ N := by simpa using Finset.card_le_univ S
    omega
  have hev : ∀ (v : Place k F), v.deg = 1 → ∀ f : F, f ≠ 0 → v.adicValuation f ≤ 1 →
      (v.evalAt f = 0 ↔ 1 ≤ v.ord f) := by
    intro v hv f hf hle
    rw [BeatingGV42.Dev.A.evalAt_eq_zero_iff v hv hle, v.adicValuation_eq_exp_neg_ord hf,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hord0 : ∀ (v : Place k F) (f : F), f ≠ 0 → v.adicValuation f ≤ 1 → 0 ≤ v.ord f := by
    intro v f hf hle
    exact (v.adicValuation_le_one_iff.mp hle).resolve_left hf
  constructor
  · rintro ⟨f, γ⟩ hx
    have hf0 : f ≠ 0 := hne _ hx
    obtain ⟨hγ, hfL, h3⟩ := hx
    obtain ⟨hmk, hGP⟩ := hG γ hγ
    have hΦ : ∀ v, Φ (f, γ) v = v.ord f + G γ v - (∑ i ∈ Sᶜ, Finsupp.single (P i) (1:ℤ)) v := by
      intro v
      simp only [Φ, Finsupp.sub_apply, Finsupp.add_apply, BeatingGV42.Dev.A.divOf_apply hf0]
    have hL : ∀ v : Place k F, -G γ v ≤ v.ord f :=
      (mem_lSpace_iff_ord.mp hfL).resolve_left hf0
    have hle : ∀ i, (P i).adicValuation f ≤ 1 := fun i =>
      BeatingGV42.Dev.A.val_le_one_of_mem_LSpace (hGP i) hfL
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rw [Finsupp.coe_zero, Pi.zero_apply, hΦ]
      by_cases hv : ∃ j, v = P j
      · obtain ⟨j, rfl⟩ := hv
        rw [hsum, hGP]
        split_ifs with hj
        · have := hord0 (P j) f hf0 (hle j)
          omega
        · have h0 : (P j).evalAt f = 0 := by
            by_contra h
            exact hj ((h3 j).mp h)
          have := (hev (P j) (hdeg j) f hf0 (hle j)).mp h0
          omega
      · rw [hsum' v (fun j e => hv ⟨j, e⟩)]
        have := hL v
        omega
    · simp only [Φ]
      rw [map_sub, map_add, BeatingGV42.Dev.A.degree_divOf hf0, hdegsum,
        BeatingGV42.Dev.A.degree_of_mem_degClasses hγ hmk]
      omega
    · intro i hi
      rw [hΦ, hsum, if_pos hi, hGP]
      have h0 : (P i).evalAt f ≠ 0 := (h3 i).mpr hi
      have h1 := hord0 (P i) f hf0 (hle i)
      have h2 : ¬ 1 ≤ (P i).ord f := fun h => h0 ((hev (P i) (hdeg i) f hf0 (hle i)).mpr h)
      omega
  · intro E hE
    obtain ⟨hE0, hEd, hES⟩ := hE
    set E' := E + ∑ i ∈ Sᶜ, Finsupp.single (P i) (1:ℤ) with hE'
    have hE'd : Divisor.degree E' = m := by
      rw [hE', map_add, hEd, hdegsum]; omega
    set γ0 : Pic k F := QuotientAddGroup.mk E' with hγ0
    have hγ0m : γ0 ∈ degClasses k F m := ⟨E', hE'd, rfl⟩
    obtain ⟨hmk, hGP⟩ := hG γ0 hγ0m
    have hpr : E' - G γ0 ∈ Divisor.principal (K := k) (F := F) := by
      have := QuotientAddGroup.eq.mp (hmk.trans hγ0)
      rwa [neg_add_eq_sub] at this
    obtain ⟨h, hh0, hh⟩ := hpr
    have hE'v : ∀ v : Place k F, E' v = v.ord h + G γ0 v := by
      intro v
      have := hh v
      rw [Finsupp.sub_apply] at this
      omega
    have hE'0 : ∀ v : Place k F, 0 ≤ E' v := by
      intro v
      have h1 : (0:ℤ) ≤ E v := hE0 v
      have h2 : (0:ℤ) ≤ (∑ i ∈ Sᶜ, Finsupp.single (P i) (1:ℤ)) v := by
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_nonneg fun i _ =>
          (Finsupp.single_nonneg.mpr (zero_le_one' ℤ) : (0 : Divisor k F) ≤ _) v
      rw [hE', Finsupp.add_apply]
      omega
    have hunit : ∀ (v : Place k F) (a : k), a ≠ 0 → v.ord (algebraMap k F a) = 0 := by
      intro v a ha
      have haF : algebraMap k F a ≠ 0 := (map_ne_zero _).mpr ha
      have h1 := hord0 v _ haF (v.adicValuation_algebraMap_le_one a)
      have h2 := hord0 v _ (inv_ne_zero haF) (by
        rw [← map_inv₀]; exact v.adicValuation_algebraMap_le_one _)
      rw [v.ord_inv] at h2
      omega
    have haord : ∀ (a : k), a ≠ 0 → ∀ v : Place k F, v.ord (a • h) = v.ord h := by
      intro a ha v
      rw [Algebra.smul_def, v.ord_mul ((map_ne_zero _).mpr ha) hh0, hunit v a ha, zero_add]
    have hah0 : ∀ a : k, a ≠ 0 → a • h ≠ 0 := fun a ha => smul_ne_zero ha hh0
    have hhL : h ∈ LSpace (G γ0) := by
      rw [mem_lSpace_iff_ord]
      right
      intro v
      have := hE'v v
      have := hE'0 v
      omega
    have hhle : ∀ i, (P i).adicValuation h ≤ 1 := fun i =>
      BeatingGV42.Dev.A.val_le_one_of_mem_LSpace (hGP i) hhL
    have hhev : ∀ i, (P i).evalAt h ≠ 0 ↔ i ∈ S := by
      intro i
      have hE'i : E' (P i) = (P i).ord h := by rw [hE'v, hGP, add_zero]
      have hE'i' : E' (P i) = E (P i) + if i ∈ S then 0 else 1 := by
        rw [hE', Finsupp.add_apply, hsum]
      rw [Ne, hev (P i) (hdeg i) h hh0 (hhle i), ← hE'i, hE'i']
      constructor
      · intro hc
        by_contra hi
        rw [if_neg hi] at hc
        have : (0:ℤ) ≤ E (P i) := hE0 (P i)
        omega
      · intro hi
        rw [if_pos hi, hES i hi]
        omega
    have hmemU : ∀ a : k, a ≠ 0 → (a • h, γ0) ∈ U ∧ Φ (a • h, γ0) = E := by
      intro a ha
      refine ⟨⟨hγ0m, (LSpace (G γ0)).smul_mem a hhL, fun i => ?_⟩, ?_⟩
      · show (P i).evalAt (a • h) ≠ 0 ↔ i ∈ S
        rw [BeatingGV42.Dev.A.evalAt_smul (P i) (hdeg i) a (hhle i), ← hhev i]
        exact ⟨fun hc e => hc (by rw [e, mul_zero]), fun hc => mul_ne_zero ha hc⟩
      · ext v
        simp only [Φ, Finsupp.sub_apply, Finsupp.add_apply,
          BeatingGV42.Dev.A.divOf_apply (hah0 a ha), haord a ha]
        have := hE'v v
        rw [hE', Finsupp.add_apply] at this
        omega
    let e : kˣ → {x : F × Pic k F // x ∈ U ∧ Φ x = E} := fun a =>
      ⟨((a:k) • h, γ0), hmemU a a.ne_zero⟩
    have he : Function.Bijective e := by
      constructor
      · intro a b hab
        have h1 := congrArg (fun x => x.1.1) hab
        exact Units.ext (smul_left_injective k hh0 h1)
      · rintro ⟨⟨f, γ⟩, hx, hΦx⟩
        have hf0 : f ≠ 0 := hne _ hx
        obtain ⟨hγ, hfL, _⟩ := hx
        obtain ⟨hmk1, _⟩ := hG γ hγ
        have hfE : divOf (k := k) f + G γ = E' := by
          rw [hE', ← hΦx]
          simp only [Φ, sub_add_cancel]
        have hγγ : γ = γ0 := by
          rw [← hmk1, hγ0, ← hfE, QuotientAddGroup.mk_add]
          have hz : (QuotientAddGroup.mk (divOf (k := k) f) : Pic k F) = 0 :=
            (QuotientAddGroup.eq_zero_iff _).mpr (BeatingGV42.Dev.A.divOf_principal hf0)
          rw [hz, zero_add]
        subst hγγ
        have hfh : ∀ v : Place k F, v.ord f = v.ord h := by
          intro v
          have h1 := congrArg (fun D : Divisor k F => D v) hfE
          simp only [Finsupp.add_apply, BeatingGV42.Dev.A.divOf_apply hf0] at h1
          have := hE'v v
          omega
        have hq0 : f / h ≠ 0 := div_ne_zero hf0 hh0
        have hq : f / h ∈ LSpace (0 : Divisor k F) := by
          rw [mem_lSpace_iff_ord]
          right
          intro v
          rw [div_eq_mul_inv, v.ord_mul hf0 (inv_ne_zero hh0), v.ord_inv, hfh]
          simp
        rw [show LSpace (0 : Divisor k F) = LinearMap.range (Algebra.linearMap k F) from hC] at hq
        obtain ⟨a, ha⟩ := hq
        have ha' : algebraMap k F a = f / h := ha
        have ha0 : a ≠ 0 := by
          rintro rfl
          rw [map_zero] at ha'
          exact hq0 ha'.symm
        refine ⟨Units.mk0 a ha0, ?_⟩
        apply Subtype.ext
        show (a • h, γ0) = (f, γ0)
        rw [Algebra.smul_def, ha', div_mul_cancel₀ _ hh0]
    rw [← Nat.card_eq_of_bijective e he, Nat.card_units]

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_claim_4_4 := @BeatingGV42.chk_claim_4_4
