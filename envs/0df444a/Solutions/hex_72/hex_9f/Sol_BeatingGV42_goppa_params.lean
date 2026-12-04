-- Prove2me | solution 1 for BeatingGV42.goppa_params
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:18.029336+00:00
-- url     : https://prove2.me/submissions/02eaf221-97f5-4da3-a1f0-f2f5519e803b

import Mathlib
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_92.hex_cf.Def_BeatingGV42_goppaCode
import Definitions.hex_42.hex_99.Def_BeatingGV42_degClasses
import Definitions.hex_ea.hex_8b.Def_BeatingGV42_divOf
import Theorems.hex_b3.hex_f1.Thm_AlgebraicCurve_exists_weilCanonical_riemannRoch
import Theorems.hex_5c.hex_f8.Thm_AlgebraicCurve_ell_eq_zero_of_degree_neg
import Theorems.hex_29.hex_99.Thm_AlgebraicCurve_finiteDimensional_lSpace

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

lemma evalAt_add (v : Place k F) (hv : v.deg = 1) {f g : F}
    (hf : v.adicValuation f ≤ 1) (hg : v.adicValuation g ≤ 1) :
    v.evalAt (f + g) = v.evalAt f + v.evalAt g := by
  have hmf := mem_of_val_le_one v hf
  have hmg := mem_of_val_le_one v hg
  have hr := rational_of_deg_one v hv
  apply (algebraMap k v.ResidueField).injective
  rw [map_add, v.algebraMap_evalAt hr hmf, v.algebraMap_evalAt hr hmg,
    v.algebraMap_evalAt hr (add_mem hmf hmg), ← map_add]
  rfl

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

/-- Evaluation on `L(G)` as a linear map. -/
noncomputable def evL {N : ℕ} (P : Fin N → Place k F) (hdeg : ∀ i, (P i).deg = 1)
    (G : Divisor k F) (hG : ∀ i, G (P i) = 0) : LSpace G →ₗ[k] (Fin N → k) where
  toFun f := evalVec P (f : F)
  map_add' f g := by
    funext i
    exact evalAt_add (P i) (hdeg i) (val_le_one_of_mem_LSpace (hG i) f.2)
      (val_le_one_of_mem_LSpace (hG i) g.2)
  map_smul' c f := by
    funext i
    exact evalAt_smul (P i) (hdeg i) c (val_le_one_of_mem_LSpace (hG i) f.2)

lemma goppa_eq_range {N : ℕ} (P : Fin N → Place k F) (hdeg : ∀ i, (P i).deg = 1)
    (G : Divisor k F) (hG : ∀ i, G (P i) = 0) :
    goppaCode P G = LinearMap.range (evL P hdeg G hG) := by
  have : evalVec P '' (LSpace G : Set F) = (LinearMap.range (evL P hdeg G hG) : Set _) := by
    ext c
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
    · rintro ⟨⟨f, hf⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
  unfold goppaCode
  rw [this, Submodule.span_eq]

/-- A function in `L(G)` vanishing at the places of `Z` lies in `L(G - ∑_{Z} P_i)`. -/
lemma mem_LSpace_sub {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P)
    (hdeg : ∀ i, (P i).deg = 1) (G : Divisor k F) (hG : ∀ i, G (P i) = 0) {f : F}
    (hf : f ∈ LSpace G) (Z : Finset (Fin N)) (hZ : ∀ i ∈ Z, (P i).evalAt f = 0) :
    f ∈ LSpace (G - ∑ i ∈ Z, Finsupp.single (P i) 1) := by
  classical
  rw [mem_lSpace_iff]
  intro v
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  by_cases h : ∃ i ∈ Z, P i = v
  · obtain ⟨i, hi, rfl⟩ := h
    have hs : ∑ j ∈ Z, (Finsupp.single (P j) (1:ℤ)) (P i) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact Finsupp.single_eq_of_ne (fun e => hj (hP e).symm)
      · exact fun h => absurd hi h
    rw [hs, hG i, zero_sub]
    have hle := val_le_one_of_mem_LSpace (hG i) hf
    have hlt := (evalAt_eq_zero_iff (P i) (hdeg i) hle).mp (hZ i hi)
    rcases eq_or_ne f 0 with rfl | h0
    · simp
    rw [(P i).adicValuation_eq_exp_neg_ord h0] at hlt ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    rw [WithZero.exp_le_exp]
    omega
  · have hs : ∑ j ∈ Z, (Finsupp.single (P j) (1:ℤ)) v = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exact Finsupp.single_eq_of_ne (fun e => h ⟨j, hj, e.symm⟩)
    rw [hs, sub_zero]
    exact mem_lSpace_iff.mp hf v

lemma degree_sum_single {N : ℕ} (P : Fin N → Place k F) (hdeg : ∀ i, (P i).deg = 1)
    (Z : Finset (Fin N)) :
    Divisor.degree (∑ i ∈ Z, Finsupp.single (P i) (1:ℤ)) = Z.card := by
  rw [map_sum]
  simp [Divisor.degree_single, hdeg]

lemma eq_zero_of_mem_LSpace_neg [IsCurveOver k F] (hC : ConstantsAreBase k F)
    {D : Divisor k F} (hD : Divisor.degree D < 0) {f : F} (hf : f ∈ LSpace D) : f = 0 := by
  have : FiniteDimensional k (LSpace (0 : Divisor k F)) := by
    rw [show LSpace (0 : Divisor k F) = LinearMap.range (Algebra.linearMap k F) from hC]
    infer_instance
  have := finiteDimensional_lSpace (K := k) (F := F) D
  have h := ell_eq_zero_of_degree_neg (K := k) (F := F) hD
  have hb : LSpace D = ⊥ := Submodule.finrank_eq_zero.mp h
  rw [hb] at hf
  exact (Submodule.mem_bot k).mp hf

lemma evL_injective [IsCurveOver k F] (hC : ConstantsAreBase k F)
    {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P) (hdeg : ∀ i, (P i).deg = 1)
    (G : Divisor k F) (hG : ∀ i, G (P i) = 0) (hG2 : Divisor.degree G < N) :
    Function.Injective (evL P hdeg G hG) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨f, hf⟩ h
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin N)), (P i).evalAt f = 0 :=
    fun i _ => congrFun h i
  have hm := mem_LSpace_sub P hP hdeg G hG hf Finset.univ h0
  have : f = 0 := by
    refine eq_zero_of_mem_LSpace_neg hC ?_ hm
    rw [map_sub, degree_sum_single P hdeg]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  exact Subtype.ext this

end BeatingGV42.Dev.A
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42

open Classical in
theorem chk_goppa_params (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F] (hC : ConstantsAreBase k F)
    {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P) (hdeg : ∀ i, (P i).deg = 1)
    (G : Divisor k F) (hG : ∀ i, G (P i) = 0)
    (hG1 : 2 * (genusFF k F : ℤ) - 2 < Divisor.degree G) (hG2 : Divisor.degree G < N) :
    Module.finrank k (goppaCode P G) = ell G ∧
    (Module.finrank k (goppaCode P G) : ℤ) = Divisor.degree G + 1 - genusFF k F ∧
    ∀ c ∈ goppaCode P G, c ≠ 0 → (N : ℤ) - Divisor.degree G ≤ (hammingNorm c : ℤ) := by
  classical
  have hinj := BeatingGV42.Dev.A.evL_injective hC P hP hdeg G hG hG2
  have h1 : Module.finrank k (goppaCode P G) = ell G := by
    rw [BeatingGV42.Dev.A.goppa_eq_range P hdeg G hG, LinearMap.finrank_range_of_inj hinj]
  have : FiniteDimensional k (LSpace (0 : Divisor k F)) := by
    rw [show LSpace (0 : Divisor k F) = LinearMap.range (Algebra.linearMap k F) from hC]
    infer_instance
  have h2 : (ell G : ℤ) = Divisor.degree G + 1 - genusFF k F := by
    obtain ⟨W, hW⟩ := exists_weilCanonical_riemannRoch k F hC
    have hl0 := ell_zero_eq_one_of_constantsAreBase hC
    have e0 := hW 0
    have eW := hW W
    rw [sub_zero, hl0, map_zero] at e0
    rw [sub_self, hl0] at eW
    have hdW : Divisor.degree W = 2 * (genusFF k F : ℤ) - 2 := by omega
    have hz : ell (W - G) = 0 := by
      apply ell_eq_zero_of_degree_neg
      rw [map_sub, hdW]; omega
    have eG := hW G
    rw [hz] at eG
    simpa using eG
  refine ⟨h1, by rw [h1]; exact h2, ?_⟩
  intro c hc hc0
  rw [BeatingGV42.Dev.A.goppa_eq_range P hdeg G hG] at hc
  obtain ⟨⟨f, hf⟩, rfl⟩ := hc
  set c := BeatingGV42.Dev.A.evL P hdeg G hG ⟨f, hf⟩ with hcdef
  set Z : Finset (Fin N) := Finset.univ.filter fun i => c i = 0 with hZ
  have hZv : ∀ i ∈ Z, (P i).evalAt f = 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hmem := BeatingGV42.Dev.A.mem_LSpace_sub P hP hdeg G hG hf Z hZv
  have hf0 : f ≠ 0 := by
    intro h
    apply hc0
    rw [hcdef, show (⟨f, hf⟩ : LSpace G) = 0 from Subtype.ext h, map_zero]
  have hdn : 0 ≤ Divisor.degree (G - ∑ i ∈ Z, Finsupp.single (P i) 1) := by
    by_contra h
    exact hf0 (BeatingGV42.Dev.A.eq_zero_of_mem_LSpace_neg hC (not_le.mp h) hmem)
  rw [map_sub, BeatingGV42.Dev.A.degree_sum_single P hdeg] at hdn
  have hw : Z.card + hammingNorm c = N := by
    rw [hZ]
    unfold hammingNorm
    rw [Finset.card_filter_add_card_filter_not]
    simp
  omega

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_goppa_params := @BeatingGV42.chk_goppa_params
