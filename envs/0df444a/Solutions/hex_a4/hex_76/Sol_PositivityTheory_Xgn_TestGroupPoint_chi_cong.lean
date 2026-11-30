-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.chi_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:49.753043+00:00
-- url     : https://prove2.me/submissions/a1a347fe-b42e-486d-a9f9-af774f9d53cb

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_2b.hex_bb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsUnitOfVal
import Theorems.hex_31.hex_c9.Thm_PositivityTheory_Xgn_TestGroupPoint_isUnit_of_val
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx PositivityTheory.HtPt.Sgp
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsLocalRing O]
    {C : Type} [Field C] [Algebra O C] (RC : Subalgebra O C) (v : Valuation C NNReal) (hv : ∀ c, c ∈ RC ↔ v c ≤ 1)
    {F : Type} [Field F] [Fintype F] [CharP F p] (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F)
    (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})) (hsec : IsSec pq sc)
    (σF : F →+* IsLocalRing.ResidueField O) (χ : F →*₀ C)
    (hχ : ∀ a (o : O), IsLocalRing.residue O o = σF a →
      χ a - algebraMap O C o ∈ RC ∧ ∀ u ∈ RC, u * (χ a - algebraMap O C o) ≠ 1)
    (σ : 𝓞 E →+* RC)
    (hσ : ∀ a, ∃ o : O, algebraMap O C o = σ a ∧ IsLocalRing.residue O o = σF (pq (Ideal.Quotient.mk _ a))) :
    ∃ χ' : F → RC, (∀ a, χ a = χ' a) ∧ ∀ a, χ' (pq (Ideal.Quotient.mk _ a)) - σ a ∈ Ideal.span {(p : RC)} := by
  have hmem : ∀ a, χ a ∈ RC := by
    intro a
    obtain ⟨o, ho⟩ := IsLocalRing.residue_surjective (σF a)
    have h1 := (hχ a o ho).1
    have h2 : algebraMap O C o ∈ RC := RC.algebraMap_mem o
    simpa using RC.add_mem h1 h2
  refine ⟨fun a => ⟨χ a, hmem a⟩, fun a => rfl, ?_⟩
  intro a
  have hq2 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨f, -, hq⟩ := FiniteField.card F p
  set x := pq (Ideal.Quotient.mk _ a) with hx
  set c0 : RC := ⟨χ x, hmem x⟩ with hc0
  set d : RC := c0 - σ a with hd
  have hdn : ¬ IsUnit d := by
    obtain ⟨o, ho1, ho2⟩ := hσ a
    rintro ⟨u, hu⟩
    apply (hχ x o ho2).2 (((u⁻¹ : RCˣ) : RC) : C) ((u⁻¹ : RCˣ) : RC).2
    have h3 : ((u⁻¹ : RCˣ) : RC) * d = 1 := by rw [← hu]; simp
    have h4 := congrArg (fun r : RC => (r : C)) h3
    simp only [hd, hc0, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one] at h4
    rw [ho1]
    exact h4
  have hvd : v (d : C) < 1 := by
    refine lt_of_le_of_ne ((hv _).1 d.2) ?_
    intro h
    exact hdn (isUnit_of_val hv d h)
  by_cases hpu : IsUnit (p : RC)
  · rw [Ideal.span_singleton_eq_top.mpr hpu]
    trivial
  haveI : CharP (RC ⧸ Ideal.span {(p : RC)}) p := CharP.quotient RC p hpu
  have hσq : σ a ^ Fintype.card F - σ a ∈ Ideal.span {(p : RC)} := by
    obtain ⟨e', he'⟩ := Ideal.Quotient.mk_surjective (sc 1)
    have hker : (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) (a ^ Fintype.card F - a)) * sc 1 = 0 := by
      apply hsec.2
      simp [map_sub, map_pow, FiniteField.pow_card]
    rw [← he', ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hker
    obtain ⟨c, hc⟩ := hker
    have hσe : IsUnit (σ e') := by
      obtain ⟨o, ho1, ho2⟩ := hσ e'
      have hres : IsLocalRing.residue O o ≠ 0 := by
        rw [ho2, he', hsec.1, map_one]
        exact one_ne_zero
      have hu := (IsLocalRing.residue_ne_zero_iff_isUnit o).1 hres
      have h5 : σ e' = algebraMap O RC o := Subtype.ext (by rw [← ho1]; rfl)
      rw [h5]
      exact hu.map _
    obtain ⟨w, hw⟩ := hσe
    have h2 := congrArg σ hc
    simp only [map_mul, map_sub, map_pow, map_natCast] at h2
    have h6 : σ a ^ Fintype.card F - σ a = (p : RC) * (σ c * ↑w⁻¹) := by
      calc σ a ^ Fintype.card F - σ a = (σ a ^ Fintype.card F - σ a) * σ e' * ↑w⁻¹ := by
            rw [← hw, mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [h2, mul_assoc]
    rw [h6]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hχq : c0 ^ Fintype.card F = c0 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hc0]
    show χ x ^ Fintype.card F = χ x
    rw [← map_pow, FiniteField.pow_card]
  have key : ∀ y z : RC ⧸ Ideal.span {(p : RC)}, (y - z) ^ Fintype.card F = y ^ Fintype.card F - z ^ Fintype.card F := by
    intro y z
    rw [hq]
    exact sub_pow_char_pow y z f
  have hdq : d ^ Fintype.card F - d ∈ Ideal.span {(p : RC)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hσq ⊢
    rw [map_sub, map_pow] at hσq
    rw [map_sub, map_pow, hd, map_sub, key, ← map_pow, hχq, sub_eq_zero.mp hσq]
    ring
  have hunit : IsUnit (d ^ (Fintype.card F - 1) - 1) := by
    apply isUnit_of_val hv
    have h7 : ((d ^ (Fintype.card F - 1) - 1 : RC) : C) = (d : C) ^ (Fintype.card F - 1) - 1 := by
      push_cast
      rfl
    rw [h7, Valuation.map_sub_eq_of_lt_right, map_one]
    rw [map_one, map_pow]
    exact pow_lt_one₀ zero_le' hvd (by omega)
  obtain ⟨w, hw⟩ := hunit
  have e1 : d ^ Fintype.card F - d = d * (d ^ (Fintype.card F - 1) - 1) := by
    conv_lhs => rw [show Fintype.card F = (Fintype.card F - 1) + 1 by omega]
    ring
  have h8 : d = (d ^ Fintype.card F - d) * ↑w⁻¹ := by
    rw [e1, ← hw, mul_assoc, Units.mul_inv, mul_one]
  rw [h8]
  exact Ideal.mul_mem_right _ _ hdq
end PositivityTheory.Xgn.TestGroupPoint
