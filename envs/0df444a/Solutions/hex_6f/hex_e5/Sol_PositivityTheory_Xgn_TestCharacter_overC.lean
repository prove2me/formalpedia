-- Prove2me | solution 1 for PositivityTheory.Xgn.TestCharacter.overC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:49:39.775163+00:00
-- url     : https://prove2.me/submissions/e5319560-07a6-4461-82a1-5f26ad9c06e9

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_f3.hex_d7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestCharacterExists
import Theorems.hex_56.hex_17.Thm_PositivityTheory_Xgn_TestCharacter_core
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
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestCharacter
namespace PositivityTheory.Xgn.TestCharacter
theorem _root_.solution (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsLocalRing O] {C : Type} [Field C] [Algebra O C]
    (RC : Subalgebra O C) (v : Valuation C NNReal) (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) (hvp : v (p : C) < 1)
    {F : Type} [Field F] [Fintype F] [CharP F p] {Sg : Type}
    (τ₀ : Sg) (φ' : Sg → Sg) (σ : Sg → F →+* IsLocalRing.ResidueField O) (χ : Sg → F →*₀ C)
    (hχ : ∀ τ a (o : O), IsLocalRing.residue O o = σ τ a →
      χ τ a - algebraMap O C o ∈ RC ∧ ∀ u ∈ RC, u * (χ τ a - algebraMap O C o) ≠ 1)
    (hφ : ∀ τ a, σ (φ' τ) a = σ τ a ^ p) :
    ∃ (σ' : MulChar F RC) (ee : Sg → ℕ), GlobalTheory.CompanionTheory.Ar.GR.IsFund p σ' ∧
      (∀ τ a, χ τ a = ((σ' ^ p ^ ee τ) a : RC)) ∧ ∀ τ, σ' ^ p ^ ee (φ' τ) = σ' ^ p ^ (ee τ + 1) := by
  have hunit : ∀ a : RC, v (a : C) = 1 → IsUnit a := fun a ha => by
    have h0 : (a : C) ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact zero_ne_one ha
    refine IsUnit.of_mul_eq_one ⟨(a : C)⁻¹, (hv _).2 (by rw [map_inv₀, ha, inv_one])⟩ ?_
    exact Subtype.ext (mul_inv_cancel₀ h0)
  haveI : IsLocalRing RC := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases ((hv _).1 a.2).eq_or_lt with h | h
    · exact Or.inl (hunit a h)
    · exact Or.inr (hunit _ (v.map_one_sub_of_lt h))
  have hnu : ∀ x : RC, (∀ u ∈ RC, u * (x : C) ≠ 1) → x ∈ IsLocalRing.maximalIdeal RC := fun x hx hu => by
    obtain ⟨u, hu⟩ := hu.exists_left_inv
    exact hx u u.2 (congrArg Subtype.val hu)
  have hp : (p : RC) ∈ IsLocalRing.maximalIdeal RC := hnu _ fun u hu h => by
    have h1 := congrArg v h
    rw [map_mul, map_one] at h1
    have h2 : v u * v ((p : RC) : C) < 1 :=
      mul_lt_one_of_nonneg_of_lt_one_right ((hv _).1 hu) zero_le (by simpa using hvp)
    exact h2.ne h1
  have hmem : ∀ τ a, χ τ a ∈ RC := fun τ a => by
    obtain ⟨o, ho⟩ := IsLocalRing.residue_surjective (σ τ a)
    have := RC.add_mem (hχ τ a o ho).1 (RC.algebraMap_mem o)
    simpa using this
  let χ' : Sg → F →*₀ RC := fun τ =>
    { toFun := fun a => ⟨χ τ a, hmem τ a⟩
      map_zero' := Subtype.ext (map_zero _)
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
  have hdiff : ∀ τ a (o : O), IsLocalRing.residue O o = σ τ a →
      χ' τ a - algebraMap O RC o ∈ IsLocalRing.maximalIdeal RC := fun τ a o ho =>
    hnu _ (hχ τ a o ho).2
  haveI : IsLocalHom (algebraMap O RC) := ⟨fun o ho => by
    by_contra hno
    have h1 := hdiff τ₀ 0 o (by rw [map_zero, IsLocalRing.residue_eq_zero_iff]; exact hno)
    rw [map_zero, zero_sub, neg_mem_iff] at h1
    exact h1 ho⟩
  let ψ := IsLocalRing.ResidueField.map (algebraMap O RC)
  obtain ⟨σ', ee, h1, h2, h3⟩ := core p hp τ₀ φ' (fun τ => ψ.comp (σ τ)) χ' (fun τ a => by
    obtain ⟨o, ho⟩ := IsLocalRing.residue_surjective (σ τ a)
    have h := hdiff τ a o ho
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h
    rw [h, RingHom.comp_apply, ← ho]
    rfl) (fun τ a => by rw [RingHom.comp_apply, RingHom.comp_apply, hφ, map_pow])
  exact ⟨σ', ee, h1, fun τ a => congrArg Subtype.val (h2 τ a), h3⟩
end PositivityTheory.Xgn.TestCharacter
