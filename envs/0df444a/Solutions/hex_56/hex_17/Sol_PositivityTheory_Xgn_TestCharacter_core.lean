-- Prove2me | solution 1 for PositivityTheory.Xgn.TestCharacter.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:13.273835+00:00
-- url     : https://prove2.me/submissions/75e9dc82-302b-4012-9280-d371bdf1eac7

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_f3.hex_d7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestCharacterExists
import Theorems.hex_7d.hex_72.Thm_PositivityTheory_Xgn_TestCharacter_emb_pow
import Theorems.hex_1b.hex_ad.Thm_PositivityTheory_Xgn_TestCharacter_eq_of_root
import Theorems.hex_b6.hex_cf.Thm_PositivityTheory_Xgn_TestCharacter_fund
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
theorem _root_.solution (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) {F : Type} [Field F] [Fintype F] [CharP F p] {Sg : Type}
    (τ₀ : Sg) (φ' : Sg → Sg) (ρ : Sg → F →+* IsLocalRing.ResidueField R) (χ : Sg → F →*₀ R)
    (hχ : ∀ τ a, IsLocalRing.residue R (χ τ a) = ρ τ a) (hφ : ∀ τ a, ρ (φ' τ) a = ρ τ a ^ p) :
    ∃ (σ' : MulChar F R) (ee : Sg → ℕ), GlobalTheory.CompanionTheory.Ar.GR.IsFund p σ' ∧ (∀ τ a, χ τ a = (σ' ^ p ^ ee τ) a) ∧
      ∀ τ, σ' ^ p ^ ee (φ' τ) = σ' ^ p ^ (ee τ + 1) := by
  have hpp : p.Prime := Fact.out
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  have hq : ((Fintype.card F : ℕ) : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [hn, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ hp _ n.pos
  have hroot : ∀ τ a, χ τ a ^ Fintype.card F = χ τ a := fun τ a => by
    rw [← map_pow, FiniteField.pow_card]
  choose ee hee using fun τ => emb_pow p (ρ τ₀) (ρ τ)
  let σ' : MulChar F R :=
    { (χ τ₀).toMonoidHom with
      map_nonunit' := fun a ha => by
        have : a = 0 := by simpa using ha
        subst this
        exact map_zero (χ τ₀) }
  have hσ : ∀ a, σ' a = χ τ₀ a := fun _ => rfl
  have key : ∀ τ a, χ τ a = (σ' ^ p ^ ee τ) a := fun τ a => by
    rw [MulChar.pow_apply' _ (pow_ne_zero _ hpp.ne_zero), hσ, ← map_pow]
    refine eq_of_root _ hq (hroot _ _) (hroot _ _) ?_
    rw [hχ, hχ, hee, map_pow]
  refine ⟨σ', ee, fun a b => ?_, key, fun τ => ?_⟩
  · rw [hσ, hσ, hσ]
    refine fund hpp n.ne_zero (hn ▸ hroot _ _) (hn ▸ hroot _ _) (hn ▸ hroot _ _) ?_
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_sub, hχ, hχ, hχ, map_add]
    ring
  · ext a
    rw [← key, pow_succ, pow_mul, MulChar.pow_apply' _ hpp.ne_zero, ← key, ← map_pow]
    refine eq_of_root _ hq (hroot _ _) (hroot _ _) ?_
    rw [hχ, hχ, hφ, map_pow]
end PositivityTheory.Xgn.TestCharacter
