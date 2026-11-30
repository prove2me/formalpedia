-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLeafLattice.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:44.645921+00:00
-- url     : https://prove2.me/submissions/532fd11f-1524-449f-bfe9-c1db07bc08f6

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_67.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticPeriodMatrixIntegrality
import Definitions.hex_79.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheorem
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_fd.hex_06.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLeafLattice
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLeafLattice
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.Xgn.TestLeafLattice
theorem _root_.solution {O C : Type} [CommRing O] [Field C] [CharZero C] [Algebra O C] (RC : Subalgebra O C)
    (v : Valuation C NNReal) (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) (p : ℕ) [Fact p.Prime] {w u : O}
    (hw : w ^ (p - 1) = u * (p : O)) (cp : RC) (hcp : v (algebraMap RC C cp) ^ (p - 1) = v (p : C)) :
    ∃ t : RC, (cp : C) * t = algebraMap O C w := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : v (p : C) ≠ 0 := by simpa using (Fact.out : p.Prime).ne_zero
  have h0 : v (cp : C) ≠ 0 := by
    intro h0
    change v (cp : C) ^ (p - 1) = _ at hcp
    rw [h0, zero_pow (by omega)] at hcp
    exact hp0 hcp.symm
  have h0' : (cp : C) ≠ 0 := by simpa using h0
  have h1 : v (algebraMap O C w) ^ (p - 1) ≤ v (cp : C) ^ (p - 1) := by
    rw [← map_pow, ← map_pow, hw, map_mul, map_mul, map_natCast]
    change _ ≤ v (algebraMap RC C cp) ^ (p - 1)
    rw [hcp]
    exact mul_le_of_le_one_left zero_le ((hv _).1 (RC.algebraMap_mem u))
  have h2 : v (algebraMap O C w) ≤ v (cp : C) := le_of_pow_le_pow_left₀ (by omega) zero_le h1
  refine ⟨⟨algebraMap O C w / cp, (hv _).2 ?_⟩, mul_div_cancel₀ _ h0'⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ h2 zero_le
end PositivityTheory.Xgn.TestLeafLattice
