-- Prove2me | solution 1 for PositivityTheory.Xgn.A_xgr_r_om.pow_mem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:31:19.576341+00:00
-- url     : https://prove2.me/submissions/217e05d8-42b0-4947-8516-ef8f4035a927

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusChainCarry
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_cc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacter
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_f3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowers
import Definitions.hex_1f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusPowersStatement
import Definitions.hex_d1.hex_4d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgrROm
import Theorems.hex_d6.hex_35.Thm_PositivityTheory_Xgn_A_xgr_r_om_mem_x_ideal_iff
import Theorems.hex_5f.hex_f7.Thm_PositivityTheory_Xgn_A_xgr_r_om_mem_aug
import Theorems.hex_d6.hex_b5.Thm_PositivityTheory_Xgn_A_xgr_r_om_pow_mem_aug
import Theorems.hex_0b.hex_ed.Thm_ReciprocityTheory_PGsh_Up_mem_aug
import Theorems.hex_a3.hex_da.Thm_ReciprocityTheory_PGsh_Up_pow_mem_aug


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_xgr_r_om
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F]
variable [Fintype F] [DecidableEq F]
namespace PositivityTheory.Xgn.A_xgr_r_om
theorem _root_.solution (AA : HopfOrder (C := C) R F) (χ : MulChar F R) {c : R}
    (hc : c ∈ xIdeal AA.carrier χ) {k : ℕ} (hk : 2 ≤ k) :
    (fun a => algebraMap R C (c ^ k * (χ ^ k) a)) ∈ sqIdeal (augIdeal AA.carrier) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hg : (fun a => algebraMap R C (c * χ a)) ∈ augIdeal AA.carrier := by
    rw [mem_aug]
    refine ⟨(mem_x_ideal_iff _ χ c).mp hc, ?_⟩
    simp [MulChar.map_nonunit χ not_isUnit_zero]
  have he : (fun a => algebraMap R C (c ^ (j + 2) * (χ ^ (j + 2)) a)) =
      (fun a => algebraMap R C (c * χ a)) * (fun a => algebraMap R C (c * χ a)) ^ (j + 1) := by
    funext a
    simp only [Pi.mul_apply, Pi.pow_apply, MulChar.pow_apply' χ (by omega : j + 2 ≠ 0), map_pow,
      map_mul]
    ring
  rw [he]
  unfold sqIdeal
  exact Submodule.subset_span ⟨_, hg, _, pow_mem_aug AA hg j, rfl⟩
end PositivityTheory.Xgn.A_xgr_r_om
