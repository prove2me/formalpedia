-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunAffP.glue_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:44.10923+00:00
-- url     : https://prove2.me/submissions/b5198e6a-c674-4460-966f-2cabd4a25343

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.KunAffP
theorem _root_.solution {c : ℕ} {MA : Fin (c + 1) → Type u₁} {MB : Fin (c + 1) → Type u₂} {HA : Fin (c + 1) → Type u₃}
    {HB : Fin (c + 1) → Type u₄} {H : Type u₅} [∀ a, AddCommGroup (MA a)] [∀ a, Module K (MA a)]
    [∀ a, AddCommGroup (MB a)] [∀ a, Module K (MB a)] [∀ a, AddCommGroup (HA a)] [∀ a, Module K (HA a)]
    [∀ a, AddCommGroup (HB a)] [∀ a, Module K (HB a)] [AddCommGroup H] [Module K H]
    (EA : ∀ a, MA a ≃ₗ[K] HA a) (EB : ∀ a, MB a ≃ₗ[K] HB a)
    (E : (∀ a, TensorProduct K (MA a) (MB a)) ≃ₗ[K] H) :
    ∃ e : (∀ a, TensorProduct K (HA a) (HB a)) ≃ₗ[K] H,
      ∀ a ω η, e (Pi.single a (EA a ω ⊗ₜ EB a η)) = E (Pi.single a (ω ⊗ₜ η)) := by
  refine ⟨(LinearEquiv.piCongrRight fun a => TensorProduct.congr (EA a).symm (EB a).symm) ≪≫ₗ E, fun a ω η => ?_⟩
  rw [LinearEquiv.trans_apply]
  congr 1
  funext i
  by_cases h : i = a
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]
end GlobalTheory.CompanionTheory.KunAffP
