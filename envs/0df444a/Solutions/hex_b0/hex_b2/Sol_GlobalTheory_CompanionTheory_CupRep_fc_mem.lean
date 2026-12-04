-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupRep.fc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:02.414155+00:00
-- url     : https://prove2.me/submissions/59f0580f-a691-4a70-8270-cb1b10e850d4

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_CupRep_mem_FC
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_CompanionTheory_CocProd_ga_mem
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_CompanionTheory_CocProd_prod_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.CupRep
theorem _root_.solution (hF : IsFil Φ Fil) {j : ℕ} (I : Fin j → Fin d) (x : Φ.A.obj E.D) :
    fc E σ I x ∈ FC (Fil (j : ℤ)) j := by
  refine mem_FC.2 fun s => ?_
  have hx : x ∈ (Fil ((0 : ℕ) : ℤ)).S E.D := by
    rw [hF.top _ (by simp)]; trivial
  exact prod_mem hF _ (fun k => ga_mem E σ hF (I k) s k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).le)
      ((Fil _).map_mem (σ _) hx)
end GlobalTheory.CompanionTheory.CupRep
