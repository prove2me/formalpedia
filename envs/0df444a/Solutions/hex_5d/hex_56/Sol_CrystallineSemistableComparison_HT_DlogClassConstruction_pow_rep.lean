-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.DlogClassConstruction.pow_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:37:54.800575+00:00
-- url     : https://prove2.me/submissions/ff44d2c5-9235-4d04-bc28-6e304238ced5

import Mathlib
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Theorems.hex_24.hex_6c.Thm_CrystallineSemistableComparison_HT_rep_cup
import Theorems.hex_67.hex_06.Thm_CrystallineSemistableComparison_P_cup_pull
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_2d.hex_d4.Thm_GlobalTheory_CompanionTheory_ConeLRestr_rep_cup
import Theorems.hex_0e.hex_e1.Thm_GlobalTheory_CompanionTheory_ConeRepExact_Rp_zero
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_CompanionTheory_ConeTopChart_key
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open GlobalTheory.CatH (face toLast)
open CrystallineSemistableComparison.HT.DlogClassConstruction
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
variable (q)
namespace CrystallineSemistableComparison.HT.DlogClassConstruction
theorem _root_.solution (g : C ⥤ Thick (smFun X q)) (c : Hdg q 1 2) (z : CH.Cn (CH.modF (g ⋙ thA (smFun X q))) 2)
    (hz : ∀ s, z s ∈ (Fg g ((1 : ℕ) : ℤ)).S _)
    (hc : Rep (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1)) z ((CH.Mor.restrict (grT (smFun X q) 1) g).pull 2 c)) (k : ℕ) :
    (∀ s, cupPowC (g ⋙ thA (smFun X q)) z k s ∈ (Fg g (k : ℤ)).S _) ∧
    Rep (Fg g (k : ℤ)) (Fg g ((k : ℤ) + 1)) (cupPowC (g ⋙ thA (smFun X q)) z k)
      ((CH.Mor.restrict (grT (smFun X q) k) g).pull (2 * k) (powH q c k)) := by
  induction k with
  | zero =>
    refine ⟨fun s => ?_, _, _, rfl, fun s => rfl⟩
    change _ ∈ (g.obj _).pdPow 0
    rw [Thick.pdPow_zero]; trivial
  | succ k ih =>
    have ok : MulOk (Fg g (k : ℤ)) (Fg g ((k : ℤ) + 1)) (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1))
        (Fg g ((k + 1 : ℕ) : ℤ)) (Fg g (((k + 1 : ℕ) : ℤ) + 1)) :=
      ⟨fun T _ _ => (grOk (smFun X q) rfl).aa (g.obj T), fun T _ _ => (grOk (smFun X q) rfl).ab (g.obj T),
        fun T _ _ => (grOk (smFun X q) rfl).ba (g.obj T)⟩
    have h := rep_cup ok (show 2 * k + 2 = 2 * (k + 1) by omega) _ z ih.1 hz ih.2 hc
    have key := CrystallineSemistableComparison.P.cup_pull (grOk (smFun X q) (rfl : k + 1 = k + 1)).pair ok.pair g
      (fun _ => LinearMap.id) (fun _ => LinearMap.id) (fun _ => LinearMap.id)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (show 2 * k + 2 = 2 * (k + 1) by omega) (powH q c k) c
    exact ⟨h.1, key ▸ h.2⟩
end CrystallineSemistableComparison.HT.DlogClassConstruction
