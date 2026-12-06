-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechDeg.om_cech
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:45:30.494203+00:00
-- url     : https://prove2.me/submissions/aaeeae2e-b0ad-4239-92d6-d91dc8edf135

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_25.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CocycleZero
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_28.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIff
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Theorems.hex_4d.hex_b2.Thm_GlobalTheory_CompanionTheory_CechDeg_descent
import Theorems.hex_7a.hex_c5.Thm_CrystallineSemistableComparison_Onto_resU_bij_of_le
import Theorems.hex_d0.hex_dc.Thm_CrystallineSemistableComparison_Onto_zarAbs_pf
import Theorems.hex_af.hex_db.Thm_CrystallineSemistableComparison_Pb_inU_map
import Theorems.hex_68.hex_54.Thm_GlobalTheory_CompanionTheory_ThickPt_inU_map
import Theorems.hex_7a.hex_33.Thm_GlobalTheory_CompanionTheory_Thick_inU_iInf_finset
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
noncomputable section
namespace GlobalTheory.CompanionTheory.CechDeg
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens),
    (⨆ α, U α) = ⊤ → ∀ a : ℕ, (∀ S : Finset ι, S.Nonempty → ∀ j < a, Subsingleton (CrystallineSemistableComparison.Onto.HV q (⨅ α ∈ S, U α) a j)) →
    ∀ (h : ∀ α, CrystallineSemistableComparison.Onto.inU q (U α) ≤ CrystallineSemistableComparison.Onto.inU q ⊤)
      (h₁ : ∀ α β, CrystallineSemistableComparison.Onto.inU q (U α ⊓ U β) ≤ CrystallineSemistableComparison.Onto.inU q (U α))
      (h₂ : ∀ α β, CrystallineSemistableComparison.Onto.inU q (U α ⊓ U β) ≤ CrystallineSemistableComparison.Onto.inU q (U β)),
    Function.Injective (fun (x : CrystallineSemistableComparison.Onto.HV q ⊤ a a) α => (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h α)).pull a x) ∧
    ∀ y : ∀ α, CrystallineSemistableComparison.Onto.HV q (U α) a a,
      (∀ α β, (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h₁ α β)).pull a (y α) = (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h₂ α β)).pull a (y β)) →
      ∃ x, ∀ α, (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h α)).pull a x = y α := by
  intro K _ X q ι U hU a hvan h h₁ h₂
  classical
  have hcov : (fun T => ∃ α, CrystallineSemistableComparison.Onto.inU q (U α) T) ≤ CrystallineSemistableComparison.Onto.inU q ⊤ := fun T ⟨α, hα⟩ => h α T hα
  refine GlobalTheory.CompanionTheory.CechDeg.descent (CrystallineSemistableComparison.Onto.G q a) (CrystallineSemistableComparison.Onto.inU q ⊤) (fun α => CrystallineSemistableComparison.Onto.inU q (U α))
    (fun α β => CrystallineSemistableComparison.Onto.inU q (U α ⊓ U β)) (fun α T T' φ hT => GlobalTheory.CompanionTheory.ThickPt.inU_map (U α) φ hT)
    (fun α β T => ⟨fun hT => ⟨fun _ hx => (hT hx).1, fun _ hx => (hT hx).2⟩, fun hT _ hx => ⟨hT.1 hx, hT.2 hx⟩⟩)
    hcov a (fun n => CrystallineSemistableComparison.Onto.zarAbs_pf K X q ι ⊤ U hU hcov a n) ?_ h h₁ h₂
  intro p i j hj
  have hS : (Finset.univ.image i).Nonempty := ⟨i 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have := hvan _ hS j hj
  have e₁ : CrystallineSemistableComparison.Pb.capT (fun α => CrystallineSemistableComparison.Onto.inU q (U α)) i ≤ CrystallineSemistableComparison.Onto.inU q (⨅ α ∈ Finset.univ.image i, U α) :=
    fun T hT => (GlobalTheory.CompanionTheory.Thick.inU_iInf_finset U _ T).2 fun α hα => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hα
      exact hT k
  have e₂ : CrystallineSemistableComparison.Onto.inU q (⨅ α ∈ Finset.univ.image i, U α) ≤ CrystallineSemistableComparison.Pb.capT (fun α => CrystallineSemistableComparison.Onto.inU q (U α)) i :=
    fun T hT k => (GlobalTheory.CompanionTheory.Thick.inU_iInf_finset U _ T).1 hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact (CrystallineSemistableComparison.Onto.resU_bij_of_le (CrystallineSemistableComparison.Onto.G q a) e₁ e₂ j).2.subsingleton
end GlobalTheory.CompanionTheory.CechDeg
