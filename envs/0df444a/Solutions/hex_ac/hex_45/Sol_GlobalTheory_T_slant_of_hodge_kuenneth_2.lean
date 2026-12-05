-- Prove2me | solution 2 for GlobalTheory.T.slant_of_hodge_kuenneth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:16:30.629855+00:00
-- url     : https://prove2.me/submissions/1c0d92ed-c1f8-40bc-b1a4-97108e409eec

import Mathlib
import Definitions.hex_78.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethIsoProperSmooth
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_93.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethIsoProperSmoothStatement
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ed.hex_a0.Thm_GlobalTheory_CompanionTheory_KunGlue_slant_of_kun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
set_option maxHeartbeats 1000000
theorem _root_.solution : TopRes → SiteLaws → (∀ (K : Type) [Field K] [CharZero K] (X X' P : Scheme.{0}) (q : X ⟶ Spec (CommRingCat.of K)) (q' : X' ⟶ Spec (CommRingCat.of K)) [IsProper q] [Smooth q] [IsProper q'] [Smooth q'] (p₁ : P ⟶ X) (p₂ : P ⟶ X') (hP : IsPullback p₁ p₂ q q'), ∀ (h₁ : ∀ T, inU (p₁ ≫ q) (p₁ ⁻¹ᵁ ⊤ ⊓ p₂ ⁻¹ᵁ ⊤) T → inU q ⊤ ((hodgeXD q q' p₁ p₂ hP.w.symm).L₁.obj T)) (h₂ : ∀ T, inU (p₁ ≫ q) (p₁ ⁻¹ᵁ ⊤ ⊓ p₂ ⁻¹ᵁ ⊤) T → inU q' ⊤ ((hodgeXD q q' p₁ p₂ hP.w.symm).L₂.obj T)), (hodgeXD q q' p₁ p₂ hP.w.symm).Kun (inU q ⊤) (inU q' ⊤) (inU (p₁ ≫ q) (p₁ ⁻¹ᵁ ⊤ ⊓ p₂ ⁻¹ᵁ ⊤)) h₁ h₂) → Slant := by
  first
  | exact (fun hh1 => (fun hh2 => (fun hh3 => (((GlobalTheory.CompanionTheory.KunGlue.slant_of_kun hh1) hh2) (fun K Field K CharZero K X X' P q q' IsProper q Smooth q IsProper q' Smooth q' p₁ p₂ hP => (fun h₁ h₂ => ((hh3 _ _ _ _ _ _ _ _ q q' _ q _ q _ q' _ q' p₁ p₂ hP) h₁ h₂)))))))
  | (intros; exact (fun hh1 => (fun hh2 => (fun hh3 => (((GlobalTheory.CompanionTheory.KunGlue.slant_of_kun hh1) hh2) (fun K Field K CharZero K X X' P q q' IsProper q Smooth q IsProper q' Smooth q' p₁ p₂ hP => (fun h₁ h₂ => ((hh3 _ _ _ _ _ _ _ _ q q' _ q _ q _ q' _ q' p₁ p₂ hP) h₁ h₂))))))))
  | (apply GlobalTheory.CompanionTheory.KunGlue.slant_of_kun <;> first | assumption | infer_instance)
