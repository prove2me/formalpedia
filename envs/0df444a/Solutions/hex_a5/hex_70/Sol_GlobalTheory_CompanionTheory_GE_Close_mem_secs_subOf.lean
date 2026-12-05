-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Close.mem_secs_subOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:23.583561+00:00
-- url     : https://prove2.me/submissions/22e3d675-bfc1-4492-b65b-35e77b76f867

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Theorems.hex_97.hex_ee.Thm_GlobalTheory_CompanionTheory_GE_range_app_iso_comp
import Theorems.hex_68.hex_0f.Thm_P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_iff_mem_4f701bd83ad2
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.GE.Close
theorem _root_.solution (J : X.IdealSheafData) (V : X.affineOpens) (x : Γ(𝟙_ X.Modules, V.1)) :
    x ∈ secs (subOf J) V.1 ↔ fn V.1 x ∈ J.ideal V := by
  unfold secs subOf
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, range_app_iso_comp,
    ← exists_idealModuleι_app_eq_iff_mem]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩; exact ⟨t, (fn V.1).injective ht⟩
end GlobalTheory.CompanionTheory.GE.Close
