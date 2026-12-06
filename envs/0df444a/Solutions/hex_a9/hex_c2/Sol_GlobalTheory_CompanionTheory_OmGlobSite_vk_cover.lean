-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmGlobSite.vk_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:53:14.825598+00:00
-- url     : https://prove2.me/submissions/25acddc8-342e-4483-8ec4-e330f333bb06

import Mathlib
import Definitions.hex_5c.hex_7a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_PullHEq
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_21.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedRestrictPullBijective
import Definitions.hex_93.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechHodgeToCohomologyIsoStatement
import Definitions.hex_18.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverIntersectionGradedVanishStatement
import Definitions.hex_bc.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverStarIsCosieveStatement
import Definitions.hex_3c.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechHodgeDegenerationNatural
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmGlobSite
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.OmGlobSite
theorem _root_.solution {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (U : Cov q) (a : ℕ) (T : (KC q U a).FullSubcategory) :
    ∃ α, Vk q U a α T := by
  obtain ⟨-, V, ⟨α, rfl⟩, h⟩ := T.property
  exact ⟨α, h⟩
end GlobalTheory.CompanionTheory.OmGlobSite
