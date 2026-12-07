-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.FrobLc.lcRes_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:09:13.4403+00:00
-- url     : https://prove2.me/submissions/a3366697-767c-44d8-a733-ab1e903e6621

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_16.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobIdem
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobLc
variable {l : ℕ} [Fact l.Prime]
theorem solution (A : PAlg l) (n : ℕ) (f : LocallyConstant (SU A) (ZMod (l ^ n))) :
    lcRes (l ^ n) (Spec.map (CommRingCat.ofHom (RingHom.id A.Ug))) f = f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
