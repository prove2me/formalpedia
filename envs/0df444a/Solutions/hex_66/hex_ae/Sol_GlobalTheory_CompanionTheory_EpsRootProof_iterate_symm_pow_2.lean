-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EpsRootProof.iterate_symm_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:35:55.097506+00:00
-- url     : https://prove2.me/submissions/2c74a535-d6e2-4e75-a557-ae484d33b9fd

import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_cd.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltIterateSymmEpsilon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsRootProof
variable {l : ℕ} [hl : Fact l.Prime]
theorem solution (x : Ob l) (n : ℕ) :
    (((_root_.frobeniusEquiv (Ob l) l).symm^[n]) x) ^ l ^ n = x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
