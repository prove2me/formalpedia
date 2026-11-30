-- Prove2me | solution 1 for CrystallineSemistableComparison.P.dc_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:49.344262+00:00
-- url     : https://prove2.me/submissions/3f1c428f-febd-4808-822e-df8a80ce9122

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Theorems.hex_3e.hex_c0.Thm_CrystallineSemistableComparison_P_dc_col_surj
import Theorems.hex_91.hex_48.Thm_CrystallineSemistableComparison_P_dc_col_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {A : Cx.{w'} R} {K : DCx.{w} R} (e : DCx.AugCol A K) (s : R), (∀ p, (K.col p).ResUpTo s (e.η p)) → ∀ n, UpTo (s ^ (n + 2)) (e.edge.mapH n) := by
  intro R _ A K e s hres n
  exact ⟨P.dc_col_inj e s n (fun p q _ => (hres p).2.2.2 q) (fun m _ => (hres m).2.2.1) (hres n).2.1,
    P.dc_col_surj e s n (fun p q _ => (hres p).2.2.2 q) (hres n).2.2.1 (hres (n + 1)).2.1⟩
end CrystallineSemistableComparison.P
