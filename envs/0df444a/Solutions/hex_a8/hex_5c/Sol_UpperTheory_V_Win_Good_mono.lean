-- Prove2me | solution 1 for UpperTheory.V.Win.Good.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:57:14.296743+00:00
-- url     : https://prove2.me/submissions/5ad9a1c1-682d-4254-b0e7-3aa6d80a1f0b

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_2a.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelInertiaLeLevelDec
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V.LDataCardLeFinrank
open UpperTheory UpperTheory.V UpperTheory.V.Win
namespace UpperTheory.V.Win
namespace Good
theorem _root_.solution {eta Ct x : ℝ} {S T : Finset ℕ} (h : S ⊆ T) (hT : Good eta Ct T x) : Good eta Ct S x := fun e he hle => hT e (h he) hle
end Good
end UpperTheory.V.Win
