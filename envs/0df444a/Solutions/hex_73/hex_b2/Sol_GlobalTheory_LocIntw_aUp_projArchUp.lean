-- Prove2me | solution 1 for GlobalTheory.LocIntw.aUp_projArchUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:02:38.298514+00:00
-- url     : https://prove2.me/submissions/c91d6d76-5fb1-4f1e-9603-b0c12b4ac5c9

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_LocIntw_aUp_mapH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {σ Q}
omit [NumberField E]
namespace GlobalTheory.LocIntw
theorem _root_.solution (w : InfinitePlace F) (p : upperParabolic (AF F) σ Q) :
    aUp _ σ Q (projArchUp w p) = unitInf F E w (aUp _ σ Q p) := aUp_mapH _ p
end GlobalTheory.LocIntw
