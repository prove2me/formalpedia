-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.finAt_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:08.045794+00:00
-- url     : https://prove2.me/submissions/b872e8d1-6bdb-487e-a1c6-edb7a4596ed0

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
open GroundTheory.Automorphic.Reduction (archCompact euclidNorm infAt_apply finAt_apply infAt_inv finAt_inv)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
theorem _root_.solution (v : HeightOneSpectrum (𝓞 ℚ)) (k : AdelicGLn.AdelicGL ℚ n) :
    finAt v (ti k) = ti (finAt v k) := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  change ((k⁻¹ : AdelicGLn.AdelicGL ℚ n) b a).2 v = ((finAt v k)⁻¹ : GL (Fin n) (v.adicCompletion ℚ)) b a
  rw [← finAt_inv]
  rfl
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
