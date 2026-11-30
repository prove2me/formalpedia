-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.Ov.bt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:42:56.791149+00:00
-- url     : https://prove2.me/submissions/cf4cd5ed-e3dc-498c-8623-9910551aef12

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_dd.hex_40.Thm_GlobalTheory_GLm_Cell_entN_tl
import Theorems.hex_95.hex_0d.Thm_GlobalTheory_GLm_Cell_entN_br

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Cell
namespace Ov
theorem _root_.solution {a b n b' n' : ℕ} {x : Mt g n} {h₁ : Mt g a} {h₂ : Mt g b} (h : Ov a b x h₁ h₂)
    {x' : Mt g n'} {h₂' : Mt g b'} (h' : Ov b b' x' h₂ h₂') (u v u' v' : ℕ)
    (hv : v' < b) (hu : u' < b) (e : u = a + u') (e' : v = a + v') : entN x u v = entN x' u' v' := by
  subst e e'
  rw [← entN_br x hu hv, ← entN_tl x' hu hv, h.2.2, h'.2.1]
end Ov
end GlobalTheory.GLm.Cell
