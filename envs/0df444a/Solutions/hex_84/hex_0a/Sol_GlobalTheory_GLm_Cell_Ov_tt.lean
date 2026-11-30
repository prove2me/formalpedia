-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.Ov.tt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:52:12.812447+00:00
-- url     : https://prove2.me/submissions/323ab6cb-9aaf-4134-a304-84a6550d2e83

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_dd.hex_40.Thm_GlobalTheory_GLm_Cell_entN_tl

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
    {x' : Mt g n'} {h₂' : Mt g b'} (h' : Ov a b' x' h₁ h₂') (u v u' v' : ℕ)
    (hv : v < a) (hu : u < a) (e : u = u') (e' : v = v') : entN x u v = entN x' u' v' := by
  subst e e'
  rw [← entN_tl x hu hv, ← entN_tl x' hu hv, h.2.1, h'.2.1]
end Ov
end GlobalTheory.GLm.Cell
