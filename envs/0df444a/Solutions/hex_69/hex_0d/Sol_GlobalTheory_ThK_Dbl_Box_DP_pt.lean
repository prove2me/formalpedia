-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.DP_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:23.151399+00:00
-- url     : https://prove2.me/submissions/b0d800b6-31a0-44bd-9122-c3f3bea4b46c

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_06.hex_4a.Thm_GlobalTheory_ThK_Dbl_Box_nf_pt
import Theorems.hex_0d.hex_c1.Thm_GlobalTheory_ThK_Dbl_Dense_dop_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.ThK.Dbl.Box
theorem _root_.solution {Φ : (κ → AF F) → ℂ} {y : κ → Af F} {f : SInf F κ} (e : ∀ x, Φ (pt x y) = f x) (a L x) :
    DP a L Φ (pt x y) = dop a L f x := by
  rw [dop_apply, DP, nf_pt, e]
  exact congrArg (fun g => fderiv ℝ g x a + _) (funext e)
end GlobalTheory.ThK.Dbl.Box
