-- Prove2me | solution 1 for GlobalTheory.AdForm.Model.toEAf_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:01.126248+00:00
-- url     : https://prove2.me/submissions/65eb2f35-24ba-474f-b67f-08532c632ab9

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (θ : InfFam D) (V : HSp D) {n : ℕ} (hn : V.rank = n)
namespace GlobalTheory.AdForm.Model
theorem _root_.solution (e : D.host.E) : toEAf D (incA D e) = inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) e := rfl
end GlobalTheory.AdForm.Model
