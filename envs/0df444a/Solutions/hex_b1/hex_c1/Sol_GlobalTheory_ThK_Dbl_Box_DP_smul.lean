-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.DP_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:54:32.050799+00:00
-- url     : https://prove2.me/submissions/9c585a9c-845f-4dd1-9ec6-39076740d7a7

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_6c.hex_f9.Thm_GlobalTheory_ThK_Dbl_Box_pt_self
import Theorems.hex_4d.hex_42.Thm_GlobalTheory_ThK_Dbl_Box_slice
import Theorems.hex_69.hex_0d.Thm_GlobalTheory_ThK_Dbl_Box_DP_pt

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
theorem _root_.solution {Φ : (κ → AF F) → ℂ} (h : Φ ∈ schA F κ) (c : ℂ) (a L) : DP a L (c • Φ) = c • DP a L Φ := by
  funext z
  obtain ⟨f, e⟩ := slice h (fn z)
  rw [← pt_self z, Pi.smul_apply, DP_pt e, DP_pt (f := c • f) fun x => by rw [Pi.smul_apply, e]; rfl]
  exact congrArg (fun k : SInf F κ => k (nf z)) ((dopL a L).map_smul c f)
end GlobalTheory.ThK.Dbl.Box
