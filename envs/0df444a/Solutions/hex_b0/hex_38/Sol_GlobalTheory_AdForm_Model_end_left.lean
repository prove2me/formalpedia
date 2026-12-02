-- Prove2me | solution 1 for GlobalTheory.AdForm.Model.end_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:25:21.926992+00:00
-- url     : https://prove2.me/submissions/5a59752d-c526-4044-af88-fcf70d807236

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Theorems.hex_31.hex_0e.Thm_GlobalTheory_AdForm_Model_rdS_left
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
variable {u : D.what₂.Word}
variable {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (F : FormsTiedSym D u Ch chOf)
namespace GlobalTheory.AdForm.Model
theorem _root_.solution (i : ℕ) (hi : i ≤ D.R.m) (h : i = 0 ∨ i = D.R.m) (β : Ch i) (θ : InfFam D) (hθ : IsInfFam θ)
    (ψ : (D.mem u).C.cls i → (D.mem u).C.Y i → ℂ) (hψ : ψ ∈ (D.fm u).Fi i) (y) (γ) (hγ : γ ∈ GQ (D.sp.X i)) (g) :
    rd F θ i hi β ψ y (γ * g) = rd F θ i hi β ψ y g := by
  have hc : chart F i hi β = endChart F i hi h := by rw [chart, dif_pos h]
  obtain ⟨Ψ, hΨ, e⟩ := ((F.val i hi h).Fi ψ).1 hψ
  rw [rd, hc, Chart.rd]
  have e' : (fun c z => ψ ((endChart F i hi h).inc c) ((endChart F i hi h).eY.symm z)) =
    fun c => Ψ ((endChart F i hi h).K.y c) := e.symm
  rw [e']
  exact rdS_left θ _ (rankN D i hi) _ _ hθ (endChart F i hi h).K.y_bij.2 Ψ hΨ.1 _ γ hγ g
end GlobalTheory.AdForm.Model
