-- Prove2me | solution 1 for GlobalTheory.AdForm.Model.rdP_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:25:28.87248+00:00
-- url     : https://prove2.me/submissions/060c8385-487d-4e68-9e0f-60f2639327f0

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
theorem _root_.solution (θ : InfFam D) (hθ : IsInfFam θ) (z : (D.mem u).P.Wrow) (hz : z ∈ (D.fm u).ptC) (y) (γ) (hγ : γ ∈ GQ D.sp.X') (g) :
    rdP F θ z y (γ * g) = rdP F θ z y g := by
  obtain ⟨Ψ, hΨ, e⟩ := (F.valP.ptC z).1 hz
  rw [rdP, ← e]
  exact rdS_left θ _ (rankP D) _ _ hθ F.clsP.y_bij.2 Ψ hΨ.1 _ γ hγ g
end GlobalTheory.AdForm.Model
