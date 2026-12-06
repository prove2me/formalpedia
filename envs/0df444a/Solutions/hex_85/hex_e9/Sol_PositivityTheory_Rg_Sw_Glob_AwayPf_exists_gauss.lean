-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.AwayPf.exists_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:33:17.271438+00:00
-- url     : https://prove2.me/submissions/2f2251a3-f331-4bb6-b7c6-b3c3d153d89b

import Definitions.hex_b0.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInB
import Definitions.hex_4e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInC
import Theorems.hex_58.hex_68.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_Qf_apply
import Theorems.hex_73.hex_e4.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_Qf_symm
import Theorems.hex_f4.hex_cc.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_Qf_pos
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_37.hex_01.Thm_GlobalTheory_ThK_EvAt0_GaussForm_exists_schwartz_gauss_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate SchwartzMap ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.AwayPf
variable {T : Type} [Fintype T] [DecidableEq T] {m n : ℕ} (τ : T)
namespace PositivityTheory.Rg.Sw.Glob.AwayPf
theorem _root_.solution (A : T → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ t, t ≠ τ → (A t).PosDef) (w : T → ℝ)
    (hw : ∀ t, t ≠ τ → 0 < w t) :
    ∃ G : 𝓢(Bsp τ m n, ℂ), ∀ b, G b = Complex.exp (-(Real.pi : ℂ) * ((2 * qf τ A w b b : ℝ) : ℂ)) := by
  obtain ⟨G, hG⟩ := GlobalTheory.ThK.EvAt0.GaussForm.exists_schwartz_gauss_form (Qf τ A w)
    (Qf_symm τ A (fun t ht => (hA t ht).isHermitian) w) (fun b hb => Qf_pos τ A hA w hw b hb)
  refine ⟨G, fun b => ?_⟩
  rw [(hG b).1, Qf_apply]
end PositivityTheory.Rg.Sw.Glob.AwayPf
