-- Prove2me | solution 1 for DeGiorgi.moserExactLeftTransition_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:40.794324+00:00
-- url     : https://prove2.me/submissions/56b895ea-c490-4905-9fe2-f312736a3a97

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε : ℝ} (_hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (moserExactLeftTransition ε) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 + (2 / ε) * t) :=
    contDiff_const.add ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => 2 / ε).mul contDiff_id)
  exact Real.smoothTransition.contDiff.comp hlin
end DeGiorgi
