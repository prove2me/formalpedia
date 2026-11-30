-- Prove2me | solution 1 for PositivityTheory.KReal.mem_harm1_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:16:20.9145+00:00
-- url     : https://prove2.me/submissions/eb70f4e5-d3aa-48e6-b60d-61eabb836cb2

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_11.hex_40.Thm_PositivityTheory_KReal_Harm_mp_add_right
import Theorems.hex_02.hex_7e.Thm_PositivityTheory_KReal_Harm_mp_smul_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
namespace Harm
section MP
variable {σ : Type}
end MP
variable {p q r s : ℕ}
end Harm
open Harm
variable {p q r s : ℕ}
private theorem minusPart_zero {σ : Type} (A : Module.End ℂ (MvPolynomial σ ℂ)) :
    minusPart A (0 : MvPolynomial σ ℂ) = 0 := by
  simpa using mp_smul_right A 0 0
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open Harm
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (g : Pol p q r s) : g ∈ harm1 p q r s ↔
    ∀ Z : Mat p q, IsPC Z → minusPart (fockAct1 p q r s Z) g = 0 := by
  unfold harm1
  constructor
  · intro hg Z hZ
    induction hg using Submodule.span_induction with
    | mem x hx => exact hx.1 rfl Z hZ
    | zero => exact minusPart_zero _
    | add x y _ _ hx hy => rw [mp_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [mp_smul_right, hx, smul_zero]
  · intro h
    exact Submodule.subset_span ⟨fun _ => h, fun h' => absurd h' Bool.false_ne_true⟩
end PositivityTheory.KReal
