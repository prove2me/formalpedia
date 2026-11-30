-- Prove2me | solution 1 for PositivityTheory.KReal.mem_jHarm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:07:45.307184+00:00
-- url     : https://prove2.me/submissions/477ce5e4-0738-4685-8fb5-c6a501b43b91

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_11.hex_40.Thm_PositivityTheory_KReal_Harm_mp_add_right
import Theorems.hex_02.hex_7e.Thm_PositivityTheory_KReal_Harm_mp_smul_right
import Theorems.hex_f8.hex_85.Thm_PositivityTheory_KReal_Harm_isPC_Eab
import Theorems.hex_89.hex_6d.Thm_PositivityTheory_KReal_Harm_minusPart_second_action_Eab
import Theorems.hex_b6.hex_f4.Thm_PositivityTheory_KReal_mem_harm1_iff
import Theorems.hex_81.hex_a4.Thm_PI_FockOneDegW_minus2_eq
import Theorems.hex_c0.hex_4f.Thm_PI_WFJM_isPC_Eab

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
private theorem minusPart_fockAct2_eq_zero_iff_lowOp (g : Pol p q r s) :
    (∀ Y : Mat r s, IsPC Y → minusPart (fockAct2 p q r s Y) g = 0) ↔
      ∀ c d : Ix r s, ¬ sameBlock c d → PI.FockOneDegW.lowOp (p := p) (q := q) c d g = 0 := by
  constructor
  · intro h c d hcd
    have h1 := h (Eab c d) (isPC_Eab hcd)
    rw [minusPart_second_action_Eab hcd, neg_eq_zero] at h1
    exact h1
  · intro h Y hY
    rw [PI.FockOneDegW.minus2_eq Y hY, neg_eq_zero]
    refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun d _ => ?_))
    by_cases hcd : sameBlock c d
    · rw [hY c d hcd, zero_smul]
    · rw [h c d hcd, smul_zero]
private theorem mem_jHarm_iff' (g : Pol p q r s) : g ∈ jHarm p q r s ↔
    (∀ Z : Mat p q, IsPC Z → minusPart (fockAct1 p q r s Z) g = 0) ∧
      ∀ Y : Mat r s, IsPC Y → minusPart (fockAct2 p q r s Y) g = 0 := by
  unfold jHarm
  constructor
  · intro hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact ⟨hx.1, hx.2⟩
    | zero => exact ⟨fun Z _ => minusPart_zero _, fun Y _ => minusPart_zero _⟩
    | add x y _ _ hx hy =>
      exact ⟨fun Z hZ => by rw [mp_add_right, hx.1 Z hZ, hy.1 Z hZ, add_zero],
        fun Y hY => by rw [mp_add_right, hx.2 Y hY, hy.2 Y hY, add_zero]⟩
    | smul c x _ hx =>
      exact ⟨fun Z hZ => by rw [mp_smul_right, hx.1 Z hZ, smul_zero],
        fun Y hY => by rw [mp_smul_right, hx.2 Y hY, smul_zero]⟩
  · intro h
    exact Submodule.subset_span ⟨h.1, h.2⟩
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
theorem _root_.solution (g : Pol p q r s) : g ∈ jHarm p q r s ↔ g ∈ harm1 p q r s ∧
    ∀ c d : Ix r s, ¬ sameBlock c d → PI.FockOneDegW.lowOp (p := p) (q := q) c d g = 0 := by
  rw [mem_jHarm_iff', mem_harm1_iff, minusPart_fockAct2_eq_zero_iff_lowOp]
end PositivityTheory.KReal
