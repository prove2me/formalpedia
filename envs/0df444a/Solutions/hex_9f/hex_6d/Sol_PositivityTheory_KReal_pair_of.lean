-- Prove2me | solution 1 for PositivityTheory.KReal.pair_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:17:02.30469+00:00
-- url     : https://prove2.me/submissions/61aa60e2-f20c-4dc4-85a5-5ce3e21c4e7b

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_6c.hex_4c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CorePair
import Theorems.hex_4d.hex_e2.Thm_PositivityTheory_KReal_fockAct1_Eab_inr_inl_eq_zero_of_mem_Jset
import Theorems.hex_7e.hex_40.Thm_PositivityTheory_KReal_cross_y

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {p q r s : ℕ} (c0 u v u' v' : ℚ) (h1 : u' + cPair 0 s = c0 - (u + cPair r 0))
    (h2 : v' - cPair 0 s = c0 - (v - cPair r 0))
    (hx : ∃ (x : Pol p q r 0) (dx : ℕ), x ≠ 0 ∧ x ∈ homog (Ix p q × Ix r 0) dx ∧ x ∈ Jset p q r 0 ∧
      ∀ a' b', sameBlock a' b' → fockAct1 p q r 0 (Eab a' b') x =
        (if a' = b' then (((Sum.elim (fun _ => u + cPair r 0) (fun _ => v - cPair r 0) a' : ℚ)) : ℂ) else 0) • x)
    (hy : ∃ (x : Pol p q 0 s) (dx : ℕ), x ≠ 0 ∧ x ∈ homog (Ix p q × Ix 0 s) dx ∧ x ∈ Jset p q 0 s ∧
      ∀ a' b', sameBlock a' b' → fockAct1 p q 0 s (Eab a' b') x =
        (if a' = b' then (((Sum.elim (fun _ => u' + cPair 0 s) (fun _ => v' - cPair 0 s) a' : ℚ)) : ℂ) else 0) • x) :
    PairData p q r s (c0 : ℂ) := by
  obtain ⟨x, dx, x0, xh, xJ, xK⟩ := hx
  obtain ⟨y, dy, y0, -, yJ, yK⟩ := hy
  refine ⟨fun a => (((Sum.elim (fun _ => u + cPair r 0) (fun _ => v - cPair r 0) a : ℚ)) : ℂ), x, y, dx,
    x0, y0, xh, xK, fockAct1_Eab_inr_inl_eq_zero_of_mem_Jset xJ, fun a b hab => ?_, cross_y yJ⟩
  rw [yK a b hab, h1, h2]
  cases a <;> simp only [Sum.elim_inl, Sum.elim_inr, Rat.cast_sub]
end PositivityTheory.KReal
