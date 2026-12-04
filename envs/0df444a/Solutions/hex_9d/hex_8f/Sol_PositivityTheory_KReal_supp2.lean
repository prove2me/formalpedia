-- Prove2me | solution 1 for PositivityTheory.KReal.supp2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:35:33.493487+00:00
-- url     : https://prove2.me/submissions/1f70f29f-9dec-431c-a04b-ce5e958b3675

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_93.hex_a9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSupp
import Theorems.hex_07.hex_dd.Thm_PositivityTheory_KReal_supp_col_pos
import Theorems.hex_f8.hex_3e.Thm_PositivityTheory_KReal_supp_col_neg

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
theorem _root_.solution {p q r s : ℕ} {ν : Ix r s → ℚ} {g : Pol p q r s} (hg : IsHW (fockAct2 p q r s) ν g) :
    Supp p q ν := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact supp_col_pos hg (Sum.inl k) (Sum.inl : Fin p → Ix p q)
      (by intro a; cases a <;> simp [linePos]) Sum.inl_injective
      (fun j => (Sum.inl ⟨j, by have := j.isLt; have := k.isLt; omega⟩ : Ix r s))
      (by intro j1 j2 h; simp only [Sum.inl.injEq, Fin.mk.injEq] at h; exact Fin.ext h)
      (by intro j; simp only [posC, Fin.lt_iff_val_lt_val]; have := j.isLt; omega)
  · intro l hl
    exact supp_col_pos hg (Sum.inr l) (Sum.inr : Fin q → Ix p q)
      (by intro a; cases a <;> simp [linePos]) Sum.inr_injective
      (fun j => (Sum.inr ⟨j, by have := j.isLt; have := l.isLt; omega⟩ : Ix r s))
      (by intro j1 j2 h; simp only [Sum.inr.injEq, Fin.mk.injEq] at h; exact Fin.ext h)
      (by intro j; simp only [posC, Fin.lt_iff_val_lt_val]; have := j.isLt; omega)
  · intro k hk
    exact supp_col_neg hg (Sum.inl k) (Sum.inr : Fin q → Ix p q)
      (by intro a; cases a <;> simp [linePos]) Sum.inr_injective
      (fun j => (Sum.inl ⟨k + 1 + j, by have := j.isLt; omega⟩ : Ix r s))
      (by intro j1 j2 h; simp only [Sum.inl.injEq, Fin.mk.injEq] at h; exact Fin.ext (by omega))
      (by intro j; simp only [posC, Fin.lt_iff_val_lt_val]; omega)
  · intro l hl
    exact supp_col_neg hg (Sum.inr l) (Sum.inl : Fin p → Ix p q)
      (by intro a; cases a <;> simp [linePos]) Sum.inl_injective
      (fun j => (Sum.inr ⟨l + 1 + j, by have := j.isLt; omega⟩ : Ix r s))
      (by intro j1 j2 h; simp only [Sum.inr.injEq, Fin.mk.injEq] at h; exact Fin.ext (by omega))
      (by intro j; simp only [posC, Fin.lt_iff_val_lt_val]; omega)
end PositivityTheory.KReal
