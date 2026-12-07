-- Prove2me | solution 2 for conj_riemannZeta_conj_aux1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:41.126264+00:00
-- url     : https://prove2.me/submissions/ae82d522-09a5-433c-9fa4-aac78a61d8cf

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open scoped Complex ComplexConjugate
theorem solution (s : ℂ) (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
