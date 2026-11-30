-- Prove2me | solution 1 for SupplyCorr.theorem_2_opt_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:30:36.980317+00:00
-- url     : https://prove2.me/submissions/c337f1a0-d426-4d75-b869-163083c92c70

import Definitions.hex_0a.hex_da.Def_SupplyCorr_Model
import Mathlib
import Mathlib.Tactic

open Matrix
namespace SupplyCorr

/-- Krishnamoorthy–Kushnir, arXiv:2205.10472v1, proof of Theorem 2, necessity, last display,
p.6: for any scalar `λ > 0`, `{z ∈ Y : p · z = sup_{z′∈Y} p · z′} = {z ∈ Y : λp · z =
sup_{z′∈Y} λp · z′}`, so the optimal-plan correspondence is homogeneous of degree zero.

Formalization Note: stated for every `Y ⊆ ℝᴺ`; no hypothesis on `Y` is needed. -/
theorem _root_.solution {N : ℕ} (Y : Set (Fin N → ℝ)) :
    IsHomogeneousZero (optSet Y)  := by
  intros
  simp_all [optSet, IsHomogeneousZero]
  done


end SupplyCorr
