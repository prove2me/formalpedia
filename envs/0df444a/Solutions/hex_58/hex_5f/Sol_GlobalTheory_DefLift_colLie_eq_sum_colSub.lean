-- Prove2me | solution 1 for GlobalTheory.DefLift.colLie_eq_sum_colSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:57:23.02118+00:00
-- url     : https://prove2.me/submissions/de1c2581-e51b-468d-b890-d0b21d3fc1ea

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLieStatement
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
import Theorems.hex_73.hex_64.Thm_GlobalTheory_DefLift_ColComb_cj_cj
import Theorems.hex_53.hex_28.Thm_GlobalTheory_DefLift_ColComb_rename_rowLie
import Theorems.hex_cd.hex_05.Thm_GlobalTheory_DefLift_ColComb_rename_rowSub
import Theorems.hex_48.hex_ba.Thm_GlobalTheory_T_exists_sum_unitarySubstitutions_eq_rowLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.DefLift
open ColComb
theorem solution : ∀ (ι : Type) [Fintype ι] (m n d : ℕ) (τ : ι) (k l : Fin n),
    ∃ (s : Finset (Matrix.unitaryGroup (Fin n) ℂ)) (c : Matrix.unitaryGroup (Fin n) ℂ → ℂ),
      ∀ P : Pol ι m n, P.totalDegree ≤ d → ∑ g ∈ s, c g • colSub m τ g P = colLie m τ k l P := by
  intro ι _ m n d τ k l
  obtain ⟨s, c, h⟩ := GlobalTheory.T.exists_sum_unitarySubstitutions_eq_rowLie ι n m d τ k l
  refine ⟨s.map ⟨cj, Function.LeftInverse.injective cj_cj⟩, fun g => c (cj g), fun P hP => ?_⟩
  have e : MvPolynomial.rename (sw ι n m) (MvPolynomial.rename (sw ι m n) P) = P := by
    rw [MvPolynomial.rename_rename]
    exact MvPolynomial.rename_id_apply P
  have h1 := congrArg (MvPolynomial.rename (sw ι n m))
    (h (MvPolynomial.rename (sw ι m n) P) ((MvPolynomial.totalDegree_rename_le _ _).trans hP))
  rw [rename_rowLie, map_sum, e] at h1
  rw [← h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, rename_rowSub, e]
  simp [cj_cj]
