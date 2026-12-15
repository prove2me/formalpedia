-- Prove2me | solution 1 for NearestDSM.corollary_3_11
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T21:52:44.6115+00:00
-- url     : https://prove2.me/submissions/9127ba57-7019-4a0b-888a-d1982dbff0c0

import Mathlib
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Definitions.hex_cd.hex_36.Def_NearestDSM_IsMaximalM
import Definitions.hex_e1.hex_62.Def_NearestDSM_jacSet
import Definitions.hex_e3.hex_47.Def_NearestDSM_Mmax
import Theorems.hex_83.hex_89.Thm_NearestDSM_theorem_3_10
import Theorems.hex_73.hex_fa.Thm_NearestDSM_lemma_2_3

open NearestDSM

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt y : Dual n)
    (hy : y ∈ Set.extremePoints ℝ (equivClass Xh yt)) :
    (∃ V ∈ jacSet Xh y, V.det ≠ 0) ∧
      ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsMaximalM Xh y M → (Vmat M).det ≠ 0 := by
  have hmax : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsMaximalM Xh y M → (Vmat M).det ≠ 0 := by
    intro M hM
    have hM_nonneg : ∀ a b, 0 ≤ M a b := by
      intro a b
      rcases lt_trichotomy (Ymat Xh y a b) 0 with hlt | heq | hgt
      · rw [(hM.1 a b).2.2 hlt]
      · exact ((hM.1 a b).2.1 heq).1
      · rw [(hM.1 a b).1 hgt]
        norm_num
    have hconn : IsConnectedMat M :=
      (theorem_3_10 Xh yt y hy.1 M hM).mp hy
    exact (lemma_2_3 M hM_nonneg).mpr hconn
  refine ⟨?_, hmax⟩
  have hMmax_mem : Mmax Xh y ∈ Mset Xh y := by
    intro a b
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [Mmax, le_of_lt h]
    · simp [Mmax, h]
    · simp [Mmax, not_le_of_gt h]
  have hMmax_isMax : IsMaximalM Xh y (Mmax Xh y) :=
    ⟨hMmax_mem, fun a b hab => by simp [Mmax, hab]⟩
  exact ⟨Vmat (Mmax Xh y), ⟨Mmax Xh y, hMmax_mem, rfl⟩, hmax (Mmax Xh y) hMmax_isMax⟩
