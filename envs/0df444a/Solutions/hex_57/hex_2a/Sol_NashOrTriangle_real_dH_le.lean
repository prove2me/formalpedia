-- Prove2me | solution 1 for NashOrTriangle.real_dH_le
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:59:10.876514+00:00
-- url     : https://prove2.me/submissions/b4b2e527-cf15-4022-a594-13235819a993

import Mathlib
import Definitions.hex_a0.hex_32.Def_NashOrTriangle_IsPayoff
import Definitions.hex_5a.hex_95.Def_NashOrTriangle_HasMarginTriangle
import Definitions.hex_40.hex_67.Def_NashOrTriangle_TriangleDimLE

open NashOrTriangle

theorem solution {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (M : A → B → ℚ) (hP : IsPayoff M) (t : ℕ) (γ : ℝ) (hT : ¬ HasMarginTriangle M t γ)
    (u : ℝ) (hu : 0 < u) (hγu : γ ≤ u) : TriangleDimLE M u t := by
  constructor
  · rintro ⟨a, b, ha, hb, θ, h⟩
    refine hT ⟨fun i => a i.castSucc, fun j => b j.castSucc,
      ha.comp (Fin.castSucc_injective _), hb.comp (Fin.castSucc_injective _), θ,
      fun i j => ⟨fun hij => ?_, fun hji => ?_⟩⟩
    · have h1 := (h i.castSucc j.castSucc).1 (Fin.castSucc_le_castSucc_iff.mpr hij)
      linarith
    · exact (h i.castSucc j.castSucc).2 (Fin.castSucc_lt_castSucc_iff.mpr hji)
  · rintro ⟨a, b, ha, hb, θ, h⟩
    refine hT ⟨fun i => a (Fin.rev i).succ, fun j => b (Fin.rev j).castSucc,
      ha.comp ((Fin.succ_injective _).comp Fin.rev_injective),
      hb.comp ((Fin.castSucc_injective _).comp Fin.rev_injective), 1 - θ - u,
      fun i j => ⟨fun hij => ?_, fun hji => ?_⟩⟩
    · have hi := i.isLt
      have hj := j.isLt
      have hij' : (i : ℕ) ≤ j := hij
      have h1 := (h (Fin.rev i).succ (Fin.rev j).castSucc).2 (Fin.lt_def.mpr (by
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
        omega))
      simp only [complement] at h1
      push_cast at h1
      linarith
    · have hi := i.isLt
      have hj := j.isLt
      have hji' : (j : ℕ) < i := hji
      have h1 := (h (Fin.rev i).succ (Fin.rev j).castSucc).1 (Fin.le_def.mpr (by
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
        omega))
      simp only [complement] at h1
      push_cast at h1
      linarith
