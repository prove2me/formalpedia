-- Prove2me | solution 1 for QuadExt.Main.lemma_8_3
-- status  : ACCEPTED   (disprove)
-- author  : @axhoover
-- created : 2026-12-08T03:47:37.060168+00:00
-- url     : https://prove2.me/submissions/3c5ecf31-d299-4f93-83fd-20d4d8fd97be

import Mathlib
import Definitions.hex_c6.hex_96.Def_QuadExt_Main_SeededExt
import Definitions.hex_89.hex_d9.Def_QuadExt_Main_RankCombiner

namespace QuadExt.Main
namespace Q83

/-- The all-zero one-matrix family. -/
def W0 : Fin 1 → Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ => 0

lemma comb : IsRankCombiner (F := ZMod 2) 1 0 0 W0 := by
  refine ⟨by simp, fun k _ G _ => ?_⟩
  simp

lemma card2 : Fintype.card (Fin 1 → ZMod 2) = 2 := by simp [ZMod.card]

/-- The uniform source on `𝔽₂¹`. -/
noncomputable def P0 : PMF (Fin 1 → ZMod 2) := source (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2))

lemma P0_apply (x : Fin 1 → ZMod 2) : (P0 x).toReal = 1 / 2 := by
  unfold P0 source unif
  rw [PMF.map_id, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, card2]
  norm_num

lemma P0_affine : AffineClass 1 (1 : ℕ) P0 := by
  refine ⟨⟨1, id, ⟨LinearMap.id, 0, fun x => by simp⟩, rfl⟩, ?_⟩
  unfold SSNonExt.minEntropy
  have : (fun x => (P0 x).toReal) = fun _ => (1 / 2 : ℝ) := funext P0_apply
  rw [this, Finset.sup'_const]
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  norm_num

lemma bad_tv : 0 < SSNonExt.TV (P0.map fun x => Matrix.mulVec (W0 0) x)
    (PMF.uniformOfFintype (Fin 1 → ZMod 2)) := by
  have hmap : (P0.map fun x => Matrix.mulVec (W0 0) x) = PMF.pure 0 := by
    have : (fun x : Fin 1 → ZMod 2 => Matrix.mulVec (W0 0) x) = fun _ => 0 := by
      funext x; simp [W0]
    rw [this]; exact PMF.map_const P0 0
  rw [hmap]
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  have hterm : |((PMF.pure (0 : Fin 1 → ZMod 2)) 0).toReal -
      ((PMF.uniformOfFintype (Fin 1 → ZMod 2)) 0).toReal| = 1 / 2 := by
    rw [PMF.pure_apply, if_pos rfl, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, card2]
    norm_num
  have hle := Finset.single_le_sum (f := fun x : Fin 1 → ZMod 2 =>
      |((PMF.pure (0 : Fin 1 → ZMod 2)) x).toReal -
        ((PMF.uniformOfFintype (Fin 1 → ZMod 2)) x).toReal|)
    (fun x _ => abs_nonneg _) (Finset.mem_univ 0)
  rw [hterm] at hle
  linarith

theorem main : ¬ (∀ (n m N d : ℕ) (r ε : ℝ) (W : Fin N → Matrix (Fin m) (Fin n) (ZMod 2)),
    IsRankCombiner d r ε W →
    IsSLSEFor (QuadDerivClass n d) ε ((2 : ℝ) ^ (((m : ℝ) - r) / 2))
        (fun x i => Matrix.mulVec (W i) x) ∧
      IsSLSEFor (AffineClass n d) ε 0 (fun x i => Matrix.mulVec (W i) x)) := by
  intro h
  obtain ⟨-, ⟨-, -, h2⟩⟩ := h 1 1 1 1 0 0 W0 comb
  have key : ∀ y : Fin 1, ¬ (SSNonExt.TV (P0.map fun x => Matrix.mulVec (W0 y) x)
      (PMF.uniformOfFintype (Fin 1 → ZMod 2)) ≤ 0) := fun y => by
    rw [Subsingleton.elim y 0]; exact not_le.2 bad_tv
  have h3 := h2 P0 P0_affine
  simp [key] at h3
  linarith

end Q83
end QuadExt.Main

open QuadExt.Main in
theorem solution : ¬ (∀ (n m N d : ℕ) (r ε : ℝ) (W : Fin N → Matrix (Fin m) (Fin n) (ZMod 2)),
    IsRankCombiner d r ε W →
    IsSLSEFor (QuadDerivClass n d) ε ((2 : ℝ) ^ (((m : ℝ) - r) / 2))
        (fun x i => Matrix.mulVec (W i) x) ∧
      IsSLSEFor (AffineClass n d) ε 0 (fun x i => Matrix.mulVec (W i) x)) :=
  Q83.main
