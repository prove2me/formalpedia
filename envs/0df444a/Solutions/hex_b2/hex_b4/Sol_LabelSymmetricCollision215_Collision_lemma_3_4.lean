-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:47:12.867077+00:00
-- url     : https://prove2.me/submissions/479c90a3-f8f6-41bb-baa5-884333fe3d00

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

set_option autoImplicit false

namespace LabelSymmetricCollision215.Collision

theorem lsc34_mat_ne {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) (h : mat m v a ≠ 0) : ∃ b, m a b ≠ 0 ∧ v b ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have : mat m v a = ∑ b, m a b * v b := by
    simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [this]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : m a b = 0
  · simp [hb]
  · simp [hc b hb]

theorem lsc34_occ {M N : ℕ} (d e : DB M N) (x : Fin M) (h : ∀ j, j ≠ x → d j = e j) :
    (occupied d).card ≤ (occupied e).card + 1 := by
  classical
  have hsub : occupied d ⊆ insert x (occupied e) := by
    intro j hj
    by_cases hjx : j = x
    · simp [hjx]
    · simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_insert, hjx, false_or, occupied, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rwa [← h j hjx]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Lemma 3.4, PDF 18 / printed 16. -/
theorem solution {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (A : Alg M N T W) (t : Fin (T+1)) :
    SupportedAtMost t.val (recordingState A t) := by
  induction t using Fin.induction with
  | zero =>
    intro a ha
    simp only [recordingState, Fin.induction_zero] at ha
    have h2 : a.2 = (fun _ => none) := by
      by_contra hne
      apply ha
      simp [hne]
    have : occupied a.2 = ∅ := by
      ext j; simp [occupied, h2]
    simp [this]
  | succ i ih =>
    intro a ha
    simp only [recordingState, Fin.induction_succ] at ha
    obtain ⟨b, hab, hb⟩ := lsc34_mat_ne _ _ a ha
    have hab2 : a.2 = b.2 := by
      by_contra hne; exact hab (by simp [hne])
    obtain ⟨c, hbc, hc⟩ := lsc34_mat_ne _ _ b hb
    have hbc' : b.1 = c.1 ∧ ∀ j, j ≠ c.1.1.1 → b.2 j = c.2 j := by
      by_contra hne; exact hbc (by simp only [hne, if_false])
    have hci := ih c (by simpa [recordingState] using hc)
    rw [hab2]
    simp only [Fin.val_succ, Fin.val_castSucc] at hci ⊢
    exact (lsc34_occ b.2 c.2 c.1.1.1 hbc'.2).trans (by omega)

#print axioms solution
