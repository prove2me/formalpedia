-- Prove2me | solution 1 for SpeedScaling.AVR.exists_min_allocation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:10:00.791538+00:00
-- url     : https://prove2.me/submissions/824e4b23-d2e7-4f7a-8471-7805dc39a7c0

import Definitions.hex_06.hex_07.Def_SpeedScaling_AVR_Model

set_option autoImplicit false
open SpeedScaling.AVR

theorem _root_.solution
    {n m : ℕ} (J : Instance n) (τ : Fin (m + 1) → ℝ) (hτ : StrictMono τ)
    (h0 : τ 0 = J.t0) (h1 : τ (Fin.last m) = J.t1)
    (hrefa : ∀ j, ∃ i, τ i = J.a j) (hrefb : ∀ j, ∃ i, τ i = J.b j) :
    ∃ w : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ w j i) ∧
      (∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0) ∧
      (∀ j, ∑ i, w j i = J.R j) ∧
      ∀ w' : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ w' j i) →
        (∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w' j i = 0) →
        (∀ j, ∑ i, w' j i = J.R j) →
        ∑ i : Fin m, (∑ j, w j i) ^ 2 / (τ i.succ - τ i.castSucc) ≤
          ∑ i : Fin m, (∑ j, w' j i) ^ 2 / (τ i.succ - τ i.castSucc) := by
  let K : Set (Fin n → Fin m → ℝ) :=
    {w | (∀ j i, 0 ≤ w j i) ∧
      (∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0) ∧
      (∀ j, ∑ i, w j i = J.R j)}
  have hK_ne : K.Nonempty := by
    have hex_i : ∀ j : Fin n, ∃ i : Fin m, J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j := by
      intro j
      obtain ⟨ia, hia⟩ := hrefa j
      obtain ⟨ib, hib⟩ := hrefb j
      have hlt : ia < ib := hτ.lt_iff_lt.mp (by rw [hia, hib]; exact J.hab j)
      have hi_lt : ia.val < m := by omega
      refine ⟨⟨ia.val, hi_lt⟩, ?_, ?_⟩
      · have : (⟨ia.val, hi_lt⟩ : Fin m).castSucc = ia := Fin.ext rfl
        rw [this, hia]
      · have hle : (⟨ia.val, hi_lt⟩ : Fin m).succ ≤ ib := by
          change ia.val + 1 ≤ ib.val
          exact hlt
        rw [← hib]
        exact hτ.monotone hle
    choose idx hidx using hex_i
    let w0 : Fin n → Fin m → ℝ := fun j i => if i = idx j then J.R j else 0
    refine ⟨w0, ?_, ?_, ?_⟩
    · intro j i
      dsimp [w0]
      split_ifs
      · exact J.hR j
      · exact le_rfl
    · intro j i hnot
      dsimp [w0]
      rw [if_neg]
      intro heq
      subst heq
      exact hnot (hidx j)
    · intro j
      dsimp [w0]
      simp
  let B : Set (Fin n → Fin m → ℝ) :=
    Set.pi Set.univ (fun j => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (J.R j)))
  have hB_compact : IsCompact B :=
    isCompact_univ_pi (fun j => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hK_sub : K ⊆ B := by
    intro w ⟨hw0, _, hwsum⟩ j _ i _
    refine ⟨hw0 j i, ?_⟩
    rw [← hwsum j]
    exact Finset.single_le_sum (fun i' _ => hw0 j i') (Finset.mem_univ i)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {w : Fin n → Fin m → ℝ | ∀ j i, 0 ≤ w j i} := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply j))
    have h2 : IsClosed {w : Fin n → Fin m → ℝ |
        ∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0} := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply i).comp (continuous_apply j)) continuous_const
    have h3 : IsClosed {w : Fin n → Fin m → ℝ | ∀ j, ∑ i, w j i = J.R j} := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun j =>
        isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply j)) continuous_const
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K := hB_compact.of_isClosed_subset hK_closed hK_sub
  let f : (Fin n → Fin m → ℝ) → ℝ :=
    fun w => ∑ i : Fin m, (∑ j : Fin n, w j i) ^ 2 / (τ i.succ - τ i.castSucc)
  have hf_cont : Continuous f := by
    refine continuous_finset_sum _ fun i _ => Continuous.div_const ?_ _
    exact (continuous_finset_sum _ fun j _ => (continuous_apply i).comp (continuous_apply j)).pow 2
  obtain ⟨w, hwK, hwmin⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
  exact ⟨w, hwK.1, hwK.2.1, hwK.2.2, fun w' h1 h2 h3 => hwmin ⟨h1, h2, h3⟩⟩
