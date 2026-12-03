-- Prove2me | solution 1 for EfronBroadcast.Main.ladder_security
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:13:03.617153+00:00
-- url     : https://prove2.me/submissions/2fb53476-459b-4161-b023-17d7ab71a9ae
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5f.hex_64.Def_EfronBroadcast_Main_Ladder
import Theorems.hex_85.hex_f5.Thm_EfronBroadcast_Main_receiver_complexity
import Theorems.hex_8b.hex_8d.Thm_EfronBroadcast_Main_retrieval_delivery
import Theorems.hex_26.hex_7a.Thm_EfronBroadcast_Main_retrieval_resolution
import Theorems.hex_ee.hex_05.Thm_EfronBroadcast_Main_sender_complexity
set_option autoImplicit false

namespace EfronBroadcast.Main

section Mono
variable {n k : ℕ}

/-- Monotonicity facts for the receiver: the initial values stay, and blamed or current senders
are original senders. -/
def RecvMono (A₀ : Finset (Fin (2 ^ k))) (P₀ : List (Party n)) (S : LadderReceiver n k) : Prop :=
  A₀ ⊆ S.A ∧ (∀ p ∈ S.F, p ∈ P₀) ∧ (∀ p ∈ S.P, p ∈ P₀)

variable (A₀ : Finset (Fin (2 ^ k))) (P₀ : List (Party n))

lemma recvMono_startAttempt (M s : ℕ) (S : LadderReceiver n k) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (startAttempt M s S) := by
  unfold startAttempt; split_ifs <;> exact h

lemma recvMono_moveGroups (h' : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : RecvMono A₀ P₀ S) : RecvMono A₀ P₀ (moveGroups h' S inbox) := by
  unfold moveGroups; exact h

lemma recvMono_finishBisect (S : LadderReceiver n k) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (finishBisect S) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold finishBisect
  refine ⟨h1, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact h2 p hp
    · exact h3 p hp.1
  · intro p hp
    exact h3 p (List.mem_of_mem_filter hp)

lemma recvMono_collectData (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : RecvMono A₀ P₀ S) : RecvMono A₀ P₀ (collectData S inbox) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold collectData
  refine ⟨h1.trans Finset.subset_union_left, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact h2 p hp
    · exact h3 p hp.1
  · intro p hp
    exact h3 p (List.mem_of_mem_filter hp)

lemma recvMono_recv (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (ladderReceiverRecv cfg r S inbox) := by
  unfold ladderReceiverRecv
  simp only
  split_ifs
  · exact h
  all_goals first
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_finishBisect A₀ P₀ _ (recvMono_moveGroups A₀ P₀ _ _ _ h)))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_finishBisect A₀ P₀ _ h))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_moveGroups A₀ P₀ _ _ _ h))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _ h)
    | exact recvMono_finishBisect A₀ P₀ _ (recvMono_moveGroups A₀ P₀ _ _ _ h)
    | exact recvMono_finishBisect A₀ P₀ _ h
    | exact recvMono_moveGroups A₀ P₀ _ _ _ h
    | exact h

end Mono

lemma ladderRecvState_zero {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) :
    ladderRecvState I adv 0 = startAttempt I.M 0 ⟨I.A, I.P, ∅, false, 0, [], [], fun _ => ∅⟩ := by
  simp [ladderRecvState, globalState, ladderMachine, ladderLocalInit]

lemma ladderRecvState_succ {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (r : ℕ) : ∃ inbox, ladderRecvState I adv (r + 1) =
      ladderReceiverRecv I.toLadderConfig r (ladderRecvState I adv r) inbox := by
  exact ⟨_, rfl⟩

lemma ladder_recvMono {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (r : ℕ) : RecvMono I.A I.P (ladderRecvState I adv r) := by
  induction r with
  | zero =>
    rw [ladderRecvState_zero]
    apply recvMono_startAttempt
    exact ⟨subset_rfl, by simp, fun p hp => hp⟩
  | succ r ih =>
    obtain ⟨inbox, he⟩ := ladderRecvState_succ I adv r
    rw [he]
    exact recvMono_recv I.A I.P _ _ _ _ ih

end EfronBroadcast.Main

open EfronBroadcast.Main in
/-- Theorem 3, p. 6 (PDF p. 7): reduction to Claims 10, 12, 14 and 15. -/
theorem solution :
    ∀ κ κ' : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ (k t lam : ℕ), t < 2 ^ k → k < lam → ∀ (Z : PrimitiveSizes),
      Z.Bounded κ lam → ∀ (I : LadderInstance (2 ^ k) k), ComparisonFamily κ' k I.G →
      ∀ adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k),
      I.Admissible adv t → I.Valid adv.corruptions →
      let S := ladderRecvState I adv (ladderE k)
      RetOutput adv.corruptions I.q I.M I.A I.P S.A S.F ∧
      0 < ladderE k ∧
      (∀ p, IsCorrect adv.corruptions p → ∀ r, ladderE k ≤ r →
        sentAt (ladderMachine I) adv r p = []) ∧
      (1 ≤ k → ladderE k ≤ C * k ^ 3) ∧
      (1 ≤ k → ladderSenderBits Z I adv ≤ C * 2 ^ k * k ^ 4 * lam) ∧
      (1 ≤ k → IsCorrect adv.corruptions I.q →
        ladderReceiverBits Z I adv ≤ C * (I.P.length + (S.A \ I.A).card) * k ^ 2 * lam) := by
  intro κ κ'
  obtain ⟨C₁, hC₁, h14⟩ := receiver_complexity κ κ'
  obtain ⟨C₂, hC₂, h15⟩ := sender_complexity κ κ'
  refine ⟨2 * (C₁ + C₂), by omega, ?_⟩
  intro k t lam ht hlam Z hZ I hG adv hadv hv S
  obtain ⟨hE, hsilent, hE3, hrb⟩ := h14 k t lam ht Z hZ I hG adv hadv hv
  have hmono := ladder_recvMono I adv (ladderE k)
  refine ⟨?_, ?_, hsilent, ?_, ?_, ?_⟩
  · intro hq
    refine ⟨hmono.1, hmono.2.1, fun hs => ?_, fun hlt => ?_⟩
    · exact retrieval_delivery k t ht κ' I hG adv hadv hv hq hs
    · exact retrieval_resolution k t ht κ' I hG adv hadv hv hq hlt
  · rw [hE]; positivity
  · intro hk
    refine (hE3 hk).trans ?_
    apply Nat.mul_le_mul_right; omega
  · intro hk
    refine (h15 k t lam hk ht Z hZ I hG adv hadv hv).trans ?_
    have : lam + k ≤ 2 * lam := by omega
    calc C₂ * 2 ^ k * k ^ 4 * (lam + k) ≤ C₂ * 2 ^ k * k ^ 4 * (2 * lam) :=
          Nat.mul_le_mul_left _ this
      _ ≤ 2 * (C₁ + C₂) * 2 ^ k * k ^ 4 * lam := by
          have : C₂ * 2 ^ k * k ^ 4 * (2 * lam) = (2 * C₂) * 2 ^ k * k ^ 4 * lam := by ring
          rw [this]
          gcongr
          omega
  · intro hk hq
    refine (hrb hk hq).trans ?_
    have : lam + k ≤ 2 * lam := by omega
    set X := I.P.length + ((ladderRecvState I adv (ladderE k)).A \ I.A).card
    calc C₁ * X * k ^ 2 * (lam + k) ≤ C₁ * X * k ^ 2 * (2 * lam) :=
          Nat.mul_le_mul_left _ this
      _ ≤ 2 * (C₁ + C₂) * X * k ^ 2 * lam := by
          have : C₁ * X * k ^ 2 * (2 * lam) = (2 * C₁) * X * k ^ 2 * lam := by ring
          rw [this]
          gcongr
          omega
