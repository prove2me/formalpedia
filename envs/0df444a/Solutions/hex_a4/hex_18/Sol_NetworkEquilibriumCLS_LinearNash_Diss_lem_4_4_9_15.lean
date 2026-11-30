-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_9_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:10:23.47478+00:00
-- url     : https://prove2.me/submissions/a8da0e4a-be8c-45f2-9c86-8a771e7db771

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
import Theorems.hex_f3.hex_04.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lookW_bound
import Theorems.hex_d4.hex_9d.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_12
import Theorems.hex_e0.hex_79.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_13
import Theorems.hex_19.hex_48.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_9
import Theorems.hex_db.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_6_8
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

def fv (v : ℕ) (e : ℕ × ℕ × ℕ) : Option (ℕ × ℕ) :=
  if e.1 = v then some (e.2.1, e.2.2) else if e.2.1 = v then some (e.1, e.2.2) else none

theorem coreNbr_eq (H : BNet) (v : ℕ) : H.coreNbr v = H.E.filterMap (fv v) := rfl

def Far (v : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop := ∀ e ∈ l, e.1 ≠ v ∧ e.2.1 ≠ v

theorem fm_far {v : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : Far v l) : l.filterMap (fv v) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  simp [fv, h1, h2]

theorem fm_scale (v s : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    (scaleE s l).filterMap (fv v) = (l.filterMap (fv v)).map (fun p => (p.1, s * p.2)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [scaleE, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    unfold fv
    split_ifs <;> simp

theorem fr_nil {β : Type} (N : ℕ) (g : ℕ → List β) (h : ∀ t < N, g t = []) :
    (List.range N).flatMap g = [] := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih (fun t ht => h t (by omega))]
    simp [h N (by omega)]

theorem fr_one {β : Type} (N a : ℕ) (ha : a < N) (g : ℕ → List β) (h : ∀ t < N, t ≠ a → g t = []) :
    (List.range N).flatMap g = g a := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hN : a = N
    · subst hN
      rw [fr_nil a g (fun t ht => h t (by omega) (by omega))]
      simp
    · rw [ih (by omega) (fun t ht hta => h t (by omega) hta)]
      simp [h N (by omega) (fun e => hN e.symm)]

theorem fr_two {β : Type} (N a : ℕ) (ha : a + 1 < N) (g : ℕ → List β)
    (h : ∀ t < N, t ≠ a → t ≠ a + 1 → g t = []) :
    (List.range N).flatMap g = g a ++ g (a + 1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hN : a + 1 = N
    · subst hN
      rw [fr_one (a + 1) a (by omega) g (fun t ht hta => h t (by omega) hta (by omega))]
      simp
    · rw [ih (by omega) (fun t ht hta htb => h t (by omega) hta htb)]
      simp [h N (by omega) (by omega) (fun e => hN e.symm)]

theorem vref_cases (D : NorCkt) (hW : D.WF) (κ i r : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N)
    (hr : r = (D.inp i).1 ∨ r = (D.inp i).2) :
    (∃ r', i < r' ∧ r' ≤ D.N ∧ vref D κ r = vg D κ r' 0) ∨
      (∃ k, 1 ≤ k ∧ k ≤ D.n ∧ vref D κ r = vx D κ k) := by
  obtain ⟨h1, h2, h3⟩ := hW
  by_cases hc : i ≤ D.N - D.n
  · left
    obtain ⟨a1, a2, a3, a4⟩ := h2 i hi hc
    refine ⟨r, by rcases hr with rfl | rfl <;> omega, by rcases hr with rfl | rfl <;> omega, ?_⟩
    unfold vref
    rw [if_pos (by rcases hr with rfl | rfl <;> omega)]
  · right
    have hk := h3 (i - (D.N - D.n)) (by omega) (by omega)
    have he : D.N - D.n + (i - (D.N - D.n)) = i := by omega
    rw [he] at hk
    refine ⟨i - (D.N - D.n), by omega, by omega, ?_⟩
    have hr' : r = D.N + (i - (D.N - D.n)) := by rcases hr with rfl | rfl <;> simp [hk]
    unfold vref
    rw [if_neg (by omega), hr']
    congr 1
    omega

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

theorem far_e2 (v : ℕ) (h6 : 6 ≤ v) : Far v e2 := by
  simp only [Far, e2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' (first | apply And.intro | intro a ha)
  all_goals first
    | omega
    | (simp only [vd, vU]; omega)

theorem far_e5 (D : NorCkt) (v : ℕ) (h6 : 6 ≤ v) (hm : 2 * D.m ≤ D.N)
    (hg0 : ∀ κ' < 2, ∀ r, 1 ≤ r → r ≤ D.N → vg D κ' r 0 ≠ v)
    (hu : ∀ κ' < 2, ∀ r, 1 ≤ r → r ≤ D.m → ∀ j, 13 ≤ j → j ≤ 16 → vu D κ' r j ≠ v) : Far v (e5 D) := by
  simp only [Far, e5, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' (first | apply And.intro | intro a ha)
  all_goals first
    | omega
    | (simp only [vd]; omega)
    | (apply hg0 <;> omega)
    | (apply hu <;> omega)

theorem far_e6 (D : NorCkt) (v : ℕ) (h6 : 6 ≤ v)
    (h7 : ∀ κ' < 2, ∀ k, 1 ≤ k → k ≤ D.n → ∀ t ≤ 4, v7 D κ' k t ≠ v) : Far v (e6 D) := by
  simp only [Far, e6, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' (first | apply And.intro | intro a ha)
  all_goals first
    | omega
    | (simp only [vd]; omega)
    | (apply h7 <;> omega)

theorem far_e7 (D : NorCkt) (v : ℕ) (h6 : 6 ≤ v) (hmn : 2 * D.m + 3 * D.n ≤ D.N)
    (hg0 : ∀ κ' < 2, ∀ r, 1 ≤ r → r ≤ D.N → vg D κ' r 0 ≠ v)
    (h7 : ∀ κ' < 2, ∀ k, 1 ≤ k → k ≤ D.n → ∀ t ≤ 4, v7 D κ' k t ≠ v) : Far v (e7 D) := by
  simp only [Far, e7, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' (first | apply And.intro | intro a ha)
  all_goals first
    | omega
    | (simp only [vd]; omega)
    | (apply hg0 <;> omega)
    | (apply h7 <;> omega)

theorem far_e4b (D : NorCkt) (κ' v : ℕ) (hκ' : κ' < 2) (h6 : 6 ≤ v)
    (hy0 : vy D κ' 0 ≠ v) (hy1 : vy D κ' 1 ≠ v) (hyN : vy D κ' (2 * D.N + 1) ≠ v)
    (hz0 : vz D κ' 0 ≠ v) (hz1 : vz D κ' 1 ≠ v) : Far v (e4b D κ') := by
  simp only [Far, e4b, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' (first | apply And.intro | intro a ha)
  all_goals first
    | omega
    | assumption
    | (simp only [vd]; omega)

theorem far_e3 (D : NorCkt) (κ' i' v : ℕ) (h2 : 2 ≤ v)
    (hg : ∀ t ≤ 28, vg D κ' i' t ≠ v) (hr1 : vref D κ' (D.inp i').1 ≠ v)
    (hr2 : vref D κ' (D.inp i').2 ≠ v) : Far v (e3 D κ' i') := by
  simp only [Far, e3, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  repeat' (first | apply And.intro | intro a ha)
  all_goals first
    | omega
    | assumption
    | (apply hg <;> omega)

theorem far_e4 (D : NorCkt) (κ' i' v : ℕ) (h2 : 2 ≤ v)
    (hg6 : vg D κ' i' 6 ≠ v) (hg7 : vg D κ' i' 7 ≠ v) (hg8 : vg D κ' i' 8 ≠ v)
    (hy1 : vy D κ' (2 * i' + 1) ≠ v) (hy2 : vy D κ' (2 * i') ≠ v) (hy3 : vy D κ' (2 * i' - 1) ≠ v)
    (hz1 : vz D κ' (2 * i' + 1) ≠ v) (hz2 : vz D κ' (2 * i') ≠ v) : Far v (e4 D κ' i') := by
  simp only [Far, e4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' (first | apply And.intro | intro a ha)
  all_goals first
    | omega
    | assumption

theorem far_app {v : ℕ} {l1 l2 : List (ℕ × ℕ × ℕ)} (h1 : Far v l1) (h2 : Far v l2) : Far v (l1 ++ l2) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem cn_base (D : NorCkt) (v : ℕ) (f2 : Far v e2) (f5 : Far v (e5 D)) (f6 : Far v (e6 D)) (f7 : Far v (e7 D)) :
    (dissNet D).coreNbr v = ((e34 D).filterMap (fv v)).map (fun p => (p.1, s34 D * p.2)) := by
  rw [coreNbr_eq]
  simp only [dissNet, List.filterMap_append, fm_scale, fm_far f2, fm_far f5, fm_far f6, fm_far f7,
    List.map_nil, List.nil_append, List.append_nil]

theorem e34_fm (D : NorCkt) (v : ℕ) :
    (e34 D).filterMap (fv v) =
      ((e4b D 0).filterMap (fv v) ++ (List.range D.N).flatMap (fun t => (e3 D 0 (t + 1) ++ e4 D 0 (t + 1)).filterMap (fv v))) ++
      ((e4b D 1).filterMap (fv v) ++ (List.range D.N).flatMap (fun t => (e3 D 1 (t + 1) ++ e4 D 1 (t + 1)).filterMap (fv v))) := by
  simp only [e34, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_append, List.filterMap_flatMap]

theorem cn_one (D : NorCkt) (κ i v : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N)
    (f2 : Far v e2) (f5 : Far v (e5 D)) (f6 : Far v (e6 D)) (f7 : Far v (e7 D))
    (fb : ∀ κ' < 2, Far v (e4b D κ'))
    (fo : ∀ κ' < 2, ∀ i', 1 ≤ i' → i' ≤ D.N → (κ' ≠ κ ∨ i' ≠ i) → Far v (e3 D κ' i' ++ e4 D κ' i')) :
    (dissNet D).coreNbr v = ((e3 D κ i ++ e4 D κ i).filterMap (fv v)).map (fun p => (p.1, s34 D * p.2)) := by
  rw [cn_base D v f2 f5 f6 f7, e34_fm, fm_far (fb 0 (by norm_num)), fm_far (fb 1 (by norm_num))]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · rw [fr_one D.N (i - 1) (by omega) _ (fun t ht hti => fm_far (fo 0 (by norm_num) (t + 1) (by omega) (by omega) (Or.inr (by omega)))),
      fr_nil D.N _ (fun t ht => fm_far (fo 1 (by norm_num) (t + 1) (by omega) (by omega) (Or.inl (by omega))))]
    simp only [List.nil_append, List.append_nil, Nat.sub_add_cancel hi]
  · rw [fr_one D.N (i - 1) (by omega) _ (fun t ht hti => fm_far (fo 1 (by norm_num) (t + 1) (by omega) (by omega) (Or.inr (by omega)))),
      fr_nil D.N _ (fun t ht => fm_far (fo 0 (by norm_num) (t + 1) (by omega) (by omega) (Or.inl (by omega))))]
    simp only [List.nil_append, List.append_nil, Nat.sub_add_cancel hi]

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

theorem cn_G (D : NorCkt) (hW : D.WF) (κ i t : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N)
    (ht : 1 ≤ t) (ht' : t ≤ 28) :
    (dissNet D).coreNbr (vg D κ i t) =
      ((e3 D κ i ++ e4 D κ i).filterMap (fv (vg D κ i t))).map (fun p => (p.1, s34 D * p.2)) := by
  have hmn : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  all_goals
    apply cn_one D _ i _ (by omega) hi hiN
    · exact far_e2 _ (by simp only [vg, base, blkSize]; omega)
    · apply far_e5 D _ (by simp only [vg, base, blkSize]; omega) (by omega)
      · intro κ' hκ' r h1 h2; simp only [vg, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
      · intro κ' hκ' r h1 h2 j h3 h4; simp only [vg, vu, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    · apply far_e6 D _ (by simp only [vg, base, blkSize]; omega)
      intro κ' hκ' k h1 h2 j h3; simp only [vg, v7, base, blkSize]
      rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    · apply far_e7 D _ (by simp only [vg, base, blkSize]; omega) hmn
      · intro κ' hκ' r h1 h2; simp only [vg, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
      · intro κ' hκ' k h1 h2 j h3; simp only [vg, v7, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    · intro κ' hκ'
      apply far_e4b D κ' _ hκ' (by simp only [vg, base, blkSize]; omega) <;>
        (simp only [vg, vy, vz, base, blkSize]; rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega)
    · intro κ' hκ' i' h1 h2 hne
      apply far_app
      · apply far_e3 D κ' i' _ (by simp only [vg, base, blkSize]; omega)
        · intro t' ht''; simp only [vg, base, blkSize]
          rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
        · rcases vref_cases D hW κ' i' _ h1 h2 (Or.inl rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
            simp only [vg, vx, base, blkSize] <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
        · rcases vref_cases D hW κ' i' _ h1 h2 (Or.inr rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
            simp only [vg, vx, base, blkSize] <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
      · apply far_e4 D κ' i' _ (by simp only [vg, base, blkSize]; omega) <;>
          (simp only [vg, vy, vz, base, blkSize]; rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega)

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

def SA (L : List (Bool × ℕ)) (b : Bool) : ℕ := (L.map (fun e => if e.1 = b then e.2 else 0)).sum
def SB (L : List (Bool × ℕ)) (b : Bool) : ℕ := (L.map (fun e => if e.1 = b then 0 else e.2)).sum

def R (L : List (Bool × ℕ)) (β b : Bool) : Bool :=
  decide (SA L b < SB L b) || (decide (SA L b = SB L b) && β == b)

theorem fsum (l : List (ℕ × ℕ)) (p : ℕ → Bool) (Q : ℕ) :
    (((l.map (fun e => (e.1, Q * e.2))).filter (fun e => p e.1)).map (fun e => e.2)).sum =
      Q * (l.map (fun e => if p e.1 = true then e.2 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons, ih]; ring
    · rw [ih]; ring

theorem beq_blk (c : ℕ → Bool) (x v : ℕ) : (c x == c v) = (BNet.blk c x == BNet.blk c v) := by
  unfold BNet.blk; cases c x <;> cases c v <;> cases c 0 <;> rfl

theorem ite_blk (c : ℕ → Bool) (x v w : ℕ) :
    (if (c x == c v) = true then w else 0) = (if BNet.blk c x = BNet.blk c v then w else 0) := by
  have e := beq_blk c x v
  simp only [e, beq_iff_eq]

theorem ite_blk' (c : ℕ → Bool) (x v w : ℕ) :
    (if (c x != c v) = true then w else 0) = (if BNet.blk c x = BNet.blk c v then 0 else w) := by
  have e := beq_blk c x v
  simp only [bne, e]
  by_cases h : BNet.blk c x = BNet.blk c v <;> simp [h]

theorem SA_eq (c : ℕ → Bool) (L : List (ℕ × ℕ)) (v : ℕ) :
    (L.map (fun e => if (c e.1 == c v) = true then e.2 else 0)).sum =
      SA (L.map (fun e => (BNet.blk c e.1, e.2))) (BNet.blk c v) := by
  unfold SA; rw [List.map_map]; congr 1; apply List.map_congr_left; intro e _
  exact ite_blk c e.1 v e.2

theorem SB_eq (c : ℕ → Bool) (L : List (ℕ × ℕ)) (v : ℕ) :
    (L.map (fun e => if (c e.1 != c v) = true then e.2 else 0)).sum =
      SB (L.map (fun e => (BNet.blk c e.1, e.2))) (BNet.blk c v) := by
  unfold SB; rw [List.map_map]; congr 1; apply List.map_congr_left; intro e _
  exact ite_blk' c e.1 v e.2

theorem happy_rel (D : NorCkt) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (v : ℕ) (h2 : 2 ≤ v)
    (hV : v < nV D) (Q : ℕ) (L : List (ℕ × ℕ)) (β : Bool) (wb : ℕ)
    (hL : (dissNet D).coreNbr v = L.map (fun e => (e.1, Q * e.2)))
    (hB : (dissNet D).biasNbr c v = [(rawCol c β, wb)])
    (hlw : (dissNet D).lookW v < wb) (hQ : wb + (dissNet D).lookW v < Q) :
    R (L.map (fun e => (BNet.blk c e.1, e.2))) β (BNet.blk c v) = true := by
  have h := hc.2 v h2 hV
  simp only [hL, hB] at h
  have f1 := fsum L (fun x => c x == c v) Q
  have f2 := fsum L (fun x => c x != c v) Q
  rw [f1, f2, SA_eq, SB_eq] at h
  have h01 := hc.1
  unfold R
  generalize SA (L.map (fun e => (BNet.blk c e.1, e.2))) (BNet.blk c v) = A at h ⊢
  generalize SB (L.map (fun e => (BNet.blk c e.1, e.2))) (BNet.blk c v) = B at h ⊢
  have hbias : ((rawCol c β != c v) = true ↔ β ≠ BNet.blk c v) := by
    unfold rawCol BNet.blk
    cases β <;> cases hv : c v <;> cases h0 : c 0 <;> cases h1 : c 1 <;> simp_all
  generalize (dissNet D).lookW v = lw at *
  simp only [List.filter_cons, List.filter_nil] at h
  by_cases hb : β = BNet.blk c v
  · have e1 : (rawCol c β != c v) = false := by
      cases hh : (rawCol c β != c v)
      · rfl
      · exact absurd hb (hbias.mp hh)
    have e2 : (rawCol c β == c v) = true := by
      rw [bne] at e1; simpa using e1
    simp only [e1, e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true,
      if_false, if_true] at h
    rcases Nat.lt_or_ge A B with hab | hab
    · simp [hab]
    · rcases Nat.eq_or_lt_of_le hab with hab | hab
      · simp [hab, hb]
      · have : Q * (B + 1) ≤ Q * A := Nat.mul_le_mul_left Q hab
        rw [Nat.mul_add] at this; omega
  · have e1 : (rawCol c β != c v) = true := hbias.mpr hb
    have e2 : (rawCol c β == c v) = false := by
      rw [bne] at e1; simpa using e1
    simp only [e1, e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true,
      if_false, if_true] at h
    rcases Nat.lt_or_ge A B with hab | hab
    · simp [hab]
    · exfalso
      rcases Nat.eq_or_lt_of_le hab with hab | hab
      · subst hab; omega
      · have : Q * (B + 1) ≤ Q * A := Nat.mul_le_mul_left Q hab
        rw [Nat.mul_add] at this; omega

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

theorem sum_const_map {α : Type} (l : List α) (f : α → ℕ) (k : ℕ) (h : ∀ x, f x = k) :
    (l.map f).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

theorem tot_ge (g : Gadget) : g.outs.length * g.scale ≤ g.tot := by
  unfold Gadget.tot Gadget.edgesAt
  simp only [List.map_append, List.sum_append, List.map_map]
  rw [sum_const_map g.outs ((fun e : ℕ × ℕ × ℕ => e.2.2) ∘ fun rv : ℕ × ℕ => (0 + (rv.1 - g.inputs.length), rv.2, g.scale)) g.scale (fun x => rfl)]
  omega

theorem gTot_ge (l : List Gadget) (g : Gadget) (hg : g ∈ l) : g.tot ≤ gTot l := by
  unfold gTot
  exact List.le_sum_of_mem (List.mem_map_of_mem hg)

theorem gTot12 (D : NorCkt) (hN : 1 ≤ D.N) : 1 ≤ gTot (gad12 D) := by
  obtain ⟨g, hg, hl⟩ : ∃ g ∈ gad12 D, g.outs.length = 16 ∧ g.scale = 1 :=
    ⟨_, List.mem_flatMap.mpr ⟨0, by simp, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩⟩, by simp [copyGad], rfl⟩
  have h1 := gTot_ge _ _ hg
  have h2 := tot_ge g
  rw [hl.1, hl.2] at h2
  omega

theorem gTot13 (D : NorCkt) (hN : 1 ≤ D.N) : 1 ≤ gTot (gad13 D) := by
  obtain ⟨g, hg, hl⟩ : ∃ g ∈ gad13 D, g.outs.length = 12 ∧ g.scale = 1 :=
    ⟨_, List.mem_flatMap.mpr ⟨0, by simp, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩⟩, by simp, rfl⟩
  have h1 := gTot_ge _ _ hg
  have h2 := tot_ge g
  rw [hl.1, hl.2] at h2
  omega

theorem gTot9 (D : NorCkt) : 1 ≤ gTot [gad9 D 0, gad9 D 1] := by
  have h1 := gTot_ge [gad9 D 0, gad9 D 1] (gad9 D 0) (by simp)
  have h2 := tot_ge (gad9 D 0)
  have h3 : (gad9 D 0).outs.length = 2 * (2 * D.N + 2) := by
    simp [gad9]; ring
  have h4 : (gad9 D 0).scale = 1 := rfl
  rw [h3, h4] at h2
  omega

theorem scale_facts (D : NorCkt) (hN : 1 ≤ D.N) :
    b12 D ≤ lightG D ∧ b13 D ≤ lightG D ∧ b9 D ≤ lightG D ∧ 8 * lightG D < s34 D ∧ 0 < b13 D ∧ 0 < b9 D ∧ 0 < b12 D := by
  have h12 := gTot12 D hN
  have h13 := gTot13 D hN
  have h9 := gTot9 D
  have a12 : b12 D ≤ b12 D * gTot (gad12 D) := Nat.le_mul_of_pos_right _ h12
  have a13 : b13 D ≤ b13 D * gTot (gad13 D) := Nat.le_mul_of_pos_right _ h13
  have a9 : b9 D ≤ b9 D * gTot [gad9 D 0, gad9 D 1] := Nat.le_mul_of_pos_right _ h9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lightG; omega
  · unfold lightG; omega
  · unfold lightG; omega
  · unfold s34; omega
  · unfold b13; omega
  · unfold b9; omega
  · unfold b12; omega

end KL2

namespace KL2

def S1 (L : List (Bool × ℕ)) : ℕ := (L.map (fun e => if e.1 = true then e.2 else 0)).sum
def S0 (L : List (Bool × ℕ)) : ℕ := (L.map (fun e => if e.1 = true then 0 else e.2)).sum
def F (L : List (Bool × ℕ)) (β : Bool) : Bool := if S0 L < S1 L then false else if S1 L < S0 L then true else β

theorem SA_t (L : List (Bool × ℕ)) : SA L true = S1 L := rfl
theorem SB_t (L : List (Bool × ℕ)) : SB L true = S0 L := rfl
theorem SA_f (L : List (Bool × ℕ)) : SA L false = S0 L := by
  unfold SA S0; congr 1; apply List.map_congr_left; intro e _; cases e.1 <;> simp
theorem SB_f (L : List (Bool × ℕ)) : SB L false = S1 L := by
  unfold SB S1; congr 1; apply List.map_congr_left; intro e _; cases e.1 <;> simp

theorem R_iff (L : List (Bool × ℕ)) (β v : Bool) : R L β v = true → v = F L β := by
  unfold R F
  cases v
  · rw [SA_f, SB_f]
    intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega) | (rcases h with h | ⟨h, h'⟩ <;> first | omega | exact h'.symm)
  · rw [SA_t, SB_t]
    intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega) | (rcases h with h | ⟨h, h'⟩ <;> first | omega | exact h'.symm)

theorem lw0 (D : NorCkt) (hW : D.WF) (v : ℕ) (h1 : v ≠ 1)
    (hx : ∀ κ' < 2, ∀ k, 1 ≤ k → k ≤ D.n → vx D κ' k ≠ v ∧ v7 D κ' k 4 ≠ v)
    (hy : ∀ κ' < 2, ∀ j, j ≤ 2 * D.N + 1 → vy D κ' j ≠ v)
    (hg : ∀ κ' < 2, ∀ i', 1 ≤ i' → i' ≤ D.N → vg D κ' i' 1 ≠ v ∧ vg D κ' i' 2 ≠ v) :
    (dissNet D).lookW v = 0 := by
  by_contra hne
  rcases (lookW_bound D hW).2.2.2.2 v hne with h | ⟨κ', hκ', ⟨k, a1, a2, a3⟩ | ⟨j, a1, a2⟩ | ⟨i', a1, a2, a3⟩⟩
  · exact h1 h
  · rcases a3 with a3 | a3
    · exact (hx κ' hκ' k a1 a2).1 a3.symm
    · exact (hx κ' hκ' k a1 a2).2 a3.symm
  · exact hy κ' hκ' j a1 a2.symm
  · rcases a3 with a3 | a3
    · exact (hg κ' hκ' i' a1 a2).1 a3.symm
    · exact (hg κ' hκ' i' a1 a2).2 a3.symm

theorem lwG (D : NorCkt) (hW : D.WF) (κ i t : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) (ht : 3 ≤ t) (ht' : t ≤ 28) :
    (dissNet D).lookW (vg D κ i t) = 0 := by
  have hmn : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  apply lw0 D hW
  · simp only [vg, base, blkSize]; omega
  · intro κ' hκ' k h1 h2; simp only [vg, vx, v7, base, blkSize]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  · intro κ' hκ' j h1; simp only [vg, vy, base, blkSize]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  · intro κ' hκ' i' h1 h2; simp only [vg, base, blkSize]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega

theorem lwZ (D : NorCkt) (hW : D.WF) (κ j : ℕ) (hκ : κ < 2) (hj : j ≤ 2 * D.N + 1) :
    (dissNet D).lookW (vz D κ j) = 0 := by
  have hmn : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  apply lw0 D hW
  · simp only [vz, base, blkSize]; omega
  · intro κ' hκ' k h1 h2; simp only [vz, vx, v7, base, blkSize]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  · intro κ' hκ' j' h1; simp only [vz, vy, base, blkSize]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
  · intro κ' hκ' i' h1 h2; simp only [vg, vz, base, blkSize]
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

theorem vg_eq_vg (D : NorCkt) (κ i a b : ℕ) : vg D κ i a = vg D κ i b ↔ a = b := by
  unfold vg; omega

theorem vg_ne0 (D : NorCkt) (κ i a : ℕ) : vg D κ i a ≠ 0 := by unfold vg base; omega

theorem vg_ne1 (D : NorCkt) (κ i a : ℕ) : vg D κ i a ≠ 1 := by unfold vg base; omega

theorem hb0 (c : ℕ → Bool) : BNet.blk c 0 = true := by simp [BNet.blk]

theorem hb1 (c : ℕ → Bool) (h : c 0 ≠ c 1) : BNet.blk c 1 = false := by
  unfold BNet.blk; cases h0 : c 0 <;> cases h1 : c 1 <;> simp_all

theorem p6 (i : ℕ) (hi : 1 ≤ i) : 2 ^ (12 * i + 6) = 2 ^ (12 * i - 2) * 256 := by
  rw [show 12 * i + 6 = (12 * i - 2) + 8 by omega, pow_add]; norm_num

theorem p0 (i : ℕ) (hi : 1 ≤ i) : 2 ^ (12 * i) = 2 ^ (12 * i - 2) * 4 := by
  rw [show 12 * i = (12 * i - 2) + 2 by omega, pow_add]; norm_num

theorem G_ne (D : NorCkt) (hW : D.WF) (κ i t : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) (ht : 1 ≤ t) (ht' : t ≤ 28) :
    vref D κ (D.inp i).1 ≠ vg D κ i t ∧ vref D κ (D.inp i).2 ≠ vg D κ i t ∧ vz D κ (2 * i + 1) ≠ vg D κ i t ∧
    vz D κ (2 * i) ≠ vg D κ i t ∧ vy D κ (2 * i) ≠ vg D κ i t ∧ vy D κ (2 * i + 1) ≠ vg D κ i t ∧
    vy D κ (2 * i - 1) ≠ vg D κ i t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases vref_cases D hW κ i _ hi hiN (Or.inl rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
      simp only [vg, vx, base, blkSize] <;> omega
  · rcases vref_cases D hW κ i _ hi hiN (Or.inr rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
      simp only [vg, vx, base, blkSize] <;> omega
  all_goals simp only [vg, vy, vz, base, blkSize]; omega

theorem vg_range (D : NorCkt) (κ i t : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) (ht' : t ≤ 28) :
    2 ≤ vg D κ i t ∧ vg D κ i t < nV D := by
  simp only [vg, nV, base, blkSize]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega

theorem cnG1 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 1) = [(vref D κ (D.inp i).1, 2048), (0, 1024), (vg D κ i 3, 1024)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 1 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 1 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 1) = F [(BNet.blk c (vref D κ (D.inp i).1), 2048), (true, 1024), (BNet.blk c (vg D κ i 3), 1024)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 1)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 1) < b12 D := ((lookW_bound D hW).2.2.2.1 κ hκ i hi hiN).1
  have h := happy_rel D c hc (vg D κ i 1) (vg_range D κ i 1 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 1 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG1 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 1 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG2 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 2) = [(vref D κ (D.inp i).2, 8), (0, 4), (vg D κ i 4, 4)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 2 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 2 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG2 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 2) = F [(BNet.blk c (vref D κ (D.inp i).2), 8), (true, 4), (BNet.blk c (vg D κ i 4), 4)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 2)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 2) < b12 D := ((lookW_bound D hW).2.2.2.1 κ hκ i hi hiN).2
  have h := happy_rel D c hc (vg D κ i 2) (vg_range D κ i 2 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 2 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG2 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 2 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG3 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 3) = [(vg D κ i 1, 1024), (1, 1024), (vg D κ i 9, 512), (vg D κ i 6, 512)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 3 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 3 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG3 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 3) = F [(BNet.blk c (vg D κ i 1), 1024), (false, 1024), (BNet.blk c (vg D κ i 9), 512), (BNet.blk c (vg D κ i 6), 512)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 3)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 3) < b12 D := (by rw [lwG D hW κ i 3 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 3) (vg_range D κ i 3 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 3 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG3 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 3 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG4 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 4) = [(vg D κ i 2, 4), (1, 4), (vg D κ i 13, 2), (vg D κ i 7, 2)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 4 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 4 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG4 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 4) = F [(BNet.blk c (vg D κ i 2), 4), (false, 4), (BNet.blk c (vg D κ i 13), 2), (BNet.blk c (vg D κ i 7), 2)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 4)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 4) < b12 D := (by rw [lwG D hW κ i 4 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 4) (vg_range D κ i 4 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 4 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG4 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 4 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG5 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 5) = [(vg D κ i 27, 16), (vg D κ i 28, 16), (vg D κ i 17, 8), (vg D κ i 8, 8)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 5 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 5 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG5 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 5) = F [(BNet.blk c (vg D κ i 27), 16), (BNet.blk c (vg D κ i 28), 16), (BNet.blk c (vg D κ i 17), 8), (BNet.blk c (vg D κ i 8), 8)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 5)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 5) < b12 D := (by rw [lwG D hW κ i 5 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 5) (vg_range D κ i 5 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 5 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG5 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 5 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG6 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 6) = [(vg D κ i 12, 512), (vg D κ i 3, 512), (1, 256), (vz D κ (2 * i + 1), 256)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 6 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 6 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG6 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 6) = F [(BNet.blk c (vg D κ i 12), 512), (BNet.blk c (vg D κ i 3), 512), (false, 256), (BNet.blk c (vz D κ (2 * i + 1)), 256)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 6)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 6) < b12 D := (by rw [lwG D hW κ i 6 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 6) (vg_range D κ i 6 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 6 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG6 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 6 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG7 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 7) = [(vg D κ i 16, 2), (vg D κ i 4, 2), (1, 1), (vz D κ (2 * i), 1)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 7 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 7 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG7 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 7) = F [(BNet.blk c (vg D κ i 16), 2), (BNet.blk c (vg D κ i 4), 2), (false, 1), (BNet.blk c (vz D κ (2 * i)), 1)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 7)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 7) < b12 D := (by rw [lwG D hW κ i 7 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 7) (vg_range D κ i 7 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 7 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG7 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 7 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG8 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 8) = [(vg D κ i 20, 8), (vg D κ i 5, 8), (0, 4), (vy D κ (2 * i), 4)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 8 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 8 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG8 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 8) = F [(BNet.blk c (vg D κ i 20), 8), (BNet.blk c (vg D κ i 5), 8), (true, 4), (BNet.blk c (vy D κ (2 * i)), 4)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 8)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 8) < b12 D := (by rw [lwG D hW κ i 8 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 8) (vg_range D κ i 8 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 8 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG8 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 8 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG9 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 9) = [(vg D κ i 3, 512), (vg D κ i 10, 512)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 9 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 9 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG9 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 9) = F [(BNet.blk c (vg D κ i 3), 512), (BNet.blk c (vg D κ i 10), 512)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else BNet.blk c (vg D κ i 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 9)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 9) < b13 D := (by rw [lwG D hW κ i 9 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 9) (vg_range D κ i 9 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 9 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else BNet.blk c (vg D κ i 1))) (b13 D)
    (cnG9 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 9 = vg D κ i (8 + 1) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 1 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG10 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 10) = [(vg D κ i 9, 512), (vg D κ i 0, 512)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 10 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 10 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG10 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 10) = F [(BNet.blk c (vg D κ i 9), 512), (BNet.blk c (vg D κ i 0), 512)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else !BNet.blk c (vg D κ i 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 10)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 10) < b13 D := (by rw [lwG D hW κ i 10 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 10) (vg_range D κ i 10 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 10 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else !BNet.blk c (vg D κ i 1))) (b13 D)
    (cnG10 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 10 = vg D κ i (8 + 2) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 2 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG11 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 11) = [(vg D κ i 0, 512), (vg D κ i 12, 512)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 11 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 11 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG11 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 11) = F [(BNet.blk c (vg D κ i 0), 512), (BNet.blk c (vg D κ i 12), 512)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else true)) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 11)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 11) < b13 D := (by rw [lwG D hW κ i 11 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 11) (vg_range D κ i 11 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 11 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else true)) (b13 D)
    (cnG11 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 11 = vg D κ i (8 + 3) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 3 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG12 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 12) = [(vg D κ i 11, 512), (vg D κ i 6, 512)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 12 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 12 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG12 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 12) = F [(BNet.blk c (vg D κ i 11), 512), (BNet.blk c (vg D κ i 6), 512)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else false)) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 12)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 12) < b13 D := (by rw [lwG D hW κ i 12 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 12) (vg_range D κ i 12 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 12 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else false)) (b13 D)
    (cnG12 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 12 = vg D κ i (8 + 4) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 4 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG13 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 13) = [(vg D κ i 4, 2), (vg D κ i 14, 2)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 13 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 13 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG13 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 13) = F [(BNet.blk c (vg D κ i 4), 2), (BNet.blk c (vg D κ i 14), 2)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else BNet.blk c (vg D κ i 2))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 13)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 13) < b13 D := (by rw [lwG D hW κ i 13 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 13) (vg_range D κ i 13 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 13 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else BNet.blk c (vg D κ i 2))) (b13 D)
    (cnG13 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 13 = vg D κ i (8 + 5) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 5 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG14 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 14) = [(vg D κ i 13, 2), (vg D κ i 0, 2)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 14 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 14 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG14 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 14) = F [(BNet.blk c (vg D κ i 13), 2), (BNet.blk c (vg D κ i 0), 2)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else !BNet.blk c (vg D κ i 2))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 14)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 14) < b13 D := (by rw [lwG D hW κ i 14 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 14) (vg_range D κ i 14 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 14 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else !BNet.blk c (vg D κ i 2))) (b13 D)
    (cnG14 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 14 = vg D κ i (8 + 6) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 6 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG15 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 15) = [(vg D κ i 0, 2), (vg D κ i 16, 2)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 15 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 15 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG15 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 15) = F [(BNet.blk c (vg D κ i 0), 2), (BNet.blk c (vg D κ i 16), 2)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else true)) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 15)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 15) < b13 D := (by rw [lwG D hW κ i 15 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 15) (vg_range D κ i 15 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 15 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else true)) (b13 D)
    (cnG15 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 15 = vg D κ i (8 + 7) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 7 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG16 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 16) = [(vg D κ i 15, 2), (vg D κ i 7, 2)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 16 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 16 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG16 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 16) = F [(BNet.blk c (vg D κ i 15), 2), (BNet.blk c (vg D κ i 7), 2)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else false)) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 16)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 16) < b13 D := (by rw [lwG D hW κ i 16 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 16) (vg_range D κ i 16 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 16 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else false)) (b13 D)
    (cnG16 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 16 = vg D κ i (8 + 8) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 8 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG17 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 17) = [(vg D κ i 5, 8), (vg D κ i 18, 8)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 17 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 17 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG17 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 17) = F [(BNet.blk c (vg D κ i 5), 8), (BNet.blk c (vg D κ i 18), 8)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else (BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 17)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 17) < b13 D := (by rw [lwG D hW κ i 17 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 17) (vg_range D κ i 17 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 17 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else (BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)))) (b13 D)
    (cnG17 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 17 = vg D κ i (8 + 9) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 9 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG18 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 18) = [(vg D κ i 17, 8), (vg D κ i 0, 8)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 18 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 18 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG18 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 18) = F [(BNet.blk c (vg D κ i 17), 8), (BNet.blk c (vg D κ i 0), 8)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else !(BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 18)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 18) < b13 D := (by rw [lwG D hW κ i 18 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 18) (vg_range D κ i 18 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 18 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else !(BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)))) (b13 D)
    (cnG18 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 18 = vg D κ i (8 + 10) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 10 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG19 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 19) = [(vg D κ i 0, 8), (vg D κ i 20, 8)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 19 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 19 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG19 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 19) = F [(BNet.blk c (vg D κ i 0), 8), (BNet.blk c (vg D κ i 20), 8)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else false)) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 19)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 19) < b13 D := (by rw [lwG D hW κ i 19 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 19) (vg_range D κ i 19 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 19 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then true else false)) (b13 D)
    (cnG19 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 19 = vg D κ i (8 + 11) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 11 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG20 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 20) = [(vg D κ i 19, 8), (vg D κ i 8, 8)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 20 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 20 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG20 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 20) = F [(BNet.blk c (vg D κ i 19), 8), (BNet.blk c (vg D κ i 8), 8)] ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else true)) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 20)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 20) < b13 D := (by rw [lwG D hW κ i 20 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 20) (vg_range D κ i 20 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 20 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then false else true)) (b13 D)
    (cnG20 D hW κ i hκ hi hiN) (by
    rw [show vg D κ i 20 = vg D κ i (8 + 12) from rfl, bias_13 D hW c hc.1 κ hκ i hi hiN 12 (by norm_num) (by norm_num)]
    by_cases hp : BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) <;> simp [hp]) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG21 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 21) = [(vref D κ (D.inp i).1, 512), (1, 256), (vg D κ i 23, 256)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 21 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 21 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG21 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 21) = F [(BNet.blk c (vref D κ (D.inp i).1), 512), (false, 256), (BNet.blk c (vg D κ i 23), 256)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 21)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 21) < b12 D := (by rw [lwG D hW κ i 21 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 21) (vg_range D κ i 21 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 21 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG21 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 21 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG22 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 22) = [(vref D κ (D.inp i).2, 128), (1, 64), (vg D κ i 24, 64)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 22 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 22 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG22 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 22) = F [(BNet.blk c (vref D κ (D.inp i).2), 128), (false, 64), (BNet.blk c (vg D κ i 24), 64)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 22)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 22) < b12 D := (by rw [lwG D hW κ i 22 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 22) (vg_range D κ i 22 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 22 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG22 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 22 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG23 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 23) = [(vg D κ i 21, 256), (0, 128), (vg D κ i 25, 128)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 23 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 23 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG23 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 23) = F [(BNet.blk c (vg D κ i 21), 256), (true, 128), (BNet.blk c (vg D κ i 25), 128)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 23)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 23) < b12 D := (by rw [lwG D hW κ i 23 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 23) (vg_range D κ i 23 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 23 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG23 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 23 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG24 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 24) = [(vg D κ i 22, 64), (0, 32), (vg D κ i 28, 32)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 24 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 24 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG24 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 24) = F [(BNet.blk c (vg D κ i 22), 64), (true, 32), (BNet.blk c (vg D κ i 28), 32)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 24)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 24) < b12 D := (by rw [lwG D hW κ i 24 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 24) (vg_range D κ i 24 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 24 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG24 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 24 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG25 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 25) = [(vg D κ i 23, 128), (1, 64), (vg D κ i 26, 64)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 25 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 25 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG25 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 25) = F [(BNet.blk c (vg D κ i 23), 128), (false, 64), (BNet.blk c (vg D κ i 26), 64)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 25)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 25) < b12 D := (by rw [lwG D hW κ i 25 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 25) (vg_range D κ i 25 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 25 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG25 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 25 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG26 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 26) = [(vg D κ i 25, 64), (0, 32), (vg D κ i 27, 32)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 26 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 26 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG26 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 26) = F [(BNet.blk c (vg D κ i 25), 64), (true, 32), (BNet.blk c (vg D κ i 27), 32)] (BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 26)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 26) < b12 D := (by rw [lwG D hW κ i 26 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 26) (vg_range D κ i 26 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 26 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG26 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).1 26 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG27 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 27) = [(vg D κ i 26, 32), (1, 32), (vg D κ i 28, 16), (vg D κ i 5, 16)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 27 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 27 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG27 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 27) = F [(BNet.blk c (vg D κ i 26), 32), (false, 32), (BNet.blk c (vg D κ i 28), 16), (BNet.blk c (vg D κ i 5), 16)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 27)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 27) < b12 D := (by rw [lwG D hW κ i 27 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 27) (vg_range D κ i 27 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 27 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG27 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 27 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

theorem cnG28 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vg D κ i 28) = [(vg D κ i 27, 16), (vg D κ i 5, 16), (vg D κ i 24, 32), (1, 32)].map (fun e => (e.1, s34 D * 2 ^ (12 * i - 2) * e.2)) := by
  obtain ⟨hI1, hI2, hz1, hz2, hy2, hy1, hy3⟩ := G_ne D hW κ i 28 hκ hi hiN (by norm_num) (by norm_num)
  rw [cn_G D hW κ i 28 hκ hi hiN (by norm_num) (by norm_num)]
  simp [e3, e4, fv, vg_eq_vg, hI1, hI2, hz1, hz2, hy2, hy1, hy3, p6 i hi, p0 i hi, Ne.symm (vg_ne0 D κ i _),
    Ne.symm (vg_ne1 D κ i _), vg_ne0, vg_ne1, mul_assoc]

theorem RG28 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vg D κ i 28) = F [(BNet.blk c (vg D κ i 27), 16), (BNet.blk c (vg D κ i 5), 16), (BNet.blk c (vg D κ i 24), 32), (false, 32)] (!BNet.blk c (vy D κ (2 * i + 1))) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hlg := (lookW_bound D hW).1 (vg D κ i 28)
  have hpow : 1 ≤ 2 ^ (12 * i - 2) := Nat.one_le_two_pow
  have hQ : s34 D ≤ s34 D * 2 ^ (12 * i - 2) := Nat.le_mul_of_pos_right _ hpow
  have hlw : (dissNet D).lookW (vg D κ i 28) < b12 D := (by rw [lwG D hW κ i 28 hκ hi hiN (by norm_num) (by norm_num)]; omega)
  have h := happy_rel D c hc (vg D κ i 28) (vg_range D κ i 28 hκ hi hiN (by norm_num)).1
    (vg_range D κ i 28 hκ hi hiN (by norm_num)).2 (s34 D * 2 ^ (12 * i - 2)) _ (!BNet.blk c (vy D κ (2 * i + 1))) (b12 D)
    (cnG28 D hW κ i hκ hi hiN) ((bias_12 D hW c hc.1 κ hκ i hi hiN).2 28 (by simp)) hlw (by omega)
  have h' := R_iff _ _ _ h
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using h'

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

theorem cn_twoA (D : NorCkt) (κ a v : ℕ) (hκ : κ < 2) (ha : 1 ≤ a) (haN : a + 1 ≤ D.N)
    (f2 : Far v e2) (f5 : Far v (e5 D)) (f6 : Far v (e6 D)) (f7 : Far v (e7 D))
    (fb : ∀ κ' < 2, Far v (e4b D κ'))
    (fo : ∀ κ' < 2, ∀ i', 1 ≤ i' → i' ≤ D.N → (κ' ≠ κ ∨ (i' ≠ a ∧ i' ≠ a + 1)) → Far v (e3 D κ' i' ++ e4 D κ' i')) :
    (dissNet D).coreNbr v = ((e3 D κ a ++ e4 D κ a).filterMap (fv v) ++
      (e3 D κ (a + 1) ++ e4 D κ (a + 1)).filterMap (fv v)).map (fun p => (p.1, s34 D * p.2)) := by
  rw [cn_base D v f2 f5 f6 f7, e34_fm, fm_far (fb 0 (by norm_num)), fm_far (fb 1 (by norm_num))]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · rw [fr_two D.N (a - 1) (by omega) _ (fun t ht h1 h2 => fm_far (fo 0 (by norm_num) (t + 1) (by omega) (by omega) (Or.inr (by omega)))),
      fr_nil D.N _ (fun t ht => fm_far (fo 1 (by norm_num) (t + 1) (by omega) (by omega) (Or.inl (by omega))))]
    simp only [List.nil_append, List.append_nil, Nat.sub_add_cancel ha]
  · rw [fr_two D.N (a - 1) (by omega) _ (fun t ht h1 h2 => fm_far (fo 1 (by norm_num) (t + 1) (by omega) (by omega) (Or.inr (by omega)))),
      fr_nil D.N _ (fun t ht => fm_far (fo 0 (by norm_num) (t + 1) (by omega) (by omega) (Or.inl (by omega))))]
    simp only [List.nil_append, List.append_nil, Nat.sub_add_cancel ha]

theorem cn_twoB (D : NorCkt) (κ v : ℕ) (hκ : κ < 2) (hN : 1 ≤ D.N)
    (f2 : Far v e2) (f5 : Far v (e5 D)) (f6 : Far v (e6 D)) (f7 : Far v (e7 D))
    (fb : ∀ κ' < 2, κ' ≠ κ → Far v (e4b D κ'))
    (fo : ∀ κ' < 2, ∀ i', 1 ≤ i' → i' ≤ D.N → (κ' ≠ κ ∨ i' ≠ 1) → Far v (e3 D κ' i' ++ e4 D κ' i')) :
    (dissNet D).coreNbr v = ((e4b D κ).filterMap (fv v) ++
      (e3 D κ 1 ++ e4 D κ 1).filterMap (fv v)).map (fun p => (p.1, s34 D * p.2)) := by
  rw [cn_base D v f2 f5 f6 f7, e34_fm]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  · rw [fm_far (fb 1 (by norm_num) (by norm_num)),
      fr_one D.N 0 (by omega) _ (fun t ht h1 => fm_far (fo 0 (by norm_num) (t + 1) (by omega) (by omega) (Or.inr (by omega)))),
      fr_nil D.N _ (fun t ht => fm_far (fo 1 (by norm_num) (t + 1) (by omega) (by omega) (Or.inl (by omega))))]
    simp only [List.nil_append, List.append_nil]
  · rw [fm_far (fb 0 (by norm_num) (by norm_num)),
      fr_one D.N 0 (by omega) _ (fun t ht h1 => fm_far (fo 1 (by norm_num) (t + 1) (by omega) (by omega) (Or.inr (by omega)))),
      fr_nil D.N _ (fun t ht => fm_far (fo 0 (by norm_num) (t + 1) (by omega) (by omega) (Or.inl (by omega))))]
    simp only [List.nil_append, List.append_nil]

theorem yz_far (D : NorCkt) (hW : D.WF) (κ v off : ℕ) (hκ : κ < 2)
    (hv : v = 6 + κ * blkSize D + D.n + 29 * D.N + 4 * D.m + off) (hoff : off < 4 * D.N + 4) :
    Far v e2 ∧ Far v (e5 D) ∧ Far v (e6 D) ∧ Far v (e7 D) ∧
    (∀ κ' < 2, ∀ i', 1 ≤ i' → i' ≤ D.N → Far v (e3 D κ' i')) ∧
    (∀ κ' < 2, κ' ≠ κ → Far v (e4b D κ') ∧ ∀ i', 1 ≤ i' → i' ≤ D.N → Far v (e4 D κ' i')) := by
  have hmn : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  subst hv
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact far_e2 _ (by omega)
    · apply far_e5 D _ (by omega) (by omega)
      · intro κ' hκ' r h1 h2; simp only [vg, vx, vu, vy, vz, v7, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
      · intro κ' hκ' r h1 h2 j h3 h4; simp only [vg, vx, vu, vy, vz, v7, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    · apply far_e6 D _ (by omega)
      intro κ' hκ' k h1 h2 j h3; simp only [vg, vx, vu, vy, vz, v7, base, blkSize]
      rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    · apply far_e7 D _ (by omega) hmn
      · intro κ' hκ' r h1 h2; simp only [vg, vx, vu, vy, vz, v7, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
      · intro κ' hκ' k h1 h2 j h3; simp only [vg, vx, vu, vy, vz, v7, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    · intro κ' hκ' i' h1 h2
      apply far_e3 D κ' i' _ (by omega)
      · intro t' ht''; simp only [vg, vx, vu, vy, vz, v7, base, blkSize]
        rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
      · rcases vref_cases D hW κ' i' _ h1 h2 (Or.inl rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
          simp only [vg, vx, vu, vy, vz, v7, base, blkSize] <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
      · rcases vref_cases D hW κ' i' _ h1 h2 (Or.inr rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
          simp only [vg, vx, vu, vy, vz, v7, base, blkSize] <;> rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> omega
    · intro κ' hκ' hne
      rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl
      all_goals first
        | (exfalso; exact hne rfl)
        | (refine ⟨?_, ?_⟩
           · apply far_e4b D _ _ (by norm_num) (by omega) <;> (simp only [vg, vx, vu, vy, vz, v7, base, blkSize]; omega)
           · intro i' h1 h2
             apply far_e4 D _ i' _ (by omega) <;> (simp only [vg, vx, vu, vy, vz, v7, base, blkSize]; omega))

set_option maxHeartbeats 2000000 in
theorem cnf_Z1 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vz D κ (2 * i + 1)) =
      ((e3 D κ i ++ e4 D κ i).filterMap (fv (vz D κ (2 * i + 1)))).map (fun p => (p.1, s34 D * p.2)) := by
  obtain ⟨f2, f5, f6, f7, f3, fo⟩ := yz_far D hW κ (vz D κ (2 * i + 1)) (2 * D.N + 2 + (2 * i + 1)) hκ (by simp only [vy, vz, base]; try ring) (by omega)
  apply cn_one D κ i _ hκ hi hiN f2 f5 f6 f7
  · intro κ' hκ'
    by_cases h : κ' = κ
    · subst h
      apply far_e4b D _ _ hκ' (by simp only [vy, vz, base]; omega) <;> (simp only [vy, vz]; omega)
    · exact (fo κ' hκ' h).1
  · intro κ' hκ' i' h1 h2 hne
    apply far_app (f3 κ' hκ' i' h1 h2)
    by_cases h : κ' = κ
    · subst h
      have hne' : i' ≠ i := by omega
      apply far_e4 D _ i' _ (by simp only [vy, vz, base]; omega) <;> (simp only [vg, vy, vz, base]; omega)
    · exact (fo κ' hκ' h).2 i' h1 h2

set_option maxHeartbeats 2000000 in
theorem cnf_Z2 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vz D κ (2 * i)) =
      ((e3 D κ i ++ e4 D κ i).filterMap (fv (vz D κ (2 * i)))).map (fun p => (p.1, s34 D * p.2)) := by
  obtain ⟨f2, f5, f6, f7, f3, fo⟩ := yz_far D hW κ (vz D κ (2 * i)) (2 * D.N + 2 + 2 * i) hκ (by simp only [vy, vz, base]; try ring) (by omega)
  apply cn_one D κ i _ hκ hi hiN f2 f5 f6 f7
  · intro κ' hκ'
    by_cases h : κ' = κ
    · subst h
      apply far_e4b D _ _ hκ' (by simp only [vy, vz, base]; omega) <;> (simp only [vy, vz]; omega)
    · exact (fo κ' hκ' h).1
  · intro κ' hκ' i' h1 h2 hne
    apply far_app (f3 κ' hκ' i' h1 h2)
    by_cases h : κ' = κ
    · subst h
      have hne' : i' ≠ i := by omega
      apply far_e4 D _ i' _ (by simp only [vy, vz, base]; omega) <;> (simp only [vg, vy, vz, base]; omega)
    · exact (fo κ' hκ' h).2 i' h1 h2

set_option maxHeartbeats 2000000 in
theorem cnf_Y2 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vy D κ (2 * i)) =
      ((e3 D κ i ++ e4 D κ i).filterMap (fv (vy D κ (2 * i)))).map (fun p => (p.1, s34 D * p.2)) := by
  obtain ⟨f2, f5, f6, f7, f3, fo⟩ := yz_far D hW κ (vy D κ (2 * i)) (2 * i) hκ (by simp only [vy, vz, base]; try ring) (by omega)
  apply cn_one D κ i _ hκ hi hiN f2 f5 f6 f7
  · intro κ' hκ'
    by_cases h : κ' = κ
    · subst h
      apply far_e4b D _ _ hκ' (by simp only [vy, vz, base]; omega) <;> (simp only [vy, vz]; omega)
    · exact (fo κ' hκ' h).1
  · intro κ' hκ' i' h1 h2 hne
    apply far_app (f3 κ' hκ' i' h1 h2)
    by_cases h : κ' = κ
    · subst h
      have hne' : i' ≠ i := by omega
      apply far_e4 D _ i' _ (by simp only [vy, vz, base]; omega) <;> (simp only [vg, vy, vz, base]; omega)
    · exact (fo κ' hκ' h).2 i' h1 h2

set_option maxHeartbeats 2000000 in
theorem cnf_Y1A (D : NorCkt) (hW : D.WF) (κ a : ℕ) (hκ : κ < 2) (ha : 1 ≤ a) (haN : a + 1 ≤ D.N) :
    (dissNet D).coreNbr (vy D κ (2 * a + 1)) =
      ((e3 D κ a ++ e4 D κ a).filterMap (fv (vy D κ (2 * a + 1))) ++
        (e3 D κ (a + 1) ++ e4 D κ (a + 1)).filterMap (fv (vy D κ (2 * a + 1)))).map (fun p => (p.1, s34 D * p.2)) := by
  obtain ⟨f2, f5, f6, f7, f3, fo⟩ := yz_far D hW κ (vy D κ (2 * a + 1)) (2 * a + 1) hκ (by simp only [vy, base]; try ring) (by omega)
  apply cn_twoA D κ a _ hκ ha haN f2 f5 f6 f7
  · intro κ' hκ'
    by_cases h : κ' = κ
    · subst h
      apply far_e4b D _ _ hκ' (by simp only [vy, base]; omega) <;> (simp only [vy, vz]; omega)
    · exact (fo κ' hκ' h).1
  · intro κ' hκ' i' h1 h2 hne
    apply far_app (f3 κ' hκ' i' h1 h2)
    by_cases h : κ' = κ
    · subst h
      have hne' : i' ≠ a ∧ i' ≠ a + 1 := by omega
      apply far_e4 D _ i' _ (by simp only [vy, base]; omega) <;> (simp only [vg, vy, vz, base]; omega)
    · exact (fo κ' hκ' h).2 i' h1 h2

set_option maxHeartbeats 2000000 in
theorem cnf_Y1B (D : NorCkt) (hW : D.WF) (κ : ℕ) (hκ : κ < 2) (hN : 1 ≤ D.N) :
    (dissNet D).coreNbr (vy D κ 1) =
      ((e4b D κ).filterMap (fv (vy D κ 1)) ++
        (e3 D κ 1 ++ e4 D κ 1).filterMap (fv (vy D κ 1))).map (fun p => (p.1, s34 D * p.2)) := by
  obtain ⟨f2, f5, f6, f7, f3, fo⟩ := yz_far D hW κ (vy D κ 1) 1 hκ (by simp only [vy, base]; try ring) (by omega)
  apply cn_twoB D κ _ hκ hN f2 f5 f6 f7
  · intro κ' hκ' h
    exact (fo κ' hκ' h).1
  · intro κ' hκ' i' h1 h2 hne
    apply far_app (f3 κ' hκ' i' h1 h2)
    by_cases h : κ' = κ
    · subst h
      have hne' : i' ≠ 1 := by omega
      apply far_e4 D _ i' _ (by simp only [vy, base]; omega) <;> (simp only [vg, vy, vz, base]; omega)
    · exact (fo κ' hκ' h).2 i' h1 h2

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

theorem q4 (i k : ℕ) : 2 ^ (4 * i + 1 + k) = 2 ^ (4 * i + 1) * 2 ^ k := pow_add _ _ _

theorem YZ_ne (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) (w : ℕ)
    (hw : w = vz D κ (2 * i + 1) ∨ w = vz D κ (2 * i) ∨ w = vy D κ (2 * i) ∨ w = vy D κ (2 * i - 1)) :
    (∀ t ≤ 28, vg D κ i t ≠ w) ∧ vref D κ (D.inp i).1 ≠ w ∧ vref D κ (D.inp i).2 ≠ w ∧ (0 : ℕ) ≠ w ∧ (1 : ℕ) ≠ w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; rcases hw with rfl | rfl | rfl | rfl <;> simp only [vg, vy, vz, base, blkSize] <;> omega
  · rcases vref_cases D hW κ i _ hi hiN (Or.inl rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
      rcases hw with rfl | rfl | rfl | rfl <;> simp only [vg, vx, vy, vz, base, blkSize] <;> omega
  · rcases vref_cases D hW κ i _ hi hiN (Or.inr rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
      rcases hw with rfl | rfl | rfl | rfl <;> simp only [vg, vx, vy, vz, base, blkSize] <;> omega
  · rcases hw with rfl | rfl | rfl | rfl <;> simp only [vy, vz, base, blkSize] <;> omega
  · rcases hw with rfl | rfl | rfl | rfl <;> simp only [vy, vz, base, blkSize] <;> omega

theorem cnZ1 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vz D κ (2 * i + 1)) =
      [(vg D κ i 6, 2 ^ (12 * i - 2) * 256), (vy D κ (2 * i + 1), 2 ^ (4 * i + 1) * 16),
        (1, 2 ^ (12 * i - 2) * 256 + 2 ^ (4 * i + 1) * 8), (vy D κ (2 * i), 2 ^ (4 * i + 1) * 8)].map
        (fun e => (e.1, s34 D * e.2)) := by
  obtain ⟨hg, hr1, hr2, h0, h1⟩ := YZ_ne D hW κ i hκ hi hiN _ (Or.inl rfl)
  have a1 : vz D κ (2 * i) ≠ vz D κ (2 * i + 1) := by simp only [vz]; omega
  have a2 : vy D κ (2 * i) ≠ vz D κ (2 * i + 1) := by simp only [vy, vz]; omega
  have a3 : vy D κ (2 * i + 1) ≠ vz D κ (2 * i + 1) := by simp only [vy, vz]; omega
  have a4 : vy D κ (2 * i - 1) ≠ vz D κ (2 * i + 1) := by simp only [vy, vz]; omega
  rw [cnf_Z1 D hW κ i hκ hi hiN]
  simp [e3, e4, fv, hg, hr1, hr2, h0, h1, Ne.symm h0, Ne.symm h1, a1, a2, a3, a4, p6 i hi,
    show 2 ^ (4 * i + 5) = 2 ^ (4 * i + 1) * 16 by rw [show 4 * i + 5 = 4 * i + 1 + 4 by omega, pow_add]; norm_num,
    show 2 ^ (4 * i + 4) = 2 ^ (4 * i + 1) * 8 by rw [show 4 * i + 4 = 4 * i + 1 + 3 by omega, pow_add]; norm_num]

theorem cnY2 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vy D κ (2 * i)) =
      [(vg D κ i 8, 2 ^ (12 * i - 2) * 4), (vz D κ (2 * i + 1), 2 ^ (4 * i + 1) * 8),
        (0, 2 ^ (12 * i - 2) * 4 + 2 ^ (4 * i + 1) * 4), (vz D κ (2 * i), 2 ^ (4 * i + 1) * 4)].map
        (fun e => (e.1, s34 D * e.2)) := by
  obtain ⟨hg, hr1, hr2, h0, h1⟩ := YZ_ne D hW κ i hκ hi hiN _ (Or.inr (Or.inr (Or.inl rfl)))
  have a1 : vz D κ (2 * i) ≠ vy D κ (2 * i) := by simp only [vy, vz]; omega
  have a2 : vz D κ (2 * i + 1) ≠ vy D κ (2 * i) := by simp only [vy, vz]; omega
  have a3 : vy D κ (2 * i + 1) ≠ vy D κ (2 * i) := by simp only [vy]; omega
  have a4 : vy D κ (2 * i - 1) ≠ vy D κ (2 * i) := by simp only [vy]; omega
  rw [cnf_Y2 D hW κ i hκ hi hiN]
  simp [e3, e4, fv, hg, hr1, hr2, h0, h1, Ne.symm h0, Ne.symm h1, a1, a2, a3, a4, p0 i hi,
    show 2 ^ (4 * i + 4) = 2 ^ (4 * i + 1) * 8 by rw [show 4 * i + 4 = 4 * i + 1 + 3 by omega, pow_add]; norm_num,
    show 2 ^ (4 * i + 3) = 2 ^ (4 * i + 1) * 4 by rw [show 4 * i + 3 = 4 * i + 1 + 2 by omega, pow_add]; norm_num]

theorem cnZ2 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vz D κ (2 * i)) =
      [(vg D κ i 7, 2 ^ (12 * i - 2)), (vy D κ (2 * i), 2 ^ (4 * i + 1) * 4),
        (1, 2 ^ (12 * i - 2) + 2 ^ (4 * i + 1) * 2), (vy D κ (2 * i - 1), 2 ^ (4 * i + 1) * 2)].map
        (fun e => (e.1, s34 D * e.2)) := by
  obtain ⟨hg, hr1, hr2, h0, h1⟩ := YZ_ne D hW κ i hκ hi hiN _ (Or.inr (Or.inl rfl))
  have a1 : vz D κ (2 * i + 1) ≠ vz D κ (2 * i) := by simp only [vz]; omega
  have a2 : vy D κ (2 * i) ≠ vz D κ (2 * i) := by simp only [vy, vz]; omega
  have a3 : vy D κ (2 * i + 1) ≠ vz D κ (2 * i) := by simp only [vy, vz]; omega
  have a4 : vy D κ (2 * i - 1) ≠ vz D κ (2 * i) := by simp only [vy, vz]; omega
  rw [cnf_Z2 D hW κ i hκ hi hiN]
  simp [e3, e4, fv, hg, hr1, hr2, h0, h1, Ne.symm h0, Ne.symm h1, a1, a2, a3, a4,
    show 2 ^ (4 * i + 3) = 2 ^ (4 * i + 1) * 4 by rw [show 4 * i + 3 = 4 * i + 1 + 2 by omega, pow_add]; norm_num,
    show 2 ^ (4 * i + 2) = 2 ^ (4 * i + 1) * 2 by rw [show 4 * i + 2 = 4 * i + 1 + 1 by omega, pow_add]; norm_num]

theorem cnY1a (D : NorCkt) (hW : D.WF) (κ a : ℕ) (hκ : κ < 2) (ha : 1 ≤ a) (haN : a + 1 ≤ D.N) :
    (dissNet D).coreNbr (vy D κ (2 * a + 1)) =
      [(0, 2 ^ (4 * a + 5)), (vz D κ (2 * a + 1), 2 ^ (4 * a + 5)), (vz D κ (2 * (a + 1)), 2 ^ (4 * a + 5) * 2)].map
        (fun e => (e.1, s34 D * e.2)) := by
  have hv : vy D κ (2 * a + 1) = vy D κ (2 * (a + 1) - 1) := by congr 1
  obtain ⟨hg, hr1, hr2, h0, h1⟩ := YZ_ne D hW κ (a + 1) hκ (by omega) haN _ (Or.inr (Or.inr (Or.inr rfl)))
  rw [← hv] at hg hr1 hr2 h0 h1
  have hga : ∀ t ≤ 28, vg D κ a t ≠ vy D κ (2 * a + 1) := by
    intro t ht; simp only [vg, vy, base, blkSize]; omega
  have hra1 : vref D κ (D.inp a).1 ≠ vy D κ (2 * a + 1) := by
    rcases vref_cases D hW κ a _ ha (by omega) (Or.inl rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
      simp only [vg, vx, vy, base, blkSize] <;> omega
  have hra2 : vref D κ (D.inp a).2 ≠ vy D κ (2 * a + 1) := by
    rcases vref_cases D hW κ a _ ha (by omega) (Or.inr rfl) with ⟨r', a1, a2, a3⟩ | ⟨k, a1, a2, a3⟩ <;> rw [a3] <;>
      simp only [vg, vx, vy, base, blkSize] <;> omega
  have b1 : ∀ j, vz D κ j ≠ vy D κ (2 * a + 1) := by intro j; simp only [vy, vz]; omega
  have b2 : ∀ j, j ≠ 2 * a + 1 → vy D κ j ≠ vy D κ (2 * a + 1) := by intro j hj; simp only [vy]; omega
  have b3 : vy D κ (2 * (a + 1) - 1) = vy D κ (2 * a + 1) := hv.symm
  rw [cnf_Y1A D hW κ a hκ ha haN]
  simp [e3, e4, fv, hg, hr1, hr2, h0, h1, Ne.symm h0, Ne.symm h1, hga, hra1, hra2, b1, b3,
    b2 (2 * a) (by omega), b2 (2 * a - 1) (by omega), b2 (2 * (a + 1)) (by omega), b2 (2 * (a + 1) + 1) (by omega),
    show 2 ^ (4 * (a + 1) + 2) = 2 ^ (4 * a + 5) * 2 by rw [show 4 * (a + 1) + 2 = 4 * a + 5 + 1 by omega, pow_add]; norm_num]

theorem cnY1b (D : NorCkt) (hW : D.WF) (κ : ℕ) (hκ : κ < 2) (hN : 1 ≤ D.N) :
    (dissNet D).coreNbr (vy D κ 1) =
      [(0, 2 ^ 5), (vz D κ 1, 2 ^ 5), (vz D κ 2, 2 ^ 5 * 2)].map (fun e => (e.1, s34 D * e.2)) := by
  obtain ⟨hg, hr1, hr2, h0, h1⟩ := YZ_ne D hW κ 1 hκ (by omega) hN _ (Or.inr (Or.inr (Or.inr rfl)))
  have b1 : ∀ j, vz D κ j ≠ vy D κ 1 := by intro j; simp only [vy, vz]; omega
  have b2 : ∀ j, j ≠ 1 → vy D κ j ≠ vy D κ 1 := by intro j hj; simp only [vy]; omega
  have b4 : vd κ ≠ vy D κ 1 := by simp only [vd, vy, base, blkSize]; omega
  have b5 : vd (1 - κ) ≠ vy D κ 1 := by simp only [vd, vy, base, blkSize]; omega
  rw [cnf_Y1B D hW κ hκ hN]
  simp [e4b, e3, e4, fv, hg, hr1, hr2, h0, h1, Ne.symm h0, Ne.symm h1, b1, b4, b5, Ne.symm b4, Ne.symm b5,
    b2 0 (by omega), b2 2 (by omega), b2 3 (by omega), b2 (2 * D.N + 1) (by omega)]

theorem cnY1 (D : NorCkt) (hW : D.WF) (κ i : ℕ) (hκ : κ < 2) (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    (dissNet D).coreNbr (vy D κ (2 * i - 1)) =
      [(0, 2 ^ (4 * i + 1)), (vz D κ (2 * i - 1), 2 ^ (4 * i + 1)), (vz D κ (2 * i), 2 ^ (4 * i + 1) * 2)].map
        (fun e => (e.1, s34 D * e.2)) := by
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | h2
  · exact cnY1b D hW κ hκ hiN
  · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    have e1 : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
    have e2 : 4 * (a + 1) + 1 = 4 * a + 5 := by omega
    rw [e1, e2]
    exact cnY1a D hW κ a hκ (by omega) hiN

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace KL2

theorem yz_range (D : NorCkt) (κ j : ℕ) (hκ : κ < 2) (hj : j ≤ 2 * D.N + 1) :
    (2 ≤ vy D κ j ∧ vy D κ j < nV D) ∧ (2 ≤ vz D κ j ∧ vz D κ j < nV D) := by
  simp only [vy, vz, nV, base, blkSize]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> omega

theorem RZ1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vz D κ (2 * i + 1)) = F [(BNet.blk c (vg D κ i 6), 2 ^ (12 * i - 2) * 256),
      (BNet.blk c (vy D κ (2 * i + 1)), 2 ^ (4 * i + 1) * 16), (false, 2 ^ (12 * i - 2) * 256 + 2 ^ (4 * i + 1) * 8),
      (BNet.blk c (vy D κ (2 * i)), 2 ^ (4 * i + 1) * 8)] (unnat9 D c κ) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hl := lwZ D hW κ (2 * i + 1) hκ (by omega)
  have hr := (yz_range D κ (2 * i + 1) hκ (by omega)).2
  have h := happy_rel D c hc _ hr.1 hr.2 (s34 D) _ (unnat9 D c κ) (b9 D) (cnZ1 D hW κ i hκ hi hiN)
    (bias_9 D hW c hc.1 κ hκ (2 * i + 1) (by omega)).2 (by omega) (by omega)
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using R_iff _ _ _ h

theorem RZ2 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vz D κ (2 * i)) = F [(BNet.blk c (vg D κ i 7), 2 ^ (12 * i - 2)),
      (BNet.blk c (vy D κ (2 * i)), 2 ^ (4 * i + 1) * 4), (false, 2 ^ (12 * i - 2) + 2 ^ (4 * i + 1) * 2),
      (BNet.blk c (vy D κ (2 * i - 1)), 2 ^ (4 * i + 1) * 2)] (unnat9 D c κ) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hl := lwZ D hW κ (2 * i) hκ (by omega)
  have hr := (yz_range D κ (2 * i) hκ (by omega)).2
  have h := happy_rel D c hc _ hr.1 hr.2 (s34 D) _ (unnat9 D c κ) (b9 D) (cnZ2 D hW κ i hκ hi hiN)
    (bias_9 D hW c hc.1 κ hκ (2 * i) (by omega)).2 (by omega) (by omega)
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using R_iff _ _ _ h

theorem RY2 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vy D κ (2 * i)) = F [(BNet.blk c (vg D κ i 8), 2 ^ (12 * i - 2) * 4),
      (BNet.blk c (vz D κ (2 * i + 1)), 2 ^ (4 * i + 1) * 8), (true, 2 ^ (12 * i - 2) * 4 + 2 ^ (4 * i + 1) * 4),
      (BNet.blk c (vz D κ (2 * i)), 2 ^ (4 * i + 1) * 4)] (!unnat9 D c κ) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hl := (lookW_bound D hW).2.2.1 κ hκ (2 * i) (by omega)
  have hl' := (lookW_bound D hW).1 (vy D κ (2 * i))
  have hr := (yz_range D κ (2 * i) hκ (by omega)).1
  have h := happy_rel D c hc _ hr.1 hr.2 (s34 D) _ (!unnat9 D c κ) (b9 D) (cnY2 D hW κ i hκ hi hiN)
    (bias_9 D hW c hc.1 κ hκ (2 * i) (by omega)).1 hl (by omega)
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using R_iff _ _ _ h

theorem RY1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ i : ℕ) (hκ : κ < 2)
    (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    BNet.blk c (vy D κ (2 * i - 1)) = F [(true, 2 ^ (4 * i + 1)),
      (BNet.blk c (vz D κ (2 * i - 1)), 2 ^ (4 * i + 1)), (BNet.blk c (vz D κ (2 * i)), 2 ^ (4 * i + 1) * 2)]
      (!unnat9 D c κ) := by
  have hN : 1 ≤ D.N := by omega
  obtain ⟨s12, s13, s9, s34', p13, p9, p12⟩ := scale_facts D hN
  have hl := (lookW_bound D hW).2.2.1 κ hκ (2 * i - 1) (by omega)
  have hl' := (lookW_bound D hW).1 (vy D κ (2 * i - 1))
  have hr := (yz_range D κ (2 * i - 1) hκ (by omega)).1
  have h := happy_rel D c hc _ hr.1 hr.2 (s34 D) _ (!unnat9 D c κ) (b9 D) (cnY1 D hW κ i hκ hi hiN)
    (bias_9 D hW c hc.1 κ hκ (2 * i - 1) (by omega)).1 hl (by omega)
  simpa only [List.map_cons, List.map_nil, hb0 c, hb1 c hc.1] using R_iff _ _ _ h

theorem pq (i : ℕ) (hi : 1 ≤ i) : 0 < 2 ^ (4 * i + 1) ∧ 32 * 2 ^ (4 * i + 1) ≤ 2 ^ (12 * i - 2) := by
  refine ⟨by positivity, ?_⟩
  have : 32 * 2 ^ (4 * i + 1) = 2 ^ (4 * i + 6) := by
    rw [show 4 * i + 6 = 4 * i + 1 + 5 by omega, pow_add]; ring
  rw [this]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end KL2

namespace KL2

section Pure
variable {g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 I1 I2 Y Yp z1 z2 y2 zm U : Bool} {p q : ℕ}
variable (e1 : g1 = F [(I1, 2048), (true, 1024), (g3, 1024)] (Y))
variable (e2 : g2 = F [(I2, 8), (true, 4), (g4, 4)] (Y))
variable (e3 : g3 = F [(g1, 1024), (false, 1024), (g9, 512), (g6, 512)] (!Y))
variable (e4 : g4 = F [(g2, 4), (false, 4), (g13, 2), (g7, 2)] (!Y))
variable (e5 : g5 = F [(g27, 16), (g28, 16), (g17, 8), (g8, 8)] (Y))
variable (e6 : g6 = F [(g12, 512), (g3, 512), (false, 256), (z1, 256)] (Y))
variable (e7 : g7 = F [(g16, 2), (g4, 2), (false, 1), (z2, 1)] (Y))
variable (e8 : g8 = F [(g20, 8), (g5, 8), (true, 4), (y2, 4)] (!Y))
variable (e9 : g9 = F [(g3, 512), (g10, 512)] ((if Y = Yp then false else g1)))
variable (e10 : g10 = F [(g9, 512), (g0, 512)] ((if Y = Yp then true else !g1)))
variable (e11 : g11 = F [(g0, 512), (g12, 512)] ((if Y = Yp then false else true)))
variable (e12 : g12 = F [(g11, 512), (g6, 512)] ((if Y = Yp then true else false)))
variable (e13 : g13 = F [(g4, 2), (g14, 2)] ((if Y = Yp then false else g2)))
variable (e14 : g14 = F [(g13, 2), (g0, 2)] ((if Y = Yp then true else !g2)))
variable (e15 : g15 = F [(g0, 2), (g16, 2)] ((if Y = Yp then false else true)))
variable (e16 : g16 = F [(g15, 2), (g7, 2)] ((if Y = Yp then true else false)))
variable (e17 : g17 = F [(g5, 8), (g18, 8)] ((if Y = Yp then true else (g1 && g2))))
variable (e18 : g18 = F [(g17, 8), (g0, 8)] ((if Y = Yp then false else !(g1 && g2))))
variable (e19 : g19 = F [(g0, 8), (g20, 8)] ((if Y = Yp then true else false)))
variable (e20 : g20 = F [(g19, 8), (g8, 8)] ((if Y = Yp then false else true)))
variable (e21 : g21 = F [(I1, 512), (false, 256), (g23, 256)] (!Y))
variable (e22 : g22 = F [(I2, 128), (false, 64), (g24, 64)] (!Y))
variable (e23 : g23 = F [(g21, 256), (true, 128), (g25, 128)] (Y))
variable (e24 : g24 = F [(g22, 64), (true, 32), (g28, 32)] (Y))
variable (e25 : g25 = F [(g23, 128), (false, 64), (g26, 64)] (!Y))
variable (e26 : g26 = F [(g25, 64), (true, 32), (g27, 32)] (Y))
variable (e27 : g27 = F [(g26, 32), (false, 32), (g28, 16), (g5, 16)] (!Y))
variable (e28 : g28 = F [(g27, 16), (g5, 16), (g24, 32), (false, 32)] (!Y))
variable (ez1 : z1 = F [(g6, q * 256), (Y, p * 16), (false, q * 256 + p * 8), (y2, p * 8)] U)
variable (ey2 : y2 = F [(g8, q * 4), (z1, p * 8), (true, q * 4 + p * 4), (z2, p * 4)] (!U))
variable (ez2 : z2 = F [(g7, q), (y2, p * 4), (false, q + p * 2), (Yp, p * 2)] U)
variable (ey1 : Yp = F [(true, p), (zm, p), (z2, p * 2)] (!U))
variable (hp : 0 < p) (hq : 32 * p ≤ q)
include e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq

theorem T1a (hz : z2 = false) : Yp = true := by
  rcases Bool.eq_false_or_eq_true Yp with h | h
  · exact h
  · exfalso
    have k1 := ey1
    have k2 := ez2
    rw [hz, h] at k1 k2
    cases zm <;> cases U <;> cases g7 <;> cases y2 <;> simp [F, S0, S1] at k1 k2 <;> omega

theorem T1b (h : I1 = false) : g27 = true := by
  have s21 : g21 = true := by rw [e21, h]; cases g23 <;> cases Y <;> (first | decide | simp [F, S0, S1])
  have s23 : g23 = false := by rw [e23, s21]; cases g25 <;> cases Y <;> (first | decide | simp [F, S0, S1])
  have s25 : g25 = true := by rw [e25, s23]; cases g26 <;> cases Y <;> (first | decide | simp [F, S0, S1])
  have s26 : g26 = false := by rw [e26, s25]; cases g27 <;> cases Y <;> (first | decide | simp [F, S0, S1])
  rw [e27, s26]; cases g28 <;> cases g5 <;> cases Y <;> (first | decide | simp [F, S0, S1])

theorem T1c (h : I2 = false) : g28 = true := by
  have s22 : g22 = true := by rw [e22, h]; cases g24 <;> cases Y <;> (first | decide | simp [F, S0, S1])
  have s24 : g24 = false := by rw [e24, s22]; cases g28 <;> cases Y <;> (first | decide | simp [F, S0, S1])
  rw [e28, s24]; cases g27 <;> cases g5 <;> cases Y <;> (first | decide | simp [F, S0, S1])

theorem T1d (h8a : z1 = true → y2 = false) (h8b : y2 = false → z2 = true)
    (h8c : Y = false → z1 = true ∧ z2 = true ∧ y2 = false ∧ Yp = false)
    (hbad : g0 = (I1 || I2)) (hz : z2 = false) : False := by
  have hYp := T1a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hz
  have hY : Y = true := by
    rcases Bool.eq_false_or_eq_true Y with h | h
    · exact h
    · have := (h8c h).2.1; rw [hz] at this; exact absurd this (by decide)
  rcases Bool.eq_false_or_eq_true I1 with hI1 | hI1
  · have hg0 : g0 = true := by rw [hbad, hI1]; rfl
    have s11 : g11 = false := by rw [e11, hg0, hY, hYp]; cases g12 <;> (first | decide | simp [F, S0, S1])
    have s12 : g12 = true := by rw [e12, s11, hY, hYp]; cases g6 <;> (first | decide | simp [F, S0, S1])
    have s1 : g1 = false := by rw [e1, hI1, hY]; cases g3 <;> (first | decide | simp [F, S0, S1])
    have s3 : g3 = true := by rw [e3, s1, hY]; cases g9 <;> cases g6 <;> (first | decide | simp [F, S0, S1])
    have s6 : g6 = false := by rw [e6, s12, s3, hY]; cases z1 <;> (first | decide | simp [F, S0, S1])
    have sz1 : z1 = true := by
      rw [ez1, s6, hY]; cases y2 <;> cases U <;> simp [F, S0, S1] <;> omega
    have := h8b (h8a sz1); rw [hz] at this; exact absurd this (by decide)
  · rcases Bool.eq_false_or_eq_true I2 with hI2 | hI2
    · have hg0 : g0 = true := by rw [hbad, hI2]; cases I1 <;> rfl
      have s2 : g2 = false := by rw [e2, hI2, hY]; cases g4 <;> (first | decide | simp [F, S0, S1])
      have s4 : g4 = true := by rw [e4, s2, hY]; cases g13 <;> cases g7 <;> (first | decide | simp [F, S0, S1])
      have s15 : g15 = false := by rw [e15, hg0, hY, hYp]; cases g16 <;> (first | decide | simp [F, S0, S1])
      have s16 : g16 = true := by rw [e16, s15, hY, hYp]; cases g7 <;> (first | decide | simp [F, S0, S1])
      have s7 : g7 = false := by rw [e7, s16, s4, hY]; cases z2 <;> (first | decide | simp [F, S0, S1])
      have sz2 : z2 = true := by
        rw [ez2, s7, hYp]; cases y2 <;> cases U <;> simp [F, S0, S1] <;> omega
      rw [hz] at sz2; exact absurd sz2 (by decide)
    · have hg0 : g0 = false := by rw [hbad, hI1, hI2]; rfl
      have t27 := T1b e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hI1
      have t28 := T1c e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hI2
      have s19 : g19 = true := by rw [e19, hg0, hY, hYp]; cases g20 <;> (first | decide | simp [F, S0, S1])
      have s20 : g20 = false := by rw [e20, s19, hY, hYp]; cases g8 <;> (first | decide | simp [F, S0, S1])
      have s5 : g5 = false := by rw [e5, t27, t28, hY]; cases g17 <;> cases g8 <;> (first | decide | simp [F, S0, S1])
      have s8 : g8 = true := by rw [e8, s20, s5, hY]; cases y2 <;> (first | decide | simp [F, S0, S1])
      have sy2 : y2 = false := by
        rw [ey2, s8]; cases z1 <;> cases z2 <;> cases U <;> simp [F, S0, S1] <;> omega
      have := h8b sy2; rw [hz] at this; exact absurd this (by decide)

theorem T1e (h8c : Y = false → z1 = true ∧ z2 = true ∧ y2 = false ∧ Yp = false) (hY : Y = false) :
    g1 = false ∧ g2 = false ∧ g21 = true ∧ g22 = true := by
  obtain ⟨hz1, hz2, hy2, hYp⟩ := h8c hY
  have s3 : g3 = true := by
    rcases Bool.eq_false_or_eq_true g0 with hg0 | hg0
    · have s11 : g11 = false := by rw [e11, hg0, hY, hYp]; cases g12 <;> (first | decide | simp [F, S0, S1])
      have s12 : g12 = true := by rw [e12, s11, hY, hYp]; cases g6 <;> (first | decide | simp [F, S0, S1])
      have s6 : g6 = false := by rw [e6, s12, hz1, hY]; cases g3 <;> (first | decide | simp [F, S0, S1])
      rw [e3, s6, hY]; cases g1 <;> cases g9 <;> (first | decide | simp [F, S0, S1])
    · have s10 : g10 = true := by rw [e10, hg0, hY, hYp]; cases g9 <;> (first | decide | simp [F, S0, S1])
      have s9 : g9 = false := by rw [e9, s10, hY, hYp]; cases g3 <;> (first | decide | simp [F, S0, S1])
      rw [e3, s9, hY]; cases g1 <;> cases g6 <;> (first | decide | simp [F, S0, S1])
  have s4 : g4 = true := by
    rcases Bool.eq_false_or_eq_true g0 with hg0 | hg0
    · have s15 : g15 = false := by rw [e15, hg0, hY, hYp]; cases g16 <;> (first | decide | simp [F, S0, S1])
      have s16 : g16 = true := by rw [e16, s15, hY, hYp]; cases g7 <;> (first | decide | simp [F, S0, S1])
      have s7 : g7 = false := by rw [e7, s16, hz2, hY]; cases g4 <;> (first | decide | simp [F, S0, S1])
      rw [e4, s7, hY]; cases g2 <;> cases g13 <;> (first | decide | simp [F, S0, S1])
    · have s14 : g14 = true := by rw [e14, hg0, hY, hYp]; cases g13 <;> (first | decide | simp [F, S0, S1])
      have s13 : g13 = false := by rw [e13, s14, hY, hYp]; cases g4 <;> (first | decide | simp [F, S0, S1])
      rw [e4, s13, hY]; cases g2 <;> cases g7 <;> (first | decide | simp [F, S0, S1])
  have s1 : g1 = false := by rw [e1, s3, hY]; cases I1 <;> (first | decide | simp [F, S0, S1])
  have s2 : g2 = false := by rw [e2, s4, hY]; cases I2 <;> (first | decide | simp [F, S0, S1])
  have hd : ¬ (g27 = false ∧ g28 = false) := by
    rintro ⟨a, b⟩
    have k := e27; rw [a, b, hY] at k; revert k; cases g26 <;> cases g5 <;> (first | decide | simp [F, S0, S1])
  have s5 : g5 = false := by
    rcases Bool.eq_false_or_eq_true g5 with h5 | h5
    · exfalso
      rcases Bool.eq_false_or_eq_true g8 with hg8 | hg8
      · have k := e5; rw [h5, hg8, hY] at k
        revert hd k; cases g27 <;> cases g28 <;> cases g17 <;> (first | decide | simp [F, S0, S1])
      · rcases Bool.eq_false_or_eq_true g0 with hg0 | hg0
        · have s18 : g18 = false := by rw [e18, hg0, hY, hYp]; cases g17 <;> (first | decide | simp [F, S0, S1])
          have s17 : g17 = true := by rw [e17, h5, s18, hY, hYp]; (first | decide | simp [F, S0, S1])
          have k := e5; rw [h5, s17, hg8, hY] at k
          revert hd k; cases g27 <;> cases g28 <;> (first | decide | simp [F, S0, S1])
        · have s19 : g19 = true := by rw [e19, hg0, hY, hYp]; cases g20 <;> (first | decide | simp [F, S0, S1])
          have s20 : g20 = false := by rw [e20, s19, hg8, hY, hYp]; (first | decide | simp [F, S0, S1])
          have k := e8; rw [s20, h5, hy2, hY, hg8] at k; revert k; (first | decide | simp [F, S0, S1])
    · exact h5
  have s8 : g8 = true := by rw [e8, s5, hy2, hY]; cases g20 <;> (first | decide | simp [F, S0, S1])
  have s27 : g27 = true := by rw [e27, s5, hY]; cases g26 <;> cases g28 <;> (first | decide | simp [F, S0, S1])
  have s28 : g28 = true := by rw [e28, s27, s5, hY]; cases g24 <;> (first | decide | simp [F, S0, S1])
  have s26 : g26 = false := by rw [e26, s27, hY]; cases g25 <;> (first | decide | simp [F, S0, S1])
  have s24 : g24 = false := by rw [e24, s28, hY]; cases g22 <;> (first | decide | simp [F, S0, S1])
  have s25 : g25 = true := by rw [e25, s26, hY]; cases g23 <;> (first | decide | simp [F, S0, S1])
  have s22 : g22 = true := by rw [e22, s24, hY]; cases I2 <;> (first | decide | simp [F, S0, S1])
  have s23 : g23 = false := by rw [e23, s25, hY]; cases g21 <;> (first | decide | simp [F, S0, S1])
  have s21 : g21 = true := by rw [e21, s23, hY]; cases I1 <;> (first | decide | simp [F, S0, S1])
  exact ⟨s1, s2, s21, s22⟩

theorem T2a (hY : Y = true) : g1 = !I1 ∧ g2 = !I2 := by
  constructor
  · rw [e1, hY]; cases I1 <;> cases g3 <;> (first | decide | simp [F, S0, S1])
  · rw [e2, hY]; cases I2 <;> cases g4 <;> (first | decide | simp [F, S0, S1])

theorem T2g5 (hY : Y = true) (hYp : Yp = false) : g5 = (I1 || I2) := by
  have hA := T2a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY
  rcases Bool.eq_false_or_eq_true I1 with hI1 | hI1
  · rw [hI1, Bool.true_or]
    rcases Bool.eq_false_or_eq_true g5 with h5 | h5
    · exact h5
    · exfalso
      have s21 : g21 = false := by rw [e21, hI1, hY]; cases g23 <;> (first | decide | simp [F, S0, S1])
      have s23 : g23 = true := by rw [e23, s21, hY]; cases g25 <;> (first | decide | simp [F, S0, S1])
      have s25 : g25 = false := by rw [e25, s23, hY]; cases g26 <;> (first | decide | simp [F, S0, S1])
      have s26 : g26 = true := by rw [e26, s25, hY]; cases g27 <;> (first | decide | simp [F, S0, S1])
      have hd : ¬ (g27 = true ∧ g28 = true) := by
        rintro ⟨a, b⟩
        have k := e27; rw [a, s26, b, h5, hY] at k; revert k; (first | decide | simp [F, S0, S1])
      have k5 := e5; rw [h5, hY] at k5
      have h17 : g17 = true := by
        revert hd k5; cases g27 <;> cases g28 <;> cases g17 <;> cases g8 <;> (first | decide | simp [F, S0, S1])
      have h8 : g8 = true := by
        revert hd k5; cases g27 <;> cases g28 <;> cases g17 <;> cases g8 <;> (first | decide | simp [F, S0, S1])
      have h20 : g20 = false := by
        have k := e8; rw [h8, h5, hY] at k; revert k; cases g20 <;> cases y2 <;> (first | decide | simp [F, S0, S1])
      have h19 : g19 = true := by
        have k := e20; rw [h20, h8, hY, hYp] at k; revert k; cases g19 <;> (first | decide | simp [F, S0, S1])
      have hg0 : g0 = false := by
        have k := e19; rw [h19, h20, hY, hYp] at k; revert k; cases g0 <;> (first | decide | simp [F, S0, S1])
      have h18 : g18 = true := by
        rw [e18, h17, hg0, hY, hYp, hA.1, hI1]; cases g2 <;> (first | decide | simp [F, S0, S1])
      have k := e17; rw [h17, h5, h18, hY, hYp, hA.1, hI1] at k; revert k; cases g2 <;> (first | decide | simp [F, S0, S1])
  · rcases Bool.eq_false_or_eq_true I2 with hI2 | hI2
    · rw [hI2, Bool.or_true]
      rcases Bool.eq_false_or_eq_true g5 with h5 | h5
      · exact h5
      · exfalso
        have s22 : g22 = false := by rw [e22, hI2, hY]; cases g24 <;> (first | decide | simp [F, S0, S1])
        have s24 : g24 = true := by rw [e24, s22, hY]; cases g28 <;> (first | decide | simp [F, S0, S1])
        have hd : ¬ (g27 = true ∧ g28 = true) := by
          rintro ⟨a, b⟩
          have k := e28; rw [a, b, h5, s24, hY] at k; revert k; (first | decide | simp [F, S0, S1])
        have k5 := e5; rw [h5, hY] at k5
        have h17 : g17 = true := by
          revert hd k5; cases g27 <;> cases g28 <;> cases g17 <;> cases g8 <;> (first | decide | simp [F, S0, S1])
        have h8 : g8 = true := by
          revert hd k5; cases g27 <;> cases g28 <;> cases g17 <;> cases g8 <;> (first | decide | simp [F, S0, S1])
        have h20 : g20 = false := by
          have k := e8; rw [h8, h5, hY] at k; revert k; cases g20 <;> cases y2 <;> (first | decide | simp [F, S0, S1])
        have h19 : g19 = true := by
          have k := e20; rw [h20, h8, hY, hYp] at k; revert k; cases g19 <;> (first | decide | simp [F, S0, S1])
        have hg0 : g0 = false := by
          have k := e19; rw [h19, h20, hY, hYp] at k; revert k; cases g0 <;> (first | decide | simp [F, S0, S1])
        have h18 : g18 = true := by
          rw [e18, h17, hg0, hY, hYp, hA.2, hI2]; cases g1 <;> (first | decide | simp [F, S0, S1])
        have k := e17; rw [h17, h5, h18, hY, hYp, hA.2, hI2] at k; revert k; cases g1 <;> (first | decide | simp [F, S0, S1])
    · rw [hI1, hI2]
      have t27 := T1b e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hI1
      have t28 := T1c e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hI2
      rw [e5, t27, t28, hY]; cases g17 <;> cases g8 <;> (first | decide | simp [F, S0, S1])

theorem T2g3 (hY : Y = true) (hYp : Yp = false) : g3 = I1 := by
  have hA := T2a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY
  rcases Bool.eq_false_or_eq_true I1 with hI1 | hI1
  · rw [hI1]; rw [e3, hA.1, hI1, hY]; cases g9 <;> cases g6 <;> (first | decide | simp [F, S0, S1])
  · rw [hI1]
    have s1 : g1 = true := by rw [hA.1, hI1]; rfl
    rcases Bool.eq_false_or_eq_true g3 with h3 | h3
    · exfalso
      have k3 := e3; rw [h3, s1, hY] at k3
      have h9 : g9 = false := by revert k3; cases g9 <;> cases g6 <;> (first | decide | simp [F, S0, S1])
      have h6 : g6 = false := by revert k3; cases g9 <;> cases g6 <;> (first | decide | simp [F, S0, S1])
      have h12 : g12 = true := by
        have k := e6; rw [h6, h3, hY] at k; revert k; cases g12 <;> cases z1 <;> (first | decide | simp [F, S0, S1])
      have h10 : g10 = true := by
        have k := e9; rw [h9, h3, hY, hYp, s1] at k; revert k; cases g10 <;> (first | decide | simp [F, S0, S1])
      have hg0 : g0 = false := by
        have k := e10; rw [h10, h9, hY, hYp, s1] at k; revert k; cases g0 <;> (first | decide | simp [F, S0, S1])
      have h11 : g11 = true := by rw [e11, hg0, h12, hY, hYp]; (first | decide | simp [F, S0, S1])
      have k := e12; rw [h12, h11, h6, hY, hYp] at k; revert k; (first | decide | simp [F, S0, S1])
    · exact h3

theorem T2g4 (hY : Y = true) (hYp : Yp = false) : g4 = I2 := by
  have hA := T2a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY
  rcases Bool.eq_false_or_eq_true I2 with hI2 | hI2
  · rw [hI2]; rw [e4, hA.2, hI2, hY]; cases g13 <;> cases g7 <;> (first | decide | simp [F, S0, S1])
  · rw [hI2]
    have s2 : g2 = true := by rw [hA.2, hI2]; rfl
    rcases Bool.eq_false_or_eq_true g4 with h4 | h4
    · exfalso
      have k4 := e4; rw [h4, s2, hY] at k4
      have h13 : g13 = false := by revert k4; cases g13 <;> cases g7 <;> (first | decide | simp [F, S0, S1])
      have h7 : g7 = false := by revert k4; cases g13 <;> cases g7 <;> (first | decide | simp [F, S0, S1])
      have h16 : g16 = true := by
        have k := e7; rw [h7, h4, hY] at k; revert k; cases g16 <;> cases z2 <;> (first | decide | simp [F, S0, S1])
      have h14 : g14 = true := by
        have k := e13; rw [h13, h4, hY, hYp, s2] at k; revert k; cases g14 <;> (first | decide | simp [F, S0, S1])
      have hg0 : g0 = false := by
        have k := e14; rw [h14, h13, hY, hYp, s2] at k; revert k; cases g0 <;> (first | decide | simp [F, S0, S1])
      have h15 : g15 = true := by rw [e15, hg0, h16, hY, hYp]; (first | decide | simp [F, S0, S1])
      have k := e16; rw [h16, h15, h7, hY, hYp] at k; revert k; (first | decide | simp [F, S0, S1])
    · exact h4

theorem T2c (hY : Y = true) (hYp : Yp = false) (hok : g0 = !(I1 || I2)) :
    g6 = true ∧ g7 = true ∧ g8 = false ∧ z2 = U ∧ y2 = !U ∧ z1 = U := by
  have h3 := T2g3 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY hYp
  have h4 := T2g4 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY hYp
  have h5 := T2g5 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY hYp
  have s6 : g6 = true := by
    rcases Bool.eq_false_or_eq_true I1 with hI1 | hI1
    · have hg0 : g0 = false := by rw [hok, hI1]; rfl
      have s11 : g11 = true := by rw [e11, hg0, hY, hYp]; cases g12 <;> (first | decide | simp [F, S0, S1])
      have s12 : g12 = false := by rw [e12, s11, hY, hYp]; cases g6 <;> (first | decide | simp [F, S0, S1])
      rw [e6, s12, hY]; cases g3 <;> cases z1 <;> (first | decide | simp [F, S0, S1])
    · rw [e6, h3, hI1, hY]; cases g12 <;> cases z1 <;> (first | decide | simp [F, S0, S1])
  have s7 : g7 = true := by
    rcases Bool.eq_false_or_eq_true I2 with hI2 | hI2
    · have hg0 : g0 = false := by rw [hok, hI2]; cases I1 <;> rfl
      have s15 : g15 = true := by rw [e15, hg0, hY, hYp]; cases g16 <;> (first | decide | simp [F, S0, S1])
      have s16 : g16 = false := by rw [e16, s15, hY, hYp]; cases g7 <;> (first | decide | simp [F, S0, S1])
      rw [e7, s16, hY]; cases g4 <;> cases z2 <;> (first | decide | simp [F, S0, S1])
    · rw [e7, h4, hI2, hY]; cases g16 <;> cases z2 <;> (first | decide | simp [F, S0, S1])
  have s8 : g8 = false := by
    rcases Bool.eq_false_or_eq_true g5 with hg5 | hg5
    · rw [e8, hg5, hY]; cases g20 <;> cases y2 <;> (first | decide | simp [F, S0, S1])
    · have hI : (I1 || I2) = false := by rw [← h5, hg5]
      have hg0 : g0 = true := by rw [hok, hI]; rfl
      have s19 : g19 = false := by rw [e19, hg0, hY, hYp]; cases g20 <;> (first | decide | simp [F, S0, S1])
      have s20 : g20 = true := by rw [e20, s19, hY, hYp]; cases g8 <;> (first | decide | simp [F, S0, S1])
      rw [e8, s20, hg5, hY]; cases y2 <;> (first | decide | simp [F, S0, S1])
  refine ⟨s6, s7, s8, ?_⟩
  rcases Bool.eq_false_or_eq_true U with hU | hU
  · have sz2 : z2 = true := by
      rw [ez2, s7, hYp, hU]; cases y2 <;> simp [F, S0, S1] <;> omega
    have sy2 : y2 = false := by
      rw [ey2, s8, sz2, hU]; cases z1 <;> simp [F, S0, S1] <;> omega
    have sz1 : z1 = true := by
      rw [ez1, s6, hY, sy2, hU]; simp [F, S0, S1] <;> omega
    rw [hU]; exact ⟨sz2, sy2, sz1⟩
  · have sz1 : z1 = false := by
      rw [ez1, s6, hY, hU]; cases y2 <;> simp [F, S0, S1] <;> omega
    have sy2 : y2 = true := by
      rw [ey2, s8, sz1, hU]; cases z2 <;> simp [F, S0, S1] <;> omega
    have sz2 : z2 = false := by
      rw [ez2, s7, sy2, hYp, hU]; simp [F, S0, S1] <;> omega
    rw [hU]; exact ⟨sz2, sy2, sz1⟩

theorem T2d (hY : Y = true) (hYp : Yp = false) (hbad : g0 = (I1 || I2)) :
    (g10 = g0 ∨ g11 = g0) ∧ (g14 = g0 ∨ g15 = g0) ∧ (g18 = g0 ∨ g19 = g0) := by
  have hA := T2a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY
  have h3 := T2g3 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY hYp
  have h4 := T2g4 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY hYp
  have h5 := T2g5 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 ez1 ey2 ez2 ey1 hp hq hY hYp
  refine ⟨?_, ?_, ?_⟩
  · rcases Bool.eq_false_or_eq_true I1 with hI1 | hI1
    · left
      have hg0 : g0 = true := by rw [hbad, hI1]; rfl
      have s9 : g9 = false := by rw [e9, h3, hI1, hY, hYp, hA.1, hI1]; cases g10 <;> (first | decide | simp [F, S0, S1])
      rw [e10, s9, hg0, hY, hYp, hA.1, hI1]; (first | decide | simp [F, S0, S1])
    ·
      have s9 : g9 = true := by rw [e9, h3, hI1, hY, hYp, hA.1, hI1]; cases g10 <;> (first | decide | simp [F, S0, S1])
      have s10 : g10 = false := by rw [e10, s9, hY, hYp, hA.1, hI1]; cases g0 <;> (first | decide | simp [F, S0, S1])
      have s6 : g6 = true := by rw [e6, h3, hI1, hY]; cases g12 <;> cases z1 <;> (first | decide | simp [F, S0, S1])
      have s12 : g12 = false := by rw [e12, s6, hY, hYp]; cases g11 <;> (first | decide | simp [F, S0, S1])
      have s11 : g11 = true := by rw [e11, s12, hY, hYp]; cases g0 <;> (first | decide | simp [F, S0, S1])
      rcases Bool.eq_false_or_eq_true g0 with hg0 | hg0
      · right; rw [s11, hg0]
      · left; rw [s10, hg0]
  · rcases Bool.eq_false_or_eq_true I2 with hI2 | hI2
    · left
      have hg0 : g0 = true := by rw [hbad, hI2]; cases I1 <;> rfl
      have s13 : g13 = false := by rw [e13, h4, hI2, hY, hYp, hA.2, hI2]; cases g14 <;> (first | decide | simp [F, S0, S1])
      rw [e14, s13, hg0, hY, hYp, hA.2, hI2]; (first | decide | simp [F, S0, S1])
    · have s13 : g13 = true := by rw [e13, h4, hI2, hY, hYp, hA.2, hI2]; cases g14 <;> (first | decide | simp [F, S0, S1])
      have s14 : g14 = false := by rw [e14, s13, hY, hYp, hA.2, hI2]; cases g0 <;> (first | decide | simp [F, S0, S1])
      have s7 : g7 = true := by rw [e7, h4, hI2, hY]; cases g16 <;> cases z2 <;> (first | decide | simp [F, S0, S1])
      have s16 : g16 = false := by rw [e16, s7, hY, hYp]; cases g15 <;> (first | decide | simp [F, S0, S1])
      have s15 : g15 = true := by rw [e15, s16, hY, hYp]; cases g0 <;> (first | decide | simp [F, S0, S1])
      rcases Bool.eq_false_or_eq_true g0 with hg0 | hg0
      · right; rw [s15, hg0]
      · left; rw [s14, hg0]
  · rcases Bool.eq_false_or_eq_true g0 with hg0 | hg0
    · left
      have hA12 : (g1 && g2) = false := by
        rw [hA.1, hA.2]; rw [hbad] at hg0; revert hg0; cases I1 <;> cases I2 <;> decide
      have hg5 : g5 = true := by rw [h5, ← hbad, hg0]
      have s17 : g17 = false := by rw [e17, hg5, hY, hYp, hA12]; cases g18 <;> (first | decide | simp [F, S0, S1])
      rw [e18, s17, hg0, hY, hYp, hA12]; (first | decide | simp [F, S0, S1])
    · left
      have hA12 : (g1 && g2) = true := by
        rw [hA.1, hA.2]; rw [hbad] at hg0; revert hg0; cases I1 <;> cases I2 <;> decide
      have hg5 : g5 = false := by rw [h5, ← hbad, hg0]
      have s17 : g17 = true := by rw [e17, hg5, hY, hYp, hA12]; cases g18 <;> (first | decide | simp [F, S0, S1])
      rw [e18, s17, hg0, hY, hYp, hA12]; (first | decide | simp [F, S0, S1])

end Pure

end KL2

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss KL2

theorem solution (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N →
      (BNet.blk c (vz D κ (2 * i)) = false → BNet.blk c (vy D κ (2 * i - 1)) = true) ∧
      (refBlk D c κ (D.inp i).1 = false → BNet.blk c (vg D κ i 27) = true) ∧
      (refBlk D c κ (D.inp i).2 = false → BNet.blk c (vg D κ i 28) = true) ∧
      (¬ gateOK D c κ i → BNet.blk c (vz D κ (2 * i)) = true) ∧
      (BNet.blk c (vy D κ (2 * i + 1)) = false →
        BNet.blk c (vg D κ i 1) = false ∧ BNet.blk c (vg D κ i 2) = false ∧
        BNet.blk c (vg D κ i 21) = true ∧ BNet.blk c (vg D κ i 22) = true) := by
  intro κ hκ i hi hiN
  have E1 := RG1 D hW c hc κ i hκ hi hiN
  have E2 := RG2 D hW c hc κ i hκ hi hiN
  have E3 := RG3 D hW c hc κ i hκ hi hiN
  have E4 := RG4 D hW c hc κ i hκ hi hiN
  have E5 := RG5 D hW c hc κ i hκ hi hiN
  have E6 := RG6 D hW c hc κ i hκ hi hiN
  have E7 := RG7 D hW c hc κ i hκ hi hiN
  have E8 := RG8 D hW c hc κ i hκ hi hiN
  have E9 := RG9 D hW c hc κ i hκ hi hiN
  have E10 := RG10 D hW c hc κ i hκ hi hiN
  have E11 := RG11 D hW c hc κ i hκ hi hiN
  have E12 := RG12 D hW c hc κ i hκ hi hiN
  have E13 := RG13 D hW c hc κ i hκ hi hiN
  have E14 := RG14 D hW c hc κ i hκ hi hiN
  have E15 := RG15 D hW c hc κ i hκ hi hiN
  have E16 := RG16 D hW c hc κ i hκ hi hiN
  have E17 := RG17 D hW c hc κ i hκ hi hiN
  have E18 := RG18 D hW c hc κ i hκ hi hiN
  have E19 := RG19 D hW c hc κ i hκ hi hiN
  have E20 := RG20 D hW c hc κ i hκ hi hiN
  have E21 := RG21 D hW c hc κ i hκ hi hiN
  have E22 := RG22 D hW c hc κ i hκ hi hiN
  have E23 := RG23 D hW c hc κ i hκ hi hiN
  have E24 := RG24 D hW c hc κ i hκ hi hiN
  have E25 := RG25 D hW c hc κ i hκ hi hiN
  have E26 := RG26 D hW c hc κ i hκ hi hiN
  have E27 := RG27 D hW c hc κ i hκ hi hiN
  have E28 := RG28 D hW c hc κ i hκ hi hiN
  have Z1 := RZ1 D hW c hc κ i hκ hi hiN
  have Y2 := RY2 D hW c hc κ i hκ hi hiN
  have Z2 := RZ2 D hW c hc κ i hκ hi hiN
  have Y1 := RY1 D hW c hc κ i hκ hi hiN
  have hpq := pq i hi
  have L8 := lem_4_4_6_8 D hW hS c hc κ hκ
  have h8a : BNet.blk c (vz D κ (2 * i + 1)) = true → BNet.blk c (vy D κ (2 * i)) = false := by
    intro h
    have := L8.2.2.2.1 (2 * i + 1) (by omega) (by omega) h
    rwa [Nat.add_sub_cancel] at this
  have h8b : BNet.blk c (vy D κ (2 * i)) = false → BNet.blk c (vz D κ (2 * i)) = true :=
    fun h => (L8.2.2.2.2 (2 * i) (by omega) h (2 * i) le_rfl).2
  have h8c : BNet.blk c (vy D κ (2 * i + 1)) = false → BNet.blk c (vz D κ (2 * i + 1)) = true ∧
      BNet.blk c (vz D κ (2 * i)) = true ∧ BNet.blk c (vy D κ (2 * i)) = false ∧
      BNet.blk c (vy D κ (2 * i - 1)) = false := by
    intro h
    have k := L8.2.2.2.2 (2 * i + 1) (by omega) h
    exact ⟨(k (2 * i + 1) le_rfl).2, (k (2 * i) (by omega)).2, (k (2 * i) (by omega)).1, (k (2 * i - 1) (by omega)).1⟩
  simp only [refBlk, gateOK]
  refine ⟨fun hz => KL2.T1a E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27 E28 Z1 Y2 Z2 Y1 hpq.1 hpq.2 hz, fun h => KL2.T1b E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27 E28 Z1 Y2 Z2 Y1 hpq.1 hpq.2 h,
    fun h => KL2.T1c E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27 E28 Z1 Y2 Z2 Y1 hpq.1 hpq.2 h, fun hbad => ?_, fun hY => KL2.T1e E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27 E28 Z1 Y2 Z2 Y1 hpq.1 hpq.2 h8c hY⟩
  have hb : BNet.blk c (vg D κ i 0) = (BNet.blk c (vref D κ (D.inp i).1) || BNet.blk c (vref D κ (D.inp i).2)) := by
    revert hbad
    cases BNet.blk c (vg D κ i 0) <;> cases (BNet.blk c (vref D κ (D.inp i).1) || BNet.blk c (vref D κ (D.inp i).2)) <;> simp
  rcases Bool.eq_false_or_eq_true (BNet.blk c (vz D κ (2 * i))) with hz | hz
  · exact hz
  · exact (KL2.T1d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27 E28 Z1 Y2 Z2 Y1 hpq.1 hpq.2 h8a h8b h8c hb hz).elim
