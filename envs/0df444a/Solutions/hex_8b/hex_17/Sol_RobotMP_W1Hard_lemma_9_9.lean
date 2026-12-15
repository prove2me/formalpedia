-- Prove2me | solution 1 for RobotMP.W1Hard.lemma_9_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:43:26.114658+00:00
-- url     : https://prove2.me/submissions/fa0b2687-eedf-4ba0-98fa-f9459088d797

import Mathlib
import Definitions.hex_07.hex_56.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false
open RobotMP.W1Hard

def oZY (s : GConfig OdoData OdoCtrl) : ℤ :=
  s.1 .z1 + s.1 .z2 + s.1 .z3 - (s.1 .y1 + s.1 .y2 + s.1 .y3)
def oZ (s : GConfig OdoData OdoCtrl) : ℤ := s.1 .z1 + s.1 .z2 + s.1 .z3

def oInv (n : ℕ) (s : GConfig OdoData OdoCtrl) : Prop :=
  (s.2 .q = false → oZY s - 3 * ((n : ℤ) * s.1 .x3) = 0 ∨ oZY s - 3 * ((n : ℤ) * s.1 .x3) = 1) ∧
  (s.2 .q = true → oZ s = 3 * ((n : ℤ) * s.1 .x1))

lemma odo_basic (n : ℕ) (s : GConfig OdoData OdoCtrl) (h : SyncOdoSystem n s) :
    1 ≤ (n : ℤ) ∧
    0 ≤ s.1 .x1 ∧ s.1 .x1 ≤ n - 1 ∧ 0 ≤ s.1 .x2 ∧ s.1 .x2 ≤ n - 1 ∧ 0 ≤ s.1 .x3 ∧ s.1 .x3 ≤ n - 1 ∧
    0 ≤ s.1 .y1 ∧ s.1 .y1 ≤ n ∧ 0 ≤ s.1 .y2 ∧ s.1 .y2 ≤ n ∧ 0 ≤ s.1 .y3 ∧ s.1 .y3 ≤ n ∧
    0 ≤ s.1 .z1 ∧ s.1 .z1 ≤ (n : ℤ) ^ 2 - 1 ∧ 0 ≤ s.1 .z2 ∧ s.1 .z2 ≤ (n : ℤ) ^ 2 - 1 ∧
    0 ≤ s.1 .z3 ∧ s.1 .z3 ≤ (n : ℤ) ^ 2 - 1 ∧
    (s.1 .x1 - s.1 .x2 = 0 ∨ s.1 .x1 - s.1 .x2 = 1) ∧ (s.1 .x2 - s.1 .x3 = 0 ∨ s.1 .x2 - s.1 .x3 = 1) ∧
    (s.1 .x1 - s.1 .x3 = 0 ∨ s.1 .x1 - s.1 .x3 = 1) ∧
    (s.1 .y1 - s.1 .y2 = 0 ∨ s.1 .y1 - s.1 .y2 = 1) ∧ (s.1 .y2 - s.1 .y3 = 0 ∨ s.1 .y2 - s.1 .y3 = 1) ∧
    (s.1 .y1 - s.1 .y3 = 0 ∨ s.1 .y1 - s.1 .y3 = 1) ∧
    (s.1 .z1 - s.1 .z2 = 0 ∨ s.1 .z1 - s.1 .z2 = 1) ∧ (s.1 .z2 - s.1 .z3 = 0 ∨ s.1 .z2 - s.1 .z3 = 1) ∧
    (s.1 .z1 - s.1 .z3 = 0 ∨ s.1 .z1 - s.1 .z3 = 1) ∧
    (s.1 .x1 ≤ s.1 .x2 ∨ (s.1 .y1 = n ∧ s.1 .y2 = n ∧ s.1 .y3 = n)) := by
  simp only [SyncOdoSystem, syncConstraints, odometerConstraints, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  cases hp1 : s.2 .p1 <;> simp only [hp1] at h <;> simp at h <;> casesm* _ ∧ _ <;> and_intros <;> omega

lemma odo_q0 (n : ℕ) (s : GConfig OdoData OdoCtrl) (h : SyncOdoSystem n s) (hq : s.2 .q = false) :
    s.1 .x2 = s.1 .x3 ∧ (oZY s % 3 = 0 ∨ oZY s % 3 = 1) := by
  simp only [SyncOdoSystem, syncConstraints, odometerConstraints, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff, hq] at h
  unfold oZY
  cases h1 : s.2 .r1 <;> cases h2 : s.2 .r2 <;> cases h3 : s.2 .r3 <;> simp [h1, h2, h3] at h <;> casesm* _ ∧ _ <;> omega

lemma odo_q1 (n : ℕ) (s : GConfig OdoData OdoCtrl) (h : SyncOdoSystem n s) (hq : s.2 .q = true) :
    s.1 .z1 = s.1 .z2 ∧ s.1 .z2 = s.1 .z3 ∧
    ((s.2 .p2 = false ∧ s.1 .x1 = s.1 .x3 + 1) ∨
      (s.2 .p2 = true ∧ s.1 .x1 = s.1 .x2 ∧ s.1 .y1 = 0 ∧ s.1 .y2 = 0 ∧ s.1 .y3 = 0)) := by
  simp only [SyncOdoSystem, syncConstraints, odometerConstraints, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff, hq] at h
  cases h1 : s.2 .p1 <;> cases h2 : s.2 .p2 <;> simp [h1, h2] at h ⊢ <;> casesm* _ ∧ _ <;> and_intros <;> omega

lemma nmul (n : ℕ) (x x' : ℤ) (h : x - x' = 0 ∨ x - x' = 1) :
    ((n : ℤ) * x = n * x' ∧ x = x') ∨ ((n : ℤ) * x = n * x' + n ∧ x = x' + 1) := by
  rcases h with h | h
  · left; have : x = x' := by omega
    subst this; simp
  · right; have : x = x' + 1 := by omega
    subst this; constructor <;> ring

lemma odo_switch (n : ℕ) (f : OdoData → ℤ) (g0 g1 : OdoCtrl → Bool)
    (h0 : SyncOdoSystem n (f, g0)) (h1 : SyncOdoSystem n (f, g1)) (hq0 : g0 .q = false)
    (hq1 : g1 .q = true) :
    (oZY (f, g0) - 3 * ((n : ℤ) * f .x3) = 0 ∨ oZY (f, g0) - 3 * ((n : ℤ) * f .x3) = 1) ↔
      oZ (f, g1) = 3 * ((n : ℤ) * f .x1) := by
  have b := odo_basic n _ h0
  have c0 := odo_q0 n _ h0 hq0
  have c1 := odo_q1 n _ h1 hq1
  have k := nmul n (f .x1) (f .x3) b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [oZY, oZ] at *
  rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rw [k1] <;> constructor <;> intro hh <;> omega

set_option maxHeartbeats 1000000 in
lemma odo_step (n : ℕ) (a b : GConfig OdoData OdoCtrl) (h : GStep (SyncOdoSystem n) a b)
    (hi : oInv n a) : oInv n b := by
  obtain ⟨ha, hb, hs⟩ := h
  have ba := odo_basic n _ ha
  have bb := odo_basic n _ hb
  rcases hs with ⟨⟨d, hd⟩, hc⟩ | ⟨hd, -⟩
  · have e1 := hd .x1
    have e2 := hd .x2
    have e3 := hd .x3
    have e4 := hd .y1
    have e5 := hd .y2
    have e6 := hd .y3
    have e7 := hd .z1
    have e8 := hd .z2
    have e9 := hd .z3
    unfold oInv at *
    rw [← hc]
    cases hq : a.2 .q
    · have qa := odo_q0 n _ ha hq
      have qb := odo_q0 n _ hb (by rw [← hc]; exact hq)
      have hx3 : b.1 .x3 = a.1 .x3 := by
        cases d <;> simp at e1 e2 e3 e4 e5 e6 e7 e8 e9 <;> omega
      have hzy : oZY b - oZY a ≤ 1 ∧ oZY a - oZY b ≤ 1 := by
        unfold oZY
        cases d <;> simp at e1 e2 e3 e4 e5 e6 e7 e8 e9 <;> omega
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      have := hi.1 hq
      rw [hx3]
      omega
    · have qa := odo_q1 n _ ha hq
      have qb := odo_q1 n _ hb (by rw [← hc]; exact hq)
      rw [← hc] at qb
      have hx1 : b.1 .x1 = a.1 .x1 := by
        cases d <;> simp at e1 e2 e3 e4 e5 e6 e7 e8 e9 <;> omega
      have hz : oZ b = oZ a := by
        unfold oZ
        cases d <;> simp at e1 e2 e3 e4 e5 e6 e7 e8 e9 <;> omega
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      rw [hx1, hz]
      exact hi.2 hq
  · obtain ⟨fa, ga⟩ := a
    obtain ⟨fb, gb⟩ := b
    simp only at hd
    subst hd
    unfold oInv at *
    simp only at *
    cases hqa : ga .q <;> cases hqb : gb .q
    · refine ⟨fun _ => ?_, fun h => by simp at h⟩
      have : oZY (fa, gb) = oZY (fa, ga) := rfl
      rw [this]; exact hi.1 hqa
    · refine ⟨fun h => by simp at h, fun _ => ?_⟩
      exact (odo_switch n fa ga gb ha hb hqa hqb).1 (hi.1 hqa)
    · refine ⟨fun _ => ?_, fun h => by simp at h⟩
      exact (odo_switch n fa gb ga hb ha hqb hqa).2 (hi.2 hqa)
    · refine ⟨fun h => by simp at h, fun _ => ?_⟩
      exact hi.2 hqa

theorem solution (n : ℕ) (a b : GConfig OdoData OdoCtrl) (i j i' j' : ℤ)
    (hreach : GReach (SyncOdoSystem n) a b)
    (ha : a.1 .x1 = i ∧ a.1 .x2 = i ∧ a.1 .x3 = i ∧ a.1 .y1 = j ∧ a.1 .y2 = j ∧ a.1 .y3 = j ∧
      a.1 .z1 = n * i + j ∧ a.1 .z2 = n * i + j ∧ a.1 .z3 = n * i + j)
    (hb : b.1 .x1 = i' ∧ b.1 .x2 = i' ∧ b.1 .x3 = i' ∧ b.1 .y1 = j' ∧ b.1 .y2 = j' ∧
      b.1 .y3 = j' ∧ b.1 .z1 = b.1 .z2 ∧ b.1 .z2 = b.1 .z3) :
    b.1 .z1 = n * i' + j' ∧ b.1 .z2 = n * i' + j' ∧ b.1 .z3 = n * i' + j' := by
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c, hac, -⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hb
    rw [show i' = i by rw [← g1, h1], show j' = j by rw [← g4, h4]]
    exact ⟨h7, h8, h9⟩
  have hva := hac.1
  have h0 : oInv n a := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha
    have bs := odo_basic n _ hva
    refine ⟨fun _ => ?_, fun hq => ?_⟩
    · left; unfold oZY; rw [h3]; omega
    · have q1 := odo_q1 n _ hva hq
      unfold oZ; rw [h1]; omega
  have key : ∀ c, GReach (SyncOdoSystem n) a c → oInv n c := by
    intro c hc
    induction hc with
    | refl => exact h0
    | tail _ hst ih => exact odo_step n _ _ hst ih
  have hI := key b hreach
  have hvb : SyncOdoSystem n b := by
    rcases Relation.ReflTransGen.cases_tail hreach with rfl | ⟨c, -, hcb⟩
    · exact hva
    · exact hcb.2.1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hb
  cases hq : b.2 .q
  · have := hI.1 hq
    unfold oZY at this
    rw [g3] at this
    omega
  · have := hI.2 hq
    have q1 := odo_q1 n _ hvb hq
    unfold oZ at this
    rw [g1] at this
    omega
