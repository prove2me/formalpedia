-- Prove2me | solution 1 for LefebvreVariations.perfect_cuboid_of_le_200
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:06:35.813194+00:00
-- url     : https://prove2.me/submissions/648e3c5f-2a94-475e-8f8b-989333b8788f

import Mathlib

def isSq (n : ℕ) : Bool := Nat.sqrt n * Nat.sqrt n == n
def pyth (a b : ℕ) : Bool := isSq (a * a + b * b)

def noBrick : Bool :=
  (List.range' 1 200).all fun a => (List.range' a (201 - a)).all fun b =>
    !pyth a b || (List.range' b (201 - b)).all fun c => !(pyth a c && pyth b c)

lemma noBrick_ok : noBrick = true := by decide +kernel

lemma pyth_of {a b d : ℕ} (h : a ^ 2 + b ^ 2 = d ^ 2) : pyth a b = true := by
  simp only [pyth, isSq, beq_iff_eq]
  rw [show a * a + b * b = d * d by nlinarith, Nat.sqrt_eq]

lemma pyth_comm (a b : ℕ) : pyth a b = pyth b a := by simp only [pyth, Nat.add_comm]

lemma sorted (a b c : ℕ) (h1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 200)
    (p1 : pyth a b = true) (p2 : pyth a c = true) (p3 : pyth b c = true) : False := by
  have h := noBrick_ok
  simp only [noBrick, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  rcases h a ⟨h1, by omega⟩ b ⟨hab, by omega⟩ with h | h
  · simp [p1] at h
  · rcases h c ⟨hbc, by omega⟩ with h | h
    · simp [p2] at h
    · simp [p3] at h

theorem solution :
    ¬ ∃ (a b c : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a ≤ 200 ∧ b ≤ 200 ∧ c ≤ 200 ∧
      ∃ (dab dac dbc dabc : ℕ),
        a ^ 2 + b ^ 2 = dab ^ 2 ∧
        a ^ 2 + c ^ 2 = dac ^ 2 ∧
        b ^ 2 + c ^ 2 = dbc ^ 2 ∧
        a ^ 2 + b ^ 2 + c ^ 2 = dabc ^ 2 := by
  rintro ⟨a, b, c, ha, hb, hc, ha2, hb2, hc2, dab, dac, dbc, dabc, e1, e2, e3, -⟩
  have pab := pyth_of e1
  have pac := pyth_of e2
  have pbc := pyth_of e3
  have pba : pyth b a = true := by rw [pyth_comm]; exact pab
  have pca : pyth c a = true := by rw [pyth_comm]; exact pac
  have pcb : pyth c b = true := by rw [pyth_comm]; exact pbc
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | exact sorted a b c ha h1 h2 hc2 pab pac pbc
    | exact sorted a c b ha h3 h2 hb2 pac pab pcb
    | exact sorted b a c hb h1 h3 hc2 pba pbc pac
    | exact sorted b c a hb h2 h3 ha2 pbc pba pca
    | exact sorted c a b hc h3 h1 hb2 pca pcb pab
    | exact sorted c b a hc h2 h1 ha2 pcb pca pba
