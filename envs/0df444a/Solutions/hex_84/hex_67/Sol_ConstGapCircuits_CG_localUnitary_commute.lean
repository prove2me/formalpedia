-- Prove2me | solution 1 for ConstGapCircuits.CG.localUnitary_commute
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:42:58.611553+00:00
-- url     : https://prove2.me/submissions/e0fad93b-cae7-45b8-93ed-d7ee5bb9f36f

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder
open ConstGapCircuits

namespace LOCAux

def glue {n : ℕ} (S : Finset (Fin n)) (x y : Qubits n) : Qubits n := fun i => if i ∈ S then x i else y i

theorem commute_of_supported {n : ℕ} (S : Finset (Fin n)) (X A : Mat n)
    (hX : supportedMatrix S X) (hA : supportedMatrix Sᶜ A) : X * A = A * X := by
  obtain ⟨BX, hBX⟩ := hX
  obtain ⟨BA, hBA⟩ := hA
  ext x y
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single (glue S y x), Finset.sum_eq_single (glue S x y)]
  · rw [hBX, hBA, hBA, hBX]
    have e1 : (∀ i, i ∉ S → x i = glue S y x i) := by intro i hi; simp [glue, hi]
    have e2 : (∀ i, i ∉ Sᶜ → glue S y x i = y i) := by
      intro i hi; rw [Finset.mem_compl, not_not] at hi; simp [glue, hi]
    have e3 : (∀ i, i ∉ Sᶜ → x i = glue S x y i) := by
      intro i hi; rw [Finset.mem_compl, not_not] at hi; simp [glue, hi]
    have e4 : (∀ i, i ∉ S → glue S x y i = y i) := by intro i hi; simp [glue, hi]
    rw [if_pos e1, if_pos e2, if_pos e3, if_pos e4]
    have f1 : (fun i : S => glue S y x i) = (fun i : S => y i) := by
      funext i; simp [glue, i.2]
    have f2 : (fun i : (Sᶜ : Finset (Fin n)) => glue S y x i) = (fun i : (Sᶜ : Finset (Fin n)) => x i) := by
      funext i; have := Finset.mem_compl.mp i.2; simp [glue, this]
    have f3 : (fun i : (Sᶜ : Finset (Fin n)) => glue S x y i) = (fun i : (Sᶜ : Finset (Fin n)) => y i) := by
      funext i; have := Finset.mem_compl.mp i.2; simp [glue, this]
    have f4 : (fun i : S => glue S x y i) = (fun i : S => x i) := by
      funext i; simp [glue, i.2]
    rw [f1, f2, f3, f4, mul_comm]
  · intro z _ hz
    rw [hBA, hBX]
    split_ifs with h1 h2
    · exfalso; apply hz; funext i
      by_cases hi : i ∈ S
      · simp [glue, hi]; first | exact h1 i (by simpa using hi) | exact (h1 i (by simpa using hi)).symm | exact h2 i (by simpa using hi) | exact (h2 i (by simpa using hi)).symm
      · simp [glue, hi]; first | exact h1 i (by simpa using hi) | exact (h1 i (by simpa using hi)).symm | exact h2 i (by simpa using hi) | exact (h2 i (by simpa using hi)).symm
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [hBX, hBA]
    split_ifs with h1 h2
    · exfalso; apply hz; funext i
      by_cases hi : i ∈ S
      · simp [glue, hi]; first | exact h1 i (by simpa using hi) | exact (h1 i (by simpa using hi)).symm | exact h2 i (by simpa using hi) | exact (h2 i (by simpa using hi)).symm
      · simp [glue, hi]; first | exact h1 i (by simpa using hi) | exact (h1 i (by simpa using hi)).symm | exact h2 i (by simpa using hi) | exact (h2 i (by simpa using hi)).symm
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h


def testA {n : ℕ} (S : Finset (Fin n)) (u w : Qubits n) : Mat n :=
  fun z y => if z = glue S y u ∧ (∀ i, i ∉ S → y i = w i) then 1 else 0

theorem testA_supported {n : ℕ} (S : Finset (Fin n)) (u w : Qubits n) :
    supportedMatrix Sᶜ (testA S u w) := by
  refine ⟨fun a b => if (∀ i : (Sᶜ : Finset (Fin n)), a i = u i) ∧ (∀ i : (Sᶜ : Finset (Fin n)), b i = w i) then 1 else 0, ?_⟩
  intro x y
  have key : (x = glue S y u ∧ ∀ i, i ∉ S → y i = w i) ↔
      ((∀ i, i ∉ Sᶜ → x i = y i) ∧ ((∀ i : (Sᶜ : Finset (Fin n)), x i = u i) ∧
        (∀ i : (Sᶜ : Finset (Fin n)), y i = w i))) := by
    constructor
    · rintro ⟨rfl, hw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i hi; rw [Finset.mem_compl, not_not] at hi; simp [glue, hi]
      · intro i; have := Finset.mem_compl.mp i.2; simp [glue, this]
      · intro i; exact hw i (Finset.mem_compl.mp i.2)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, fun i hi => h3 ⟨i, Finset.mem_compl.mpr hi⟩⟩
      funext i
      by_cases hi : i ∈ S
      · simp only [glue, hi, if_true]; exact h1 i (by simpa using hi)
      · simp only [glue, hi, if_false]; exact h2 ⟨i, Finset.mem_compl.mpr hi⟩
  simp only [testA]
  rw [if_congr key rfl rfl, ite_and]

theorem mul_testA {n : ℕ} (S : Finset (Fin n)) (u w : Qubits n) (M : Mat n) (x y : Qubits n) :
    (M * testA S u w) x y = if (∀ i, i ∉ S → y i = w i) then M x (glue S y u) else 0 := by
  simp only [Matrix.mul_apply, testA, ite_and]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem testA_mul {n : ℕ} (S : Finset (Fin n)) (u w : Qubits n) (M : Mat n) (x y : Qubits n) :
    (testA S u w * M) x y = if (∀ i, i ∉ S → x i = u i) then M (glue S x w) y else 0 := by
  simp only [Matrix.mul_apply, testA]
  have key : ∀ z, (x = glue S z u ∧ ∀ i, i ∉ S → z i = w i) ↔
      (z = glue S x w ∧ ∀ i, i ∉ S → x i = u i) := by
    intro z
    constructor
    · rintro ⟨rfl, hw⟩
      refine ⟨?_, ?_⟩
      · funext i; by_cases hi : i ∈ S <;> simp [glue, hi, hw]
      · intro i hi; simp [glue, hi]
    · rintro ⟨rfl, hu⟩
      refine ⟨?_, ?_⟩
      · funext i; by_cases hi : i ∈ S <;> simp [glue, hi, hu]
      · intro i hi; simp [glue, hi]
  simp only [fun z => if_congr (key z) (rfl : (1:ℂ) = 1) (rfl : (0:ℂ) = 0), ite_and]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem supported_of_commute {n : ℕ} (S : Finset (Fin n)) (M : Mat n)
    (hM : ∀ A, supportedMatrix Sᶜ A → M * A = A * M) : supportedMatrix S M := by
  have E : ∀ x y u w : Qubits n,
      (if (∀ i, i ∉ S → y i = w i) then M x (glue S y u) else 0) =
      (if (∀ i, i ∉ S → x i = u i) then M (glue S x w) y else 0) := by
    intro x y u w
    rw [← mul_testA, ← testA_mul, hM _ (testA_supported S u w)]
  refine ⟨fun a b => M (fun i => if h : i ∈ S then a ⟨i, h⟩ else 0) (fun i => if h : i ∈ S then b ⟨i, h⟩ else 0), ?_⟩
  intro x y
  have gx : (fun i => if h : i ∈ S then (fun j : S => x j) ⟨i, h⟩ else 0) = glue S x 0 := by
    funext i; by_cases hi : i ∈ S <;> simp [glue, hi]
  have gy : (fun i => if h : i ∈ S then (fun j : S => y j) ⟨i, h⟩ else 0) = glue S y 0 := by
    funext i; by_cases hi : i ∈ S <;> simp [glue, hi]
  simp only [gx, gy]
  split_ifs with hxy
  · have := E (glue S x 0) y 0 y
    rw [if_pos (fun i _ => rfl), if_pos (fun i hi => by simp [glue, hi])] at this
    have g2 : glue S (glue S x 0) y = x := by
      funext i; by_cases hi : i ∈ S <;> simp [glue, hi, hxy i]
    rw [g2] at this
    exact this.symm
  · have := E x y y y
    rw [if_pos (fun i _ => rfl), if_neg hxy] at this
    have g3 : glue S y y = y := by funext i; simp [glue]
    rw [g3] at this
    exact this

theorem supported_mono {n : ℕ} (T T' : Finset (Fin n)) (h : T ⊆ T') (A : Mat n)
    (hA : supportedMatrix T A) : supportedMatrix T' A := by
  obtain ⟨B, hB⟩ := hA
  refine ⟨fun a b => if (∀ i : T', i.1 ∉ T → a i = b i) then
    B (fun i : T => a ⟨i, h i.2⟩) (fun i : T => b ⟨i, h i.2⟩) else 0, ?_⟩
  intro x y
  rw [hB]
  by_cases h1 : ∀ i, i ∉ T' → x i = y i
  · by_cases h2 : ∀ i : T', i.1 ∉ T → x i = y i
    · have h3 : ∀ i, i ∉ T → x i = y i := by
        intro i hi
        by_cases hi' : i ∈ T'
        · exact h2 ⟨i, hi'⟩ hi
        · exact h1 i hi'
      simp only [if_pos h3, if_pos h1, if_pos h2]
    · have h3 : ¬ ∀ i, i ∉ T → x i = y i := fun h3 => h2 (fun i hi => h3 i hi)
      simp only [if_neg h3, if_pos h1, if_neg h2]
  · have h3 : ¬ ∀ i, i ∉ T → x i = y i := fun h3 => h1 (fun i hi => h3 i (fun hiT => hi (h hiT)))
    simp only [if_neg h3, if_neg h1]

theorem pauli_supported {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Fin 4)
    (hp : ∀ i, i ∉ S → p i = 0) : supportedMatrix S (pauli p) := by
  refine ⟨fun a b => ∏ i : S, pauliSingle (p i) (a i) (b i), ?_⟩
  intro x y
  simp only [pauli]
  rw [← Finset.prod_mul_prod_compl S]
  have hc : ∏ i ∈ Sᶜ, pauliSingle (p i) (x i) (y i) = ∏ i ∈ Sᶜ, (if x i = y i then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hp i (Finset.mem_compl.mp hi)]
    simp [pauliSingle, Matrix.one_apply]
  rw [hc, Finset.prod_boole]
  have hS : ∏ i ∈ S, pauliSingle (p i) (x i) (y i) = ∏ i : S, pauliSingle (p i) (x i) (y i) :=
    (Finset.prod_coe_sort S (fun i => pauliSingle (p i) (x i) (y i))).symm
  rw [hS]
  by_cases h : ∀ i ∈ Sᶜ, x i = y i
  · have h' : ∀ i, i ∉ S → x i = y i := fun i hi => h i (Finset.mem_compl.mpr hi)
    rw [if_pos h, if_pos h', mul_one]
  · have h' : ¬ ∀ i, i ∉ S → x i = y i := fun h' => h (fun i hi => h' i (Finset.mem_compl.mp hi))
    rw [if_neg h, if_neg h', mul_zero]

end LOCAux

open LOCAux in
theorem solution {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ∀ a ∈ localUnitary S, ∀ b ∈ localUnitary T, a * b = b * a := by
  intro a ha b hb
  have hbT : supportedMatrix T (b : Mat n) := supported_of_commute T _ (fun A hA => hb A hA)
  have hbS : supportedMatrix Sᶜ (b : Mat n) := supported_mono T Sᶜ
    (by intro i hi; rw [Finset.mem_compl]; exact Finset.disjoint_right.mp hST hi) _ hbT
  apply Subtype.ext
  exact ha _ hbS
