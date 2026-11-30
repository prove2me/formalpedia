-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.good_pair_advice_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:05.618666+00:00
-- url     : https://prove2.me/submissions/3961a819-f9bd-460f-baaf-31c4a98dc2f3

import Theorems.hex_d4.hex_87.Thm_StudentTeacher976_Adaptivity_good_pair_residual_recurrence
import Theorems.hex_14.hex_79.Thm_StudentTeacher976_Adaptivity_good_pair_exists
set_option autoImplicit false
open scoped BigOperators Classical

namespace StudentTeacher976.Adaptivity

private theorem ratio_pow_le_half (k : ℕ) (hk : 0 < k) :
    (((k : ℝ) - 1) / k) ^ k ≤ (1 / 2 : ℝ) := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hk1 : k = 1
  · simp [hk1]
  have hkbig : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  let a : ℝ := 1 / ((k : ℝ) - 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ a by linarith) k
  have hbig : (2 : ℝ) ≤ (1 + a) ^ k := by
    have hka : (1 : ℝ) ≤ (k : ℝ) * a := by
      dsimp [a]
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hmul : (((k : ℝ) - 1) / k) * (1 + a) = 1 := by
    dsimp [a]
    field_simp [ne_of_gt hkreal, sub_ne_zero.mpr (ne_of_gt hkbig)]
    <;> ring
  have hp := congrArg (fun x : ℝ => x ^ k) hmul
  rw [mul_pow, one_pow] at hp
  have hnon : 0 ≤ (((k : ℝ) - 1) / k) ^ k := by positivity
  nlinarith

 theorem polynomial_good_pair_cover_source {α : Type*} [DecidableEq α]
    (U : Finset α) (n k : ℕ) (hk : 0 < k) (hU : U.card ≤ 2 ^ n)
    (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    ∃ A : List (Finset α), ∃ R : Finset α,
      A.length ≤ k * (n + 1) ∧
      (∀ S ∈ A, S ⊆ U ∧ S.card = k - 1) ∧ R ⊆ U ∧ R.card < k ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ S ∈ A, G S x := by
  classical
  let rho : ℝ := ((k : ℝ) - 1) / k
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hrho : 0 ≤ rho := by
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (by linarith) hkreal.le
  have hind : ∀ t : ℕ, ∃ A : List (Finset α), ∃ R : Finset α,
      A.length ≤ t ∧ (∀ S ∈ A, S ⊆ U ∧ S.card = k - 1) ∧ R ⊆ U ∧
      (∀ x ∈ U, x ∈ R ∨ ∃ S ∈ A, G S x) ∧
      (R.card < k ∨ (R.card : ℝ) ≤ rho ^ t * U.card + ((k : ℝ) - 1)) := by
    intro t
    induction t with
    | zero => exact ⟨[], U, by simp, by simp, Finset.Subset.refl _,
        fun x hx => Or.inl hx, Or.inr (by
          have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
          simp only [pow_zero, one_mul]
          linarith)⟩
    | succ t ih =>
      obtain ⟨A, R, hA, hAS, hRU, hcover, hsize⟩ := ih
      by_cases hsmall : R.card < k
      · exact ⟨A, R, by omega, hAS, hRU, hcover, Or.inl hsmall⟩
      have hbound : (R.card : ℝ) ≤ rho ^ t * U.card + ((k : ℝ) - 1) := hsize.resolve_left hsmall
      obtain ⟨S, hSR, hS, hcontract⟩ :=
        good_pair_residual_recurrence R k hk (by omega) G
          (fun V hVR => hgood V (hVR.trans hRU))
      let D := R.filter fun x => x ∉ S ∧ G S x
      refine ⟨S :: A, R \ D, by simpa using (show A.length + 1 ≤ t + 1 by omega), ?_,
        (Finset.sdiff_subset).trans hRU, ?_, Or.inr ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · exact ⟨hSR.trans hRU, hS⟩
        · exact hAS T hT
      · intro x hx
        rcases hcover x hx with h | h
        · by_cases hxD : x ∈ D
          · exact Or.inr ⟨S, List.mem_cons_self, (Finset.mem_filter.mp hxD).2.2⟩
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨h, hxD⟩)
        · obtain ⟨T, hT, hxT⟩ := h
          exact Or.inr ⟨T, List.mem_cons_of_mem _ hT, hxT⟩
      · have hc : (k : ℝ) * (R \ D).card ≤
            ((k : ℝ) - 1) * R.card + ((k : ℝ) - 1) := by
          have hc' : k * (R \ D).card ≤ (k - 1) * R.card + (k - 1) := hcontract
          have hcast : (k : ℝ) * (R \ D).card ≤
              ((k - 1 : ℕ) : ℝ) * R.card + ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast hc'
          simpa [Nat.cast_sub (show 1 ≤ k by omega)] using hcast
        have hrnew : ((R \ D).card : ℝ) ≤ rho * R.card + rho := by
          dsimp [rho]
          apply (mul_le_mul_iff_left₀ hkreal).mp
          field_simp at *
          nlinarith
        have hfix : rho * ((k : ℝ) - 1) + rho = (k : ℝ) - 1 := by
          dsimp [rho]
          field_simp
          <;> ring
        calc
          ((R \ D).card : ℝ) ≤ rho * R.card + rho := hrnew
          _ ≤ rho * (rho ^ t * U.card + ((k : ℝ) - 1)) + rho :=
            add_le_add (mul_le_mul_of_nonneg_left hbound hrho) le_rfl
          _ = rho ^ (t + 1) * U.card + ((k : ℝ) - 1) := by
            rw [pow_succ, mul_add, add_assoc, hfix]
            ring
  obtain ⟨A, R, hA, hAS, hRU, hcover, hsize⟩ := hind (k * (n + 1))
  refine ⟨A, R, hA, hAS, hRU, ?_, hcover⟩
  rcases hsize with hsmall | hbound
  · exact hsmall
  · have hbase : rho ^ k ≤ (1 / 2 : ℝ) := ratio_pow_le_half k hk
    have hpow : rho ^ (k * (n + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hrho _) hbase _
    have hUreal : (U.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hU
    have hhalf : (R.card : ℝ) ≤ 1 / 2 + ((k : ℝ) - 1) := by
      calc
        (R.card : ℝ) ≤ rho ^ (k * (n + 1)) * U.card + ((k : ℝ) - 1) := hbound
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n + ((k : ℝ) - 1) :=
          add_le_add (mul_le_mul hpow hUreal (by positivity) (by positivity)) le_rfl
        _ = 1 / 2 + ((k : ℝ) - 1) := by rw [pow_succ, div_pow]; field_simp; ring
    have hlt : (R.card : ℝ) < k := by linarith
    exact_mod_cast hlt

end StudentTeacher976.Adaptivity

open StudentTeacher976.Adaptivity

private theorem words_length (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih => simp [wordsOfLength, ih, pow_succ]; omega

private theorem words_mem (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength, ih]

theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (n k : ℕ) (hsize : k = resource r (n * k))
    (f : TupleStudent) (hf : UniformTupleStudent i f)
    (hshape : TupleStudentShape W n k (resource q (n * k)) f)
    (hsolve : TupleStudentWins W n k (resource q (n * k)) (normalize W f))
    (U : Finset Word) (hU : ∀ x, x ∈ U ↔ x ∈ positiveInputs W n) :
    ∃ A : List (Finset Word), ∃ R : Finset Word,
      A.length ≤ k * (n + 1) ∧
      (∀ S ∈ A, S ⊆ U ∧ S.card = k - 1) ∧ R ⊆ U ∧ R.card < k ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ S ∈ A, x ∈ S ∨
        GoodPair W n k (resource q (n * k)) f S x := by
  classical
  have hk : 0 < k := by
    obtain ⟨ε, hε, hb⟩ := hr.2.2.2
    have hp := (hb (max 1 (n * k)) (by omega)).1
    rw [hsize]
    exact lt_of_lt_of_le Nat.zero_lt_one hp
  have hcard : U.card ≤ 2 ^ n := by
    calc
      U.card ≤ (wordsOfLength n).toFinset.card := Finset.card_le_card (by
        intro x hx
        exact List.mem_toFinset.mpr ((words_mem n x).mpr ((hU x).mp hx).1))
      _ ≤ (wordsOfLength n).length := List.toFinset_card_le _
      _ = 2 ^ n := words_length n
  have hgood : ∀ V ⊆ U, V.card = k →
      ∃ x ∈ V, GoodPair W n k (resource q (n * k)) f (V.erase x) x := by
    intro V hVU hVk
    exact good_pair_exists i L W r q hr hq n k hsize f hf hshape hsolve V
      (fun x hx => (hU x).mp (hVU hx)) hVk
  obtain ⟨A,R,hA,hAS,hRU,hsmall,hcover⟩ :=
    polynomial_good_pair_cover_source U n k hk hcard
      (GoodPair W n k (resource q (n * k)) f) hgood
  refine ⟨A,R,hA,hAS,hRU,hsmall,?_⟩
  intro x hx
  rcases hcover x hx with hxR | ⟨S,hSA,hG⟩
  · exact Or.inl hxR
  · exact Or.inr ⟨S,hSA,Or.inr hG⟩
