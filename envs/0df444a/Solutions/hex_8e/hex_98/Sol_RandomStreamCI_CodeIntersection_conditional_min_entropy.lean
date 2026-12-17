-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.conditional_min_entropy
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:30:01.562669+00:00
-- url     : https://prove2.me/submissions/24e222e7-f26e-44aa-9b9e-ce4485047ac1

import Definitions.hex_fd.hex_eb.Def_RandomStreamCI_CodeIntersection_Branching

noncomputable section

open RandomStreamCI.CodeIntersection
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace CMEAux

variable {n : ℕ} {Alphabet : Type} [Fintype Alphabet]

lemma sp_nonneg (E : Sample n Alphabet → Prop) : 0 ≤ streamProbability E := by
  unfold streamProbability uniformProbability eventMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> positivity

lemma sp_mono {E F : Sample n Alphabet → Prop} (h : ∀ x, E x → F x) :
    streamProbability E ≤ streamProbability F := by
  unfold streamProbability uniformProbability eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hE : E x
  · rw [if_pos hE, if_pos (h x hE)]
  · rw [if_neg hE]; split_ifs <;> positivity

lemma sp_pos_exists {E : Sample n Alphabet → Prop} (h : 0 < streamProbability E) :
    ∃ x, E x := by
  by_contra hne
  push_neg at hne
  have : streamProbability E = 0 := by
    unfold streamProbability uniformProbability eventMass
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (hne x)]
  linarith

lemma sp_pos_of {E : Sample n Alphabet → Prop} {x : Sample n Alphabet} (hx : E x) :
    0 < streamProbability E := by
  unfold streamProbability uniformProbability eventMass
  have hc : (0 : ℝ) < (Fintype.card (Sample n Alphabet) : ℝ)⁻¹ := by
    have : 0 < Fintype.card (Sample n Alphabet) := Fintype.card_pos_iff.mpr ⟨x⟩
    positivity
  have := Finset.single_le_sum
    (f := fun y => if E y then (Fintype.card (Sample n Alphabet) : ℝ)⁻¹ else 0)
    (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ x)
  simp only [hx, if_true] at this
  linarith

lemma sp_equiv (σ : Sample n Alphabet ≃ Sample n Alphabet) (E : Sample n Alphabet → Prop) :
    streamProbability (fun ω => E (σ ω)) = streamProbability E := by
  unfold streamProbability uniformProbability eventMass
  exact Equiv.sum_comp σ (fun ω => if E ω then (Fintype.card (Sample n Alphabet) : ℝ)⁻¹ else 0)

lemma sp_partition {β : Type*} [Fintype β] (E : Sample n Alphabet → Prop) (f : Sample n Alphabet → β) :
    ∑ b, streamProbability (fun ω => E ω ∧ f ω = b) = streamProbability E := by
  unfold streamProbability uniformProbability eventMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hE : E ω
  · simp only [hE, true_and, if_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hE]

/-- Flipping the oracle on `A` by `y`. -/
def oflip {m : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph] (A : Finset (Address m Alph))
    (y : A → Bool) (H : Oracle m Alph) : Oracle m Alph :=
  fun u => if h : u ∈ A then xor (H u) (y ⟨u, h⟩) else H u

lemma flip_flip {m : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph] (A : Finset (Address m Alph))
    (y : A → Bool) (H : Oracle m Alph) : oflip A y (oflip A y H) = H := by
  funext u
  unfold oflip
  by_cases h : u ∈ A
  · simp only [dif_pos h]
    cases H u <;> cases y ⟨u, h⟩ <;> rfl
  · simp only [dif_neg h]

lemma flip_restrict {m : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    (A : Finset (Address m Alph)) (y : A → Bool) (H : Oracle m Alph) :
    (fun u : A => oflip A y H u) = fun u : A => xor (H u.1) (y u) := by
  funext u
  unfold oflip
  rw [dif_pos u.2]

/-- The sample-space bijection flipping the oracle on `A`. -/
def flipEquiv [DecidableEq Alphabet] (A : Finset (Address n Alphabet)) (y : A → Bool) :
    Sample n Alphabet ≃ Sample n Alphabet where
  toFun ω := (oflip A y ω.1, ω.2)
  invFun ω := (oflip A y ω.1, ω.2)
  left_inv ω := by simp [flip_flip]
  right_inv ω := by simp [flip_flip]

end CMEAux


open CMEAux in
/-- Proposition 9, p. 9 (16), for a program of width w = 2^S, i.e. S = log₂ w.
Bad positive-mass vertices have conditional total mass at most epsilon. -/
theorem solution {n w : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] (B : BranchingProgram n Alphabet w)
    (t : ℕ) (ht : t ≤ Fintype.card (Address n Alphabet))
    (A : Finset (Address n Alphabet)) (hA : A.card = t) (ε : ℝ) (hε : 0 < ε) :
    (∑ v : Fin w,
      if 0 < streamProbability (B.vertexEvent t v A) ∧
          minEntropy (B.restrictedPosterior t v A) < (t : ℝ) - log₂ w - log₂ (1 / ε)
      then streamProbability (B.vertexEvent t v A) else 0) /
      streamProbability (fun ω => seen ω.2 t = A) ≤ ε := by
  have hw : 0 < w := Fin.pos B.start
  set pA := streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A) with hpA
  have hpA0 : 0 ≤ pA := sp_nonneg _
  rcases hpA0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact hε.le
  -- by the oflip symmetry, every restriction value has the same mass
  have hsame : ∀ x x' : A → Bool,
      streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x) =
      streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x') := by
    intro x x'
    rw [← sp_equiv (flipEquiv A (fun u => xor (x u) (x' u)))
      (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x)]
    congr 1
    funext ω
    show (seen ω.2 t = A ∧ (fun u : A => oflip A (fun u => xor (x u) (x' u)) ω.1 u) = x) =
      (seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x')
    rw [flip_restrict]
    apply propext
    apply and_congr_right
    intro _
    constructor
    · intro h
      funext u
      have := congrFun h u
      cases hx : x u <;> cases hx' : x' u <;> cases hH : ω.1 u <;> simp_all
    · intro h
      funext u
      have := congrFun h u
      cases hx : x u <;> cases hx' : x' u <;> cases hH : ω.1 u <;> simp_all
  have hind : ∀ x : A → Bool,
      streamProbability (fun ω : Sample n Alphabet => seen ω.2 t = A ∧ (fun u : A => ω.1 u) = x) =
        pA * (1 / 2 ^ t) := by
    intro x
    have hpart := sp_partition (fun ω : Sample n Alphabet => seen ω.2 t = A)
      (fun ω : Sample n Alphabet => (fun u : A => ω.1 u))
    rw [Finset.sum_congr rfl (fun x' _ => hsame x' x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hA, nsmul_eq_mul] at hpart
    rw [hpA, ← hpart]
    push_cast
    field_simp
  -- a bad vertex has small conditional mass
  have hbad : ∀ v : Fin w, 0 < streamProbability (B.vertexEvent t v A) →
      minEntropy (B.restrictedPosterior t v A) < (t : ℝ) - log₂ w - log₂ (1 / ε) →
      streamProbability (B.vertexEvent t v A) < ε / w * pA := by
    intro v hv hbadv
    set a := streamProbability (B.vertexEvent t v A) with ha
    have hpost : ∀ x, B.restrictedPosterior t v A x ≤ pA * (1 / 2 ^ t) / a := by
      intro x
      unfold BranchingProgram.restrictedPosterior BranchingProgram.posterior
      apply div_le_div_of_nonneg_right _ hv.le
      rw [← hind x]
      apply sp_mono
      rintro ω ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    obtain ⟨ω0, hω0⟩ := sp_pos_exists hv
    have hx0 : 0 < B.restrictedPosterior t v A (fun u : A => ω0.1 u) := by
      unfold BranchingProgram.restrictedPosterior BranchingProgram.posterior
      apply div_pos _ hv
      exact sp_pos_of (E := fun ω : Sample n Alphabet =>
        B.vertexEvent t v A ω ∧ (fun u : A => ω.1 u) = (fun u : A => ω0.1 u)) ⟨hω0, rfl⟩
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    have hq : 0 < pA * (1 / 2 ^ t) / a := by positivity
    have hmin : log₂ (a / (pA * (1 / 2 ^ t))) ≤ minEntropy (B.restrictedPosterior t v A) := by
      unfold minEntropy
      refine le_csInf ?_ ?_
      · exact ⟨_, (fun u : A => ω0.1 u), hx0, rfl⟩
      rintro h ⟨x, hx, rfl⟩
      unfold log₂
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have := one_div_le_one_div_of_le hx (hpost x)
      rwa [one_div_div] at this
    have hR : log₂ (2 ^ t * ε / w) = (t : ℝ) - log₂ w - log₂ (1 / ε) := by
      unfold log₂
      have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
      rw [Real.logb_div (by positivity) hw', Real.logb_mul (by positivity) hε.ne', Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), one_div, Real.logb_inv]
      ring
    have hlt : log₂ (a / (pA * (1 / 2 ^ t))) < log₂ (2 ^ t * ε / w) := by
      rw [hR]; linarith
    unfold log₂ at hlt
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    rw [Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)] at hlt
    rw [div_lt_div_iff₀ (by positivity) hw'] at hlt
    have hsimp : 2 ^ t * ε * (pA * (1 / 2 ^ t)) = ε * pA := by field_simp
    have h3 : a * w < ε * pA := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hw']
    linarith
  -- summing over the at most `w` bad vertices
  have hsum : (∑ v : Fin w,
      if 0 < streamProbability (B.vertexEvent t v A) ∧
          minEntropy (B.restrictedPosterior t v A) < (t : ℝ) - log₂ w - log₂ (1 / ε)
      then streamProbability (B.vertexEvent t v A) else 0) ≤ ∑ _v : Fin w, ε / w * pA := by
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h
    · exact (hbad v h.1 h.2).le
    · positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [div_le_iff₀ hpos]
  calc _ ≤ (w : ℝ) * (ε / w * pA) := hsum
    _ = ε * pA := by field_simp
