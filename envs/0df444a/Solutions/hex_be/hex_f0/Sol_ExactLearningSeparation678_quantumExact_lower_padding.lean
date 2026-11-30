-- Prove2me | solution 1 for ExactLearningSeparation678.quantumExact_lower_padding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:04:31.871789+00:00
-- url     : https://prove2.me/submissions/8e8a3eb5-a603-4cdd-9eea-71cb90f5bede

import Definitions.hex_3c.hex_b3.Def_QAlgorithms_Defs_Learning
import Theorems.hex_a2.hex_b8.Thm_QAlgorithms_LearningSurvey_servedioGortler_quantum_lower

set_option autoImplicit false

namespace ExactLearningSeparation678.PadTransport

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open QAlgorithms Matrix

section
variable {μ κ : Type} [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
set_option linter.unusedSectionVars false

/-- The isometric embedding matrix of an injective map `E : μ → κ`. -/
noncomputable def Jm (E : μ → κ) : Matrix κ μ ℂ := Matrix.of fun p q => if p = E q then 1 else 0

lemma Jm_mulVec_apply_E (E : μ → κ) (hE : Function.Injective E) (v : μ → ℂ) (q : μ) :
    (Jm E *ᵥ v) (E q) = v q := by
  simp only [Matrix.mulVec, dotProduct, Jm, Matrix.of_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb; simp [hE.ne (Ne.symm hb)]
  · simp

lemma Jm_mulVec_apply_not (E : μ → κ) (v : μ → ℂ) (p : κ) (hp : ∀ q, E q ≠ p) :
    (Jm E *ᵥ v) p = 0 := by
  simp only [Matrix.mulVec, dotProduct, Jm, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro q _; simp [Ne.symm (hp q)]

lemma Jm_conj_mul (E : μ → κ) (hE : Function.Injective E) :
    (Jm E)ᴴ * Jm E = 1 := by
  ext q1 q2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jm, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (E q1)]
  · by_cases h : q1 = q2
    · subst h; simp
    · simp [h, hE.ne h]
  · intro b _ hb; simp [hb]
  · simp

/-- Sum transfer along an injective map, for functions vanishing off its range. -/
lemma sum_transfer {M : Type} [AddCommMonoid M] (E : μ → κ) (hE : Function.Injective E)
    (g : κ → M) (hg : ∀ p, (∀ q, E q ≠ p) → g p = 0) :
    ∑ p, g p = ∑ q, g (E q) := by
  classical
  have : ∑ q, g (E q) = ∑ p ∈ Finset.univ.map ⟨E, hE⟩, g p := by
    rw [Finset.sum_map]; rfl
  rw [this]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  apply hg
  intro q hq
  apply hp
  rw [Finset.mem_map]
  exact ⟨q, Finset.mem_univ _, hq⟩

/-- The extended unitary `J U Jᴴ + (1 - J Jᴴ)`. -/
noncomputable def extU (E : μ → κ) (U : Matrix μ μ ℂ) : Matrix κ κ ℂ :=
  Jm E * U * (Jm E)ᴴ + (1 - Jm E * (Jm E)ᴴ)

lemma extU_mul_J (E : μ → κ) (hE : Function.Injective E) (U : Matrix μ μ ℂ) :
    extU E U * Jm E = Jm E * U := by
  have h := Jm_conj_mul E hE
  unfold extU
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, h, Matrix.mul_one, Matrix.mul_one]
  abel

lemma extU_mem (E : μ → κ) (hE : Function.Injective E) (U : Matrix μ μ ℂ)
    (hU : U ∈ Matrix.unitaryGroup μ ℂ) : extU E U ∈ Matrix.unitaryGroup κ ℂ := by
  have h := Jm_conj_mul E hE
  have hU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff]
  set J := Jm E
  have hs : star (extU E U) = J * Uᴴ * Jᴴ + (1 - J * Jᴴ) := by
    unfold extU
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hs]
  have hA : Jᴴ * (1 - J * Jᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul, sub_self]
  have hB : (1 - J * Jᴴ) * J = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hC : (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul (1 : Matrix κ κ ℂ), Matrix.one_mul,
      Matrix.mul_assoc J, ← Matrix.mul_assoc Jᴴ, h, Matrix.one_mul]
    abel
  have hD : J * U * Jᴴ * (J * Uᴴ * Jᴴ) = J * Jᴴ := by
    have : U * Uᴴ = 1 := hU'
    calc J * U * Jᴴ * (J * Uᴴ * Jᴴ) = J * U * (Jᴴ * J) * Uᴴ * Jᴴ := by
          simp only [Matrix.mul_assoc]
      _ = J * Jᴴ := by rw [h, Matrix.mul_one, Matrix.mul_assoc J U, this, Matrix.mul_one]
  have hE1 : J * U * Jᴴ * (1 - J * Jᴴ) = 0 := by
    rw [Matrix.mul_assoc, hA, Matrix.mul_zero]
  have hE2 : (1 - J * Jᴴ) * (J * Uᴴ * Jᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.zero_mul, Matrix.zero_mul]
  unfold extU
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hD, hE1, hE2, hC]
  abel

end

/-- Zero-padding extension of a concept along an injection. -/
noncomputable def ext {ι ι' : Type} (e : ι → ι') (c : ι → Bool) : ι' → Bool :=
  Function.extend e c (fun _ => false)

lemma ext_apply {ι ι' : Type} (e : ι → ι') (he : Function.Injective e) (c : ι → Bool) (i : ι) :
    ext e c (e i) = c i := he.extend_apply _ _ _

lemma ext_inj {ι ι' : Type} (e : ι → ι') (he : Function.Injective e) :
    Function.Injective (ext e) := by
  intro c c' h
  funext i
  have := congrFun h (e i)
  rwa [ext_apply e he, ext_apply e he] at this

lemma prob_eq {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (z : ι) :
    prob ψ z = ‖WithLp.ofLp ψ z‖ ^ 2 := by
  simp [prob, ket, EuclideanSpace.inner_single_left]

section T
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {w : ℕ}

/-- The coordinate embedding of full registers. -/
def Emb (e : ι → ι') : (ι × Bool) × Fin w → (ι' × Bool) × Fin w := fun q => ((e q.1.1, q.1.2), q.2)

lemma Emb_inj (e : ι → ι') (he : Function.Injective e) :
    Function.Injective (Emb (w := w) e) := by
  rintro ⟨⟨i, b⟩, x⟩ ⟨⟨i', b'⟩, x'⟩ h
  simp only [Emb, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [he h1, h2, h3]

lemma norm_transfer (e : ι → ι') (he : Function.Injective e)
    (v : EuclideanSpace ℂ ((ι × Bool) × Fin w)) :
    ‖(WithLp.toLp 2 (Jm (Emb e) *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ ((ι' × Bool) × Fin w))‖ =
      ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [sum_transfer (Emb e) (Emb_inj e he)]
  · apply Finset.sum_congr rfl; intro q _
    simp only [WithLp.ofLp_toLp]
    rw [Jm_mulVec_apply_E (Emb e) (Emb_inj e he)]
  · intro p hp
    simp only [WithLp.ofLp_toLp]
    rw [Jm_mulVec_apply_not (Emb e) _ p hp]; simp

lemma kentry1 (e : ι → ι') (he : Function.Injective e) (c : ι → Bool)
    (r q : (ι × Bool) × Fin w) :
    Matrix.kronecker (xorOracle (ext e c)) (1 : Matrix (Fin w) (Fin w) ℂ) (Emb e r) (Emb e q) =
      Matrix.kronecker (xorOracle c) (1 : Matrix (Fin w) (Fin w) ℂ) r q := by
  obtain ⟨⟨i, b⟩, x⟩ := r
  obtain ⟨⟨i', b'⟩, x'⟩ := q
  show xorOracle (ext e c) (e i, b) (e i', b') * (1 : Matrix (Fin w) (Fin w) ℂ) x x' =
    xorOracle c (i, b) (i', b') * (1 : Matrix (Fin w) (Fin w) ℂ) x x'
  simp only [xorOracle, Matrix.of_apply, ext_apply e he, he.eq_iff]

lemma kentry2 (e : ι → ι') (c : ι → Bool) (p : (ι' × Bool) × Fin w)
    (hp : ∀ r, Emb e r ≠ p) (q : (ι × Bool) × Fin w) :
    Matrix.kronecker (xorOracle (ext e c)) (1 : Matrix (Fin w) (Fin w) ℂ) p (Emb e q) = 0 := by
  obtain ⟨⟨i, b⟩, x⟩ := q
  obtain ⟨⟨j, b'⟩, x'⟩ := p
  show xorOracle (ext e c) (j, b') (e i, b) * (1 : Matrix (Fin w) (Fin w) ℂ) x' x = 0
  simp only [xorOracle, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : j = e i
  · by_cases h3 : x' = x
    · exfalso; apply hp ((i, b'), x); simp [Emb, h1, h3]
    · simp [h3]
  · simp [h1]

lemma oracle_intertwine (e : ι → ι') (he : Function.Injective e) (c : ι → Bool)
    (v : (ι × Bool) × Fin w → ℂ) :
    Matrix.kronecker (xorOracle (ext e c)) (1 : Matrix (Fin w) (Fin w) ℂ) *ᵥ (Jm (Emb e) *ᵥ v) =
      Jm (Emb e) *ᵥ (Matrix.kronecker (xorOracle c) (1 : Matrix (Fin w) (Fin w) ℂ) *ᵥ v) := by
  have hEi := Emb_inj (w := w) e he
  funext p
  have hL : (Matrix.kronecker (xorOracle (ext e c)) (1 : Matrix (Fin w) (Fin w) ℂ) *ᵥ
      (Jm (Emb e) *ᵥ v)) p =
      ∑ q, Matrix.kronecker (xorOracle (ext e c)) (1 : Matrix (Fin w) (Fin w) ℂ) p (Emb e q) * v q := by
    rw [Matrix.mulVec, dotProduct, sum_transfer (Emb e) hEi]
    · apply Finset.sum_congr rfl; intro q _
      rw [Jm_mulVec_apply_E (Emb e) hEi]
    · intro p' hp'
      rw [Jm_mulVec_apply_not (Emb e) _ p' hp', mul_zero]
  rw [hL]
  by_cases hp : ∃ r, Emb e r = p
  · obtain ⟨r, rfl⟩ := hp
    rw [Jm_mulVec_apply_E (Emb e) hEi, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro q _
    rw [kentry1 e he c]
  · push Not at hp
    rw [Jm_mulVec_apply_not (Emb e) _ p hp]
    apply Finset.sum_eq_zero; intro q _
    rw [kentry2 e c p hp, zero_mul]

lemma extU_mulVec (E : (ι × Bool) × Fin w → (ι' × Bool) × Fin w) (hE : Function.Injective E)
    (U : Matrix ((ι × Bool) × Fin w) ((ι × Bool) × Fin w) ℂ) (v : (ι × Bool) × Fin w → ℂ) :
    extU E U *ᵥ (Jm E *ᵥ v) = Jm E *ᵥ (U *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, extU_mul_J E hE, Matrix.mulVec_mulVec]

/-- The transported algorithm. -/
noncomputable def transA (e : ι → ι') (he : Function.Injective e) {T : ℕ}
    (A : QueryAlg ι Bool (Fin w) T) : QueryAlg ι' Bool (Fin w) T where
  start := WithLp.toLp 2 (Jm (Emb e) *ᵥ WithLp.ofLp A.start)
  start_unit := (norm_transfer e he A.start).trans A.start_unit
  U := fun k => ⟨extU (Emb e) (A.U k).1, extU_mem (Emb e) (Emb_inj e he) (A.U k).1 (A.U k).2⟩

lemma transA_state (e : ι → ι') (he : Function.Injective e) {T : ℕ}
    (A : QueryAlg ι Bool (Fin w) T) (c : ι → Bool) (k : Fin (T + 1)) :
    WithLp.ofLp ((transA e he A).stateAt (xorOracle (ext e c)) k) =
      Jm (Emb e) *ᵥ WithLp.ofLp (A.stateAt (xorOracle c) k) := by
  have hEi := Emb_inj (w := w) e he
  induction k using Fin.induction with
  | zero =>
    simp only [QueryAlg.stateAt, Fin.induction_zero, act, WithLp.ofLp_toLp]
    exact extU_mulVec (Emb e) hEi _ _
  | succ i ih =>
    simp only [QueryAlg.stateAt, Fin.induction_succ, act, WithLp.ofLp_toLp] at ih ⊢
    rw [ih]
    rw [oracle_intertwine e he c]
    exact extU_mulVec (Emb e) hEi _ _

/-- Transport of a query learner along an injection of coordinate sets. -/
theorem transport (e : ι → ι') (he : Function.Injective e) (C : Finset (ι → Bool)) (T : ℕ)
    (A : QueryAlg ι Bool (Fin w) T) (out : (ι × Bool) × Fin w → (ι → Bool))
    (hA : Learning.IsQExactLearner A out C) :
    ∃ (A' : QueryAlg ι' Bool (Fin w) T) (out' : (ι' × Bool) × Fin w → (ι' → Bool)),
      Learning.IsQExactLearner A' out' (C.image (ext e)) := by
  have hEi := Emb_inj (w := w) e he
  let out' : (ι' × Bool) × Fin w → (ι' → Bool) :=
    Function.extend (Emb e) (fun q => ext e (out q)) (fun _ => fun _ => false)
  refine ⟨transA e he A, out', ?_⟩
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  have h1 := hA c hc
  unfold QueryAlg.outputProb probEvent at h1 ⊢
  rw [Finset.sum_filter] at h1 ⊢
  convert h1 using 1
  rw [sum_transfer (Emb e) hEi]
  · apply Finset.sum_congr rfl
    intro q _
    have hout : out' (Emb e q) = ext e (out q) := hEi.extend_apply _ _ _
    rw [hout, prob_eq, prob_eq]
    simp only [QueryAlg.finalState]
    rw [transA_state e he A c, Jm_mulVec_apply_E (Emb e) hEi]
    simp only [(ext_inj e he).eq_iff]
  · intro p hp
    rw [prob_eq]
    simp only [QueryAlg.finalState]
    rw [transA_state e he A c, Jm_mulVec_apply_not (Emb e) _ p hp]
    simp

end T

end ExactLearningSeparation678.PadTransport

open ExactLearningSeparation678.PadTransport in
theorem solution :
    ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Finset (ι → Bool)),
      2 ≤ C.card → ∀ n : ℕ, 1 ≤ n → Fintype.card ι ≤ 2 ^ n →
      ∀ (w T : ℕ) (A : QAlgorithms.QueryAlg ι Bool (Fin w) T)
        (out : (ι × Bool) × Fin w → (ι → Bool)),
        QAlgorithms.Learning.IsQExactLearner A out C →
          K * Real.log (C.card : ℝ) / (n : ℝ) ≤ (T : ℝ) := by
  obtain ⟨K, hK, hSG⟩ := QAlgorithms.LearningSurvey.servedioGortler_quantum_lower
  refine ⟨K, hK, ?_⟩
  intro ι _ _ C hC n hn hcard w T A out hA
  have hcard' : Fintype.card ι ≤ Fintype.card (QAlgorithms.Qubits n) := by
    simpa [QAlgorithms.Qubits, Fintype.card_fun] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
  obtain ⟨A', out', hA'⟩ := transport e e.injective C T A out hA
  have hcardC : (C.image (ext e)).card = C.card :=
    Finset.card_image_of_injective _ (ext_inj e e.injective)
  have h := hSG n hn (C.image (ext e)) (by rw [hcardC]; exact hC) (Fin w) T A' out' hA'
  rw [hcardC] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc K * Real.log (C.card : ℝ) / (n : ℝ) = K * (Real.log (C.card : ℝ) / n) := by ring
    _ ≤ K * max (1 / Real.sqrt (QAlgorithms.Learning.gammaParam (C.image (ext e))))
          (Real.log (C.card : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le
    _ ≤ T := h
