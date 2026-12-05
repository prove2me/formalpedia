-- Prove2me | solution 1 for AdlerVonStengel2026.strict_complementarity
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T14:02:17.83152+00:00
-- url     : https://prove2.me/submissions/3fecbffd-390e-4ac2-8d9c-aaa804452106

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs

/-!
Proofs for I. Adler, B. von Stengel, arXiv:2612.00930 (Lean library for mission 13).
-/

namespace AdlerVonStengel2026.Lib

open Matrix

variable {m n : ℕ}


lemma cmat_transpose (A : Matrix (Fin m) (Fin n) ℝ) : (Cmat A)ᵀ = -Cmat A := by
  ext (i | i) (j | j) <;> simp [Cmat]

lemma quad_cmat (A : Matrix (Fin m) (Fin n) ℝ) (z : Idx m n → ℝ) : z ⬝ᵥ (Cmat A *ᵥ z) = 0 := by
  have h1 : z ⬝ᵥ (Cmat A *ᵥ z) = z ⬝ᵥ ((Cmat A)ᵀ *ᵥ z) := by
    rw [mulVec_transpose, dotProduct_comm z (z ᵥ* Cmat A), ← dotProduct_mulVec]
  rw [cmat_transpose, neg_mulVec, dotProduct_neg] at h1
  linarith

lemma cmat_inl (A : Matrix (Fin m) (Fin n) ℝ) (z : Idx m n → ℝ) (i : Fin m) :
    (Cmat A *ᵥ z) (Sum.inl i) = (A *ᵥ (z ∘ Sum.inr)) i := by
  simp [Cmat, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks]

lemma cmat_inr (A : Matrix (Fin m) (Fin n) ℝ) (z : Idx m n → ℝ) (j : Fin n) :
    (Cmat A *ᵥ z) (Sum.inr j) = -(Aᵀ *ᵥ (z ∘ Sum.inl)) j := by
  simp [Cmat, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks]

lemma dvec_dot (b : Fin m → ℝ) (c : Fin n → ℝ) (z : Idx m n → ℝ) :
    dvec b c ⬝ᵥ z = b ⬝ᵥ (z ∘ Sum.inl) - c ⬝ᵥ (z ∘ Sum.inr) := by
  simp [dvec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

lemma weak_duality (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : PFeas A b x) (hy : DFeas A c y) :
    c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  calc c ⬝ᵥ x ≤ (Aᵀ *ᵥ y) ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hy.1 hx.2
    _ = y ⬝ᵥ (A *ᵥ x) := by
        rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
        exact dotProduct_comm _ _
    _ ≤ y ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx.1 hy.2
    _ = b ⬝ᵥ y := dotProduct_comm _ _

/-- The displayed argument after (2): a Farkas certificate excludes solutions of the Dantzig
system. -/
theorem farkas_excludes (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (q : Idx m n → ℝ) (hq : IsFarkas A b c q) : ¬ ∃ z, DantzigSol A b c z := by
  rintro ⟨z, hCz, -, hz⟩
  have h1 : 0 ≤ z ⬝ᵥ ((Cmat A)ᵀ *ᵥ q) := dotProduct_nonneg_of_nonneg hz hq.2.1
  have h2 : z ⬝ᵥ ((Cmat A)ᵀ *ᵥ q) = q ⬝ᵥ (Cmat A *ᵥ z) := by
    rw [mulVec_transpose, dotProduct_comm z, ← dotProduct_mulVec]
  have h3 : q ⬝ᵥ (Cmat A *ᵥ z) ≤ q ⬝ᵥ dvec b c := dotProduct_le_dotProduct_of_nonneg_left hCz hq.1
  have h4 := hq.2.2
  rw [dotProduct_comm] at h4
  linarith

lemma pfeas_of_dantzig (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (z : Idx m n → ℝ) (h : DantzigSol A b c z) :
    PFeas A b (z ∘ Sum.inr) ∧ DFeas A c (z ∘ Sum.inl) := by
  obtain ⟨hCz, -, hz⟩ := h
  refine ⟨⟨fun i => ?_, fun j => hz _⟩, ⟨fun j => ?_, fun i => hz _⟩⟩
  · have := hCz (Sum.inl i); rw [cmat_inl] at this; simpa [dvec] using this
  · have := hCz (Sum.inr j); rw [cmat_inr] at this; simp [dvec] at this; linarith

/-- Theorem 1 of the paper: the Dantzig system and its Farkas certificates resolve the LP pair. -/
theorem dantzig_resolution (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    (∀ z, DantzigSol A b c z →
      IsOptD A b c (z ∘ Sum.inl) ∧ IsOptP A b c (z ∘ Sum.inr) ∧
        b ⬝ᵥ (z ∘ Sum.inl) = c ⬝ᵥ (z ∘ Sum.inr)) ∧
    (∀ q, IsFarkas A b c q →
      0 ≤ q ∘ Sum.inl ∧ 0 ≤ q ∘ Sum.inr ∧ 0 ≤ Aᵀ *ᵥ (q ∘ Sum.inl) ∧ A *ᵥ (q ∘ Sum.inr) ≤ 0 ∧
      ((b ⬝ᵥ (q ∘ Sum.inl) < 0 ∧ ¬ ∃ x, PFeas A b x) ∨
        (0 < c ⬝ᵥ (q ∘ Sum.inr) ∧ ¬ ∃ y, DFeas A c y))) := by
  refine ⟨fun z hz => ?_, fun q hq => ?_⟩
  · obtain ⟨hP, hD⟩ := pfeas_of_dantzig A b c z hz
    have hgap := hz.2.1
    rw [dvec_dot] at hgap
    have heq : b ⬝ᵥ (z ∘ Sum.inl) = c ⬝ᵥ (z ∘ Sum.inr) :=
      le_antisymm (by linarith) (weak_duality A b c _ _ hP hD)
    refine ⟨⟨hD, fun y' hy' => ?_⟩, ⟨hP, fun x' hx' => ?_⟩, heq⟩
    · have := weak_duality A b c _ _ hP hy'; linarith
    · have := weak_duality A b c _ _ hx' hD; linarith
  · obtain ⟨hq0, hCq, hdq⟩ := hq
    rw [cmat_transpose, neg_mulVec] at hCq
    have hy0 : 0 ≤ q ∘ Sum.inl := fun i => hq0 _
    have hx0 : 0 ≤ q ∘ Sum.inr := fun j => hq0 _
    have hAy : 0 ≤ Aᵀ *ᵥ (q ∘ Sum.inl) := by
      intro j; have := hCq (Sum.inr j); simp [cmat_inr] at this; simpa using this
    have hAx : A *ᵥ (q ∘ Sum.inr) ≤ 0 := by
      intro i; have := hCq (Sum.inl i); simp [cmat_inl] at this; simpa using this
    refine ⟨hy0, hx0, hAy, hAx, ?_⟩
    rw [dvec_dot] at hdq
    by_cases hb : b ⬝ᵥ (q ∘ Sum.inl) < 0
    · refine Or.inl ⟨hb, ?_⟩
      rintro ⟨x, hx⟩
      have h1 : 0 ≤ (Aᵀ *ᵥ (q ∘ Sum.inl)) ⬝ᵥ x := dotProduct_nonneg_of_nonneg hAy hx.2
      have h2 : (Aᵀ *ᵥ (q ∘ Sum.inl)) ⬝ᵥ x = (q ∘ Sum.inl) ⬝ᵥ (A *ᵥ x) := by
        rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]; exact dotProduct_comm _ _
      have h3 : (q ∘ Sum.inl) ⬝ᵥ (A *ᵥ x) ≤ (q ∘ Sum.inl) ⬝ᵥ b :=
        dotProduct_le_dotProduct_of_nonneg_left hx.1 hy0
      rw [dotProduct_comm (q ∘ Sum.inl) b] at h3; linarith
    · refine Or.inr ⟨by linarith, ?_⟩
      rintro ⟨y, hy⟩
      have h1 : c ⬝ᵥ (q ∘ Sum.inr) ≤ (Aᵀ *ᵥ y) ⬝ᵥ (q ∘ Sum.inr) :=
        dotProduct_le_dotProduct_of_nonneg_right hy.1 hx0
      have h2 : (Aᵀ *ᵥ y) ⬝ᵥ (q ∘ Sum.inr) = y ⬝ᵥ (A *ᵥ (q ∘ Sum.inr)) := by
        rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]; exact dotProduct_comm _ _
      have h3 : y ⬝ᵥ (A *ᵥ (q ∘ Sum.inr)) ≤ y ⬝ᵥ 0 :=
        dotProduct_le_dotProduct_of_nonneg_left hAx hy.2
      simp at h3; linarith

/-- von Neumann's minimax theorem for finite matrix games over `ℝ`, derived from Mathlib's
Sion theorem: every matrix game with at least one row and one column has a value. -/
theorem matrix_game_value {ρ κ : Type*} [Fintype ρ] [Fintype κ] [Nonempty ρ] [Nonempty κ]
    (B : Matrix ρ κ ℝ) : ∃ v, IsValue B v := by
  classical
  set f : (κ → ℝ) → (ρ → ℝ) → ℝ := fun p q => q ⬝ᵥ (B *ᵥ p) with hf
  have lin_p (q : ρ → ℝ) (x y : κ → ℝ) (a b : ℝ) :
      f (a • x + b • y) q = a • f x q + b • f y q := by
    simp [hf, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul]
  have lin_q (p : κ → ℝ) (x y : ρ → ℝ) (a b : ℝ) :
      f p (a • x + b • y) = a • f p x + b • f p y := by
    simp [hf, add_dotProduct, smul_dotProduct]
  have cX := convex_stdSimplex ℝ κ
  have cY := convex_stdSimplex ℝ ρ
  have contp (q : ρ → ℝ) : Continuous fun p : κ → ℝ => f p q := by
    simp only [hf]; fun_prop
  have contq (p : κ → ℝ) : Continuous fun q : ρ → ℝ => f p q := by
    simp only [hf]; fun_prop
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := f)
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary κ)⟩ cX (isCompact_stdSimplex ℝ κ)
    (fun q _ => (contp q).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun q _ => ConvexOn.quasiconvexOn
      ⟨cX, fun x _ y _ s t _ _ _ => (lin_p q x y s t).le⟩)
    cY ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ρ)⟩ (isCompact_stdSimplex ℝ ρ)
    (fun p _ => (contq p).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p _ => ConcaveOn.quasiconcaveOn
      ⟨cY, fun x _ y _ s t _ _ _ => (lin_q p x y s t).ge⟩)
  refine ⟨f a b, ⟨a, ⟨ha.1, ha.2⟩, ?_⟩, ⟨b, ⟨hb.1, hb.2⟩, ?_⟩⟩
  · intro i
    have := hab a ha (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    simpa [hf, single_dotProduct] using this
  · intro j
    have := hab (Pi.single j 1) (single_mem_stdSimplex ℝ j) b hb
    simp only [hf, mulVec_single_one] at this
    show f a b ≤ (b ᵥ* B) j
    exact this

/-! ## Games: basic facts -/

/-- A value is unique: if `v` and `v'` are both values of `B`, then `v = v'`. -/
lemma value_unique {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) {v v' : ℝ}
    (h : IsValue B v) (h' : IsValue B v') : v = v' := by
  have key : ∀ {v v'}, IsValue B v → IsValue B v' → v' ≤ v := by
    rintro v v' ⟨⟨p, hp, hBp⟩, -⟩ ⟨-, ⟨q, hq, hqB⟩⟩
    have h1 : q ⬝ᵥ (B *ᵥ p) ≤ q ⬝ᵥ (fun _ => v) := dotProduct_le_dotProduct_of_nonneg_left hBp hq.1
    have h2 : (fun _ => v') ⬝ᵥ p ≤ (q ᵥ* B) ⬝ᵥ p := dotProduct_le_dotProduct_of_nonneg_right hqB hp.1
    rw [dotProduct_mulVec] at h1
    have e1 : q ⬝ᵥ (fun _ => v) = v := by
      simp [dotProduct, ← Finset.sum_mul, hq.2]
    have e2 : (fun _ => v') ⬝ᵥ p = v' := by
      simp [dotProduct, ← Finset.mul_sum, hp.2]
    linarith
  exact le_antisymm (key h' h) (key h h')

lemma kmat_transpose (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    (Kmat A b c)ᵀ = -Kmat A b c := by
  have hC : ∀ i j, Cmat A j i = -Cmat A i j := fun i j => by
    have := congrFun (congrFun (cmat_transpose A) i) j
    simpa using this
  ext (_ | i) (_ | j) <;> simp only [Matrix.transpose_apply, Matrix.neg_apply, Kmat]
  all_goals first | exact hC _ _ | simp

lemma kmat_some (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) (i : Idx m n) :
    (Kmat A b c *ᵥ a) (some i) = (Cmat A *ᵥ (a ∘ some)) i - dvec b c i * a none := by
  simp [Kmat, mulVec, dotProduct, Fintype.sum_option, sub_eq_add_neg, add_comm]

lemma kmat_none (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) :
    (Kmat A b c *ᵥ a) none = dvec b c ⬝ᵥ (a ∘ some) := by
  simp [Kmat, mulVec, dotProduct, Fintype.sum_option]

lemma gmat_some (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (i : Option (Idx m n)) :
    (Gmat A b c M *ᵥ a) (some i) = (Kmat A b c *ᵥ a) i := by
  simp [Gmat, mulVec, dotProduct]

lemma gmat_none (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) :
    (Gmat A b c M *ᵥ a) none = dvec b c ⬝ᵥ (a ∘ some) + 1 / (M + 1) * ∑ i, a (some i)
      - 1 / (M + 1) * M * a none := by
  simp [Gmat, mulVec, dotProduct, Fintype.sum_option, add_mul, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  ring

/-- Skew-symmetry: a column strategy `a` of `K` with `Ka ≤ 0`, padded with `0` on the added
rows, is a row strategy of `G_M` (and of `F_M`) that guarantees `0`. -/
lemma row_of_kcol (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (ha : IsStrategy a) (hKa : Kmat A b c *ᵥ a ≤ 0) :
    RowGuarantees (Gmat A b c M) (fun r => Option.elim r 0 a) 0 := by
  refine ⟨⟨fun r => ?_, ?_⟩, fun j => ?_⟩
  · cases r with
    | none => simp
    | some r => exact ha.1 r
  · simp [Fintype.sum_option, ha.2]
  · have h1 : ((fun r => Option.elim r 0 a) ᵥ* Gmat A b c M) j = (a ᵥ* Kmat A b c) j := by
      simp [vecMul, dotProduct, Fintype.sum_option, Gmat]
    have h2 : (a ᵥ* Kmat A b c) j = -(Kmat A b c *ᵥ a) j := by
      rw [← mulVec_transpose, kmat_transpose, neg_mulVec]; rfl
    rw [h1, h2]; have := hKa j; simp at this ⊢; linarith

/-! ## Section 5: the zero-value game `G_M` -/

lemma sum_option_split {α : Type*} [Fintype α] (a : Option α → ℝ) :
    ∑ o, a o = a none + ∑ i, a (some i) := Fintype.sum_option a

/-- Column guarantee `0` in `G_M` splits into `Ka ≤ 0` and the added row. -/
lemma colG_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) :
    ColGuarantees (Gmat A b c M) a 0 ↔ IsStrategy a ∧ Kmat A b c *ᵥ a ≤ 0 ∧
      dvec b c ⬝ᵥ (a ∘ some) + 1 / (M + 1) * ∑ i, a (some i) - 1 / (M + 1) * M * a none ≤ 0 := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun i => ?_, ?_⟩
    · have := h (some i); rw [gmat_some] at this; exact this
    · have := h none; rw [gmat_none] at this; exact this
  · rintro ⟨hs, hK, hlast⟩
    refine ⟨hs, fun r => ?_⟩
    cases r with
    | none => rw [gmat_none]; exact hlast
    | some i => rw [gmat_some]; exact hK i

/-- Complementarity in Dantzig's game: for `a = (p, t) ≥ 0` with `Ka ≤ 0`, `t · dᵀp = 0`. -/
lemma kmat_compl (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) (ha : 0 ≤ a) (hK : Kmat A b c *ᵥ a ≤ 0) :
    Cmat A *ᵥ (a ∘ some) ≤ a none • dvec b c ∧ dvec b c ⬝ᵥ (a ∘ some) ≤ 0 ∧
      a none * (dvec b c ⬝ᵥ (a ∘ some)) = 0 := by
  have hCp : Cmat A *ᵥ (a ∘ some) ≤ a none • dvec b c := fun i => by
    have := hK (some i); rw [kmat_some] at this; simp only [Pi.zero_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  have hdp : dvec b c ⬝ᵥ (a ∘ some) ≤ 0 := by
    have := hK none; rw [kmat_none] at this; simpa using this
  refine ⟨hCp, hdp, ?_⟩
  have hp : 0 ≤ a ∘ some := fun i => ha _
  have h1 := dotProduct_le_dotProduct_of_nonneg_left hCp hp
  rw [quad_cmat, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h1
  have h2 : a none * (dvec b c ⬝ᵥ (a ∘ some)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ha none) hdp
  linarith

lemma kmat_smul (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (k : ℝ) (a : Option (Idx m n) → ℝ) :
    Gmat A b c M *ᵥ (k • a) = k • (Gmat A b c M *ᵥ a) := mulVec_smul _ _ _

/-- Theorem 4 of the paper (the new zero-value game `G_M`). -/
theorem zero_game (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (hB : GoodBound A b c M) :
    IsValue (Gmat A b c M) 0 ∧
    ∀ a, IsColEq (Gmat A b c M) a →
      (0 < a none →
        IsOptD A b c (fun i => a (some (Sum.inl i)) / a none) ∧
          IsOptP A b c (fun j => a (some (Sum.inr j)) / a none)) ∧
      (a none = 0 →
        IsFarkas A b c (a ∘ some) ∧
          ((b ⬝ᵥ (fun i => a (some (Sum.inl i))) < 0 ∧ ¬ ∃ x, PFeas A b x) ∨
            (0 < c ⬝ᵥ (fun j => a (some (Sum.inr j))) ∧ ¬ ∃ y, DFeas A c y))) := by
  have hM1 : 0 < M + 1 := by linarith
  -- an explicit column strategy guaranteeing 0
  have hcol : ∃ a, ColGuarantees (Gmat A b c M) a 0 := by
    by_cases hfeas : ∃ z, DantzigSol A b c z
    · obtain ⟨z, ⟨hCz, hdz, hz⟩, hS⟩ := hB.1 hfeas
      set S := ∑ i, z i with hSdef
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hz i
      set a : Option (Idx m n) → ℝ := fun o => Option.elim o (1 / (1 + S)) (fun i => z i / (1 + S))
      have hpos : 0 < 1 + S := by linarith
      have hsome : a ∘ some = (1 / (1 + S)) • z := by
        funext i; simp [a, div_eq_inv_mul]
      refine ⟨a, (colG_iff A b c M a).2 ⟨⟨fun o => ?_, ?_⟩, fun i => ?_, ?_⟩⟩
      · cases o with
        | none => simp [a]; positivity
        | some i => simp [a]; exact div_nonneg (hz i) hpos.le
      · rw [sum_option_split]; simp [a, ← Finset.sum_div, ← hSdef]; field_simp
      · cases i with
        | none =>
          rw [kmat_none, hsome, dotProduct_smul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdz
        | some i =>
          rw [kmat_some, hsome, mulVec_smul]
          have := hCz i
          simp [a]
          rw [mul_comm (dvec b c i)]
          exact mul_le_mul_of_nonneg_left this (by positivity)
      · rw [hsome, dotProduct_smul, smul_eq_mul]
        simp only [a, Option.elim]
        have e : ∑ i, z i / (1 + S) = S / (1 + S) := by rw [Finset.sum_div]
        rw [e]
        have : 1 / (1 + S) * (dvec b c ⬝ᵥ z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hdz
        have h2 : 1 / (M + 1) * (S / (1 + S)) - 1 / (M + 1) * M * (1 / (1 + S)) ≤ 0 := by
          have key : 1 / (M + 1) * (S / (1 + S)) - 1 / (M + 1) * M * (1 / (1 + S)) =
              (S - M) / ((M + 1) * (1 + S)) := by
            field_simp
          rw [key]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
    · obtain ⟨u, ⟨hu, hCu, -⟩, hdu, hS⟩ := hB.2 hfeas
      set S := ∑ i, u i with hSdef
      have hSpos : 0 < S := by
        rcases (Finset.sum_nonneg fun i _ => hu i : 0 ≤ S).lt_or_eq with h | h
        · exact h
        · exfalso
          have hz : ∀ i, u i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).1 h.symm i (Finset.mem_univ _)
          have : u = 0 := funext hz
          rw [this] at hdu; simp at hdu
      set a : Option (Idx m n) → ℝ := fun o => Option.elim o 0 (fun i => u i / S)
      have hsome : a ∘ some = (1 / S) • u := by
        funext i; simp [a, div_eq_inv_mul]
      rw [cmat_transpose, neg_mulVec] at hCu
      refine ⟨a, (colG_iff A b c M a).2 ⟨⟨fun o => ?_, ?_⟩, fun i => ?_, ?_⟩⟩
      · cases o with
        | none => simp [a]
        | some i => simp [a]; exact div_nonneg (hu i) hSpos.le
      · rw [sum_option_split]; simp only [a, Option.elim, zero_add]
        rw [← Finset.sum_div, ← hSdef, div_self hSpos.ne']
      · cases i with
        | none =>
          rw [kmat_none, hsome, dotProduct_smul, smul_eq_mul, hdu]
          have : 0 < 1 / S := by positivity
          simp; linarith
        | some i =>
          rw [kmat_some, hsome, mulVec_smul]
          have := hCu i
          simp [a] at this ⊢
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      · rw [hsome, dotProduct_smul, smul_eq_mul, hdu]
        simp only [a, Option.elim]
        have e : ∑ i, u i / S = 1 := by rw [← Finset.sum_div, ← hSdef, div_self hSpos.ne']
        rw [e]
        have h1 : 1 / (M + 1) ≤ 1 / S * 1 := by
          rw [mul_one]
          exact one_div_le_one_div_of_le hSpos (by linarith)
        have : 1 / (M + 1) < 1 / S := by
          apply one_div_lt_one_div_of_lt hSpos; linarith
        nlinarith
  obtain ⟨a0, ha0⟩ := hcol
  have hval : IsValue (Gmat A b c M) 0 := by
    obtain ⟨hs, hK, -⟩ := (colG_iff A b c M a0).1 ha0
    exact ⟨⟨a0, ha0⟩, ⟨_, row_of_kcol A b c M a0 hs hK⟩⟩
  refine ⟨hval, fun a ⟨v, hv, hav⟩ => ?_⟩
  have hv0 : v = 0 := value_unique _ hv hval
  subst hv0
  obtain ⟨hs, hK, hlast⟩ := (colG_iff A b c M a).1 hav
  obtain ⟨hCp, hdp, hcompl⟩ := kmat_compl A b c a hs.1 hK
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have hd0 : dvec b c ⬝ᵥ (a ∘ some) = 0 := by
      rcases mul_eq_zero.1 hcompl with h | h
      · linarith
      · exact h
    set z := (1 / a none) • (a ∘ some) with hz
    have hDz : DantzigSol A b c z := by
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · rw [hz, mulVec_smul]
        have := hCp i
        simp at this ⊢
        rw [inv_mul_le_iff₀ ht]; linarith
      · rw [hz, dotProduct_smul, hd0]; simp
      · simp [hz]; exact mul_nonneg (inv_nonneg.2 ht.le) (hs.1 _)
    obtain ⟨hD, hP, -⟩ := (dantzig_resolution A b c).1 z hDz
    have e1 : z ∘ Sum.inl = fun i => a (some (Sum.inl i)) / a none := by
      funext i; simp [hz, div_eq_inv_mul]
    have e2 : z ∘ Sum.inr = fun j => a (some (Sum.inr j)) / a none := by
      funext j; simp [hz, div_eq_inv_mul]
    rw [e1] at hD; rw [e2] at hP
    exact ⟨hD, hP⟩
  · have hsum : ∑ i, a (some i) = 1 := by
      have := hs.2; rw [sum_option_split, ht, zero_add] at this; exact this
    rw [hsum, ht] at hlast
    have hη : 0 < 1 / (M + 1) := by positivity
    have hneg : dvec b c ⬝ᵥ (a ∘ some) < 0 := by linarith
    have hF : IsFarkas A b c (a ∘ some) := by
      refine ⟨fun i => hs.1 _, ?_, hneg⟩
      rw [cmat_transpose, neg_mulVec]
      intro i; have := hCp i; rw [ht] at this; simp at this ⊢; linarith
    refine ⟨hF, ?_⟩
    obtain ⟨-, -, -, -, h⟩ := (dantzig_resolution A b c).2 _ hF
    exact h

/-! ## Section 3: the Brooks–Reny game `E_M` -/

lemma row_le_col {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) {q : ρ → ℝ}
    {p : κ → ℝ} {v δ : ℝ} (hq : RowGuarantees B q v) (hp : ColGuarantees B p δ) : v ≤ δ := by
  have h1 : q ⬝ᵥ (B *ᵥ p) ≤ q ⬝ᵥ (fun _ => δ) :=
    dotProduct_le_dotProduct_of_nonneg_left hp.2 hq.1.1
  have h2 : (fun _ => v) ⬝ᵥ p ≤ (q ᵥ* B) ⬝ᵥ p :=
    dotProduct_le_dotProduct_of_nonneg_right hq.2 hp.1.1
  rw [dotProduct_mulVec] at h1
  have e1 : q ⬝ᵥ (fun _ => δ) = δ := by simp [dotProduct, ← Finset.sum_mul, hq.1.2]
  have e2 : (fun _ => v) ⬝ᵥ p = v := by simp [dotProduct, ← Finset.mul_sum, hp.1.2]
  linarith

lemma emat_some (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (i : Idx m n) :
    (Emat A b c M *ᵥ a) (some i) =
      M * (Cmat A *ᵥ (a ∘ some)) i - dvec b c i * (a none + ∑ j, a (some j)) := by
  simp [Emat, mulVec, dotProduct, Fintype.sum_option, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc, mul_add]
  ring

lemma emat_none (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) :
    (Emat A b c M *ᵥ a) none = M * (dvec b c ⬝ᵥ (a ∘ some)) := by
  simp [Emat, mulVec, dotProduct, Fintype.sum_option, mul_assoc]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]

lemma emat_vec_some (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (q : Option (Idx m n) → ℝ) (j : Idx m n) :
    (q ᵥ* Emat A b c M) (some j) =
      M * ((Cmat A)ᵀ *ᵥ (q ∘ some)) j - dvec b c ⬝ᵥ (q ∘ some) + M * q none * dvec b c j := by
  simp [Emat, vecMul, dotProduct, Fintype.sum_option, mulVec, transpose_apply, mul_comm,
    mul_left_comm, mul_assoc]
  have key : ∀ (ι : Type) [Fintype ι] (f g h : ι → ℝ),
      ∑ x, (M * f x - g x) * h x = M * ∑ x, f x * h x - ∑ x, g x * h x := by
    intro ι _ f g h
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [key (Fin m), key (Fin n)]
  ring

lemma emat_vec_none (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (q : Option (Idx m n) → ℝ) :
    (q ᵥ* Emat A b c M) none = -(dvec b c ⬝ᵥ (q ∘ some)) := by
  simp [Emat, vecMul, dotProduct, Fintype.sum_option, mul_comm]

lemma dot_const {ι : Type*} [Fintype ι] (z : ι → ℝ) (w : ℝ) :
    z ⬝ᵥ (fun _ => w) = w * ∑ i, z i := by
  simp [dotProduct, Finset.mul_sum, mul_comm]

/-- Column strategies of `E_M` guaranteeing `δ` give feasible points `(M h, δ)` of `P_M`. -/
lemma colE_to_PM (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (hM : 0 < M) (a : Option (Idx m n) → ℝ) (δ : ℝ) (ha : ColGuarantees (Emat A b c M) a δ) :
    PMFeas A b c M (M • (a ∘ some)) δ := by
  obtain ⟨⟨ha0, hsum⟩, hE⟩ := ha
  rw [sum_option_split] at hsum
  refine ⟨fun i => ?_, ?_, ?_, fun i => ?_⟩
  · have := hE (some i); rw [emat_some, hsum] at this
    simp [mulVec_smul]; linarith
  · have := hE none; rw [emat_none] at this
    rw [dotProduct_smul, smul_eq_mul]; exact this
  · have h1 : ∑ i, (M • (a ∘ some)) i = M * ∑ i, a (some i) := by
      simp only [Pi.smul_apply, Function.comp, smul_eq_mul]; rw [Finset.mul_sum]
    rw [h1]
    have h0 := ha0 none
    simp only [Pi.zero_apply] at h0
    have : ∑ i, a (some i) ≤ 1 := by linarith
    nlinarith
  · exact mul_nonneg hM.le (ha0 _)

/-- Feasible points of `P_M` give column strategies of `E_M`. -/
lemma PM_to_colE (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (hM : 0 < M) (z : Idx m n → ℝ) (w : ℝ) (hz : PMFeas A b c M z w) :
    ColGuarantees (Emat A b c M) (fun o => Option.elim o (1 - (∑ i, z i) / M) (fun i => z i / M))
      w := by
  obtain ⟨hC, hd, hS, hz0⟩ := hz
  have hsome : (fun o => Option.elim o (1 - (∑ i, z i) / M) (fun i => z i / M)) ∘ some =
      (1 / M) • z := by
    funext i; simp [div_eq_inv_mul]
  have hs : ∑ i, z i / M = (∑ i, z i) / M := by rw [Finset.sum_div]
  refine ⟨⟨fun o => ?_, ?_⟩, fun o => ?_⟩
  · cases o with
    | none =>
      simp only [Pi.zero_apply, Option.elim]
      have : (∑ i, z i) / M ≤ 1 := by rw [div_le_one hM]; exact hS
      linarith
    | some i => exact div_nonneg (hz0 i) hM.le
  · rw [sum_option_split]; simp only [Option.elim]; rw [hs]; ring
  · cases o with
    | none =>
      rw [emat_none, hsome, dotProduct_smul, smul_eq_mul]
      field_simp; exact hd
    | some i =>
      rw [emat_some, hsome, mulVec_smul]
      simp only [Option.elim]
      rw [hs]
      have := hC i
      simp at this ⊢
      field_simp
      linarith

lemma pm_w_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (z : Idx m n → ℝ) (w : ℝ) (hz : PMFeas A b c M z w) : 0 ≤ w := by
  obtain ⟨hC, hd, -, hz0⟩ := hz
  have h1 := dotProduct_le_dotProduct_of_nonneg_left hC hz0
  rw [dotProduct_sub, quad_cmat, dot_const, dotProduct_comm] at h1
  have hS : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz0 i
  nlinarith

/-- Weak duality between `P_M` and `D_M`. -/
lemma pm_dm_weak (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (z : Idx m n → ℝ) (w : ℝ) (hz : PMFeas A b c M z w) (u : Idx m n → ℝ) (lam rho : ℝ)
    (hu : DMFeas A b c u lam rho) : -(dvec b c ⬝ᵥ u) - M * rho ≤ w := by
  obtain ⟨hC, hd, hS, hz0⟩ := hz
  obtain ⟨hD, hsum, hu0, hl, hr⟩ := hu
  have h1 := dotProduct_nonneg_of_nonneg hz0 hD
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, dot_const] at h1
  have h2 : z ⬝ᵥ ((Cmat A)ᵀ *ᵥ u) = u ⬝ᵥ (Cmat A *ᵥ z) := by
    rw [mulVec_transpose, dotProduct_comm z, ← dotProduct_mulVec]
  have h3 := dotProduct_le_dotProduct_of_nonneg_left hC hu0
  rw [dotProduct_sub, dot_const] at h3
  have h4 : lam * (dvec b c ⬝ᵥ z) ≤ lam * w := mul_le_mul_of_nonneg_left hd hl
  have h5 : rho * ∑ i, z i ≤ rho * M := mul_le_mul_of_nonneg_left hS hr
  rw [dotProduct_comm z (dvec b c)] at h1
  rw [dotProduct_comm u (dvec b c)] at h3
  have : w * ∑ i, u i + lam * w = w := by rw [mul_comm lam w, ← mul_add, hsum, mul_one]
  nlinarith

/-- The value of `E_M` is the Phase I optimum `w*` (first claim of Theorem 2). -/
lemma emat_value (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (hM : 0 < M) {zb : Idx m n → ℝ} {ws : ℝ} (hopt : IsPMOpt A b c M zb ws) :
    IsValue (Emat A b c M) ws := by
  obtain ⟨v, hv⟩ := matrix_game_value (Emat A b c M)
  have h1 : v ≤ ws := by
    obtain ⟨q, hq⟩ := hv.2
    exact row_le_col _ hq (PM_to_colE A b c hM zb ws hopt.1)
  have h2 : ws ≤ v := by
    obtain ⟨p, hp⟩ := hv.1
    exact hopt.2 _ _ (colE_to_PM A b c hM p v hp)
  rw [← le_antisymm h1 h2]; exact hv

/-- Mixing argument of Theorem 2 (ii): if the Dantzig system is feasible and `P_M` has an
optimum with strict slack in the size constraint, the optimum value is `0`. -/
lemma ws_zero_of_feasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {M : ℝ} (hM : 0 < M) {zb : Idx m n → ℝ} {ws : ℝ} (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (z : Idx m n → ℝ) (hz : DantzigSol A b c z) : ws = 0 := by
  obtain ⟨⟨hC, hd, hS, hz0b⟩, hmin⟩ := hopt
  obtain ⟨hCz, hdz, hz0⟩ := hz
  have hw0 : 0 ≤ ws := pm_w_nonneg A b c zb ws ⟨hC, hd, hS, hz0b⟩
  set S := ∑ i, z i
  set Sb := ∑ i, zb i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hz0 i
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun i _ => hz0b i
  set ε := (M - Sb) / (S + M) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by linarith)]; linarith
  have hfeas : PMFeas A b c M (ε • z + (1 - ε) • zb) ((1 - ε) * ws) := by
    refine ⟨fun i => ?_, ?_, ?_, fun i => ?_⟩
    · have h1 := hCz i
      have h2 := hC i
      simp only [Pi.sub_apply] at h2
      simp only [mulVec_add, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      nlinarith
    · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith
    · have e : ∑ i, (ε • z + (1 - ε) • zb) i = ε * S + (1 - ε) * Sb := by
        simp [Finset.sum_add_distrib, S, Sb]
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      rw [e]
      have : ε * (S + M) = M - Sb := by
        rw [hε]; field_simp
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hz0 i; have := hz0b i
      nlinarith
  have := hmin _ _ hfeas
  nlinarith

/-- Theorem 2 of the paper (the Brooks–Reny game `E_M`). -/
theorem brooks_reny (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) :
    IsValue (Emat A b c M) ws ∧ 0 ≤ ws ∧
    (ws = 0 ↔ ∃ z, DantzigSol A b c z) ∧
    (ws = 0 → ∀ h, IsColEq (Emat A b c M) h → DantzigSol A b c (fun i => M * h (some i))) ∧
    (0 < ws ↔ ¬ ∃ z, DantzigSol A b c z) ∧
    (0 < ws → ∀ q, IsRowEq (Emat A b c M) q →
      q none = 0 ∧ IsFarkas A b c (q ∘ some) ∧ dvec b c ⬝ᵥ (q ∘ some) = -ws ∧
        IsDMOpt A b c M (q ∘ some) 0 0) := by
  have hval := emat_value A b c hM hopt
  have hw0 : 0 ≤ ws := pm_w_nonneg A b c zb ws hopt.1
  have hiff : ws = 0 ↔ ∃ z, DantzigSol A b c z := by
    constructor
    · intro h0
      obtain ⟨hC, hd, -, hz0⟩ := hopt.1
      refine ⟨zb, fun i => ?_, by rw [← h0]; exact hd, hz0⟩
      have := hC i; simp [h0] at this; exact this
    · rintro ⟨z, hz⟩
      exact ws_zero_of_feasible A b c hM hopt hstrict z hz
  refine ⟨hval, hw0, hiff, ?_, ?_, ?_⟩
  · intro h0 a ⟨v, hv, ha⟩
    have hv' : v = ws := value_unique _ hv hval
    rw [hv', h0] at ha
    have e : (fun i => M * a (some i)) = M • (a ∘ some) := by funext i; simp
    rw [e]
    obtain ⟨hC, hd, -, hz0⟩ := colE_to_PM A b c hM a 0 ha
    refine ⟨fun i => ?_, hd, hz0⟩
    have := hC i; simpa using this
  · constructor
    · intro hpos hf; have := hiff.2 hf; linarith
    · intro hn; rcases hw0.lt_or_eq with h | h
      · exact h
      · exact absurd (hiff.1 h.symm) hn
  · intro hpos q ⟨v, hv, hq⟩
    have hv' : v = ws := value_unique _ hv hval
    rw [hv'] at hq
    obtain ⟨⟨hq0, hqsum⟩, hqE⟩ := hq
    set u := q ∘ some with hu
    set lam := q none with hlam
    have hu0 : 0 ≤ u := fun i => hq0 _
    have hl0 : 0 ≤ lam := hq0 none
    have hcol : ∀ j, ws ≤ M * ((Cmat A)ᵀ *ᵥ u) j - dvec b c ⬝ᵥ u + M * lam * dvec b c j :=
      fun j => by have := hqE (some j); rw [emat_vec_some] at this; exact this
    have hnone : ws ≤ -(dvec b c ⬝ᵥ u) := by
      have := hqE none; rw [emat_vec_none] at this; exact this
    -- complementary slackness against the column strategy built from the optimum
    set pb := fun o => Option.elim o (1 - (∑ i, zb i) / M) (fun i => zb i / M) with hpb
    have hpb_col := PM_to_colE A b c hM zb ws hopt.1
    have hσ : 0 < pb none := by
      simp only [hpb, Option.elim]
      have : (∑ i, zb i) / M < 1 := by rw [div_lt_one hM]; exact hstrict
      linarith
    have hup : q ⬝ᵥ (Emat A b c M *ᵥ pb) ≤ ws := by
      have := dotProduct_le_dotProduct_of_nonneg_left hpb_col.2 hq0
      rw [dot_const, hqsum, mul_one] at this; exact this
    have hlow : ws + pb none * (-(dvec b c ⬝ᵥ u) - ws) ≤ q ⬝ᵥ (Emat A b c M *ᵥ pb) := by
      rw [dotProduct_mulVec]
      have hg : ∀ o, 0 ≤ ((q ᵥ* Emat A b c M) o - ws) * pb o := fun o =>
        mul_nonneg (by linarith [hqE o]) (hpb_col.1.1 o)
      have hsum := Finset.single_le_sum (fun o _ => hg o) (Finset.mem_univ none)
      have e : ∑ o, ((q ᵥ* Emat A b c M) o - ws) * pb o =
          (q ᵥ* Emat A b c M) ⬝ᵥ pb - ws := by
        have hpbs : ∑ i, pb i = 1 := hpb_col.1.2
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpbs, mul_one]
        rfl
      rw [e, emat_vec_none] at hsum
      linarith
    have hd : dvec b c ⬝ᵥ u = -ws := by
      have : pb none * (-(dvec b c ⬝ᵥ u) - ws) ≤ 0 := by linarith
      have : -(dvec b c ⬝ᵥ u) - ws ≤ 0 := by
        by_contra hc; have hc := not_le.mp hc; nlinarith
      linarith
    -- λ = 0 by skew-symmetry
    have hl : lam = 0 := by
      have hvec : (fun _ => ws) ≤ M • ((Cmat A)ᵀ *ᵥ u) - (fun _ => dvec b c ⬝ᵥ u) +
          (M * lam) • dvec b c := fun j => by
        have := hcol j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have h1 := dotProduct_le_dotProduct_of_nonneg_left hvec hu0
      have hq0' : u ⬝ᵥ ((Cmat A)ᵀ *ᵥ u) = 0 := by
        rw [cmat_transpose, neg_mulVec, dotProduct_neg, quad_cmat, neg_zero]
      rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, hq0', dot_const,
        dot_const, dotProduct_comm u (dvec b c), hd, smul_eq_mul, smul_eq_mul] at h1
      have : M * lam * ws ≤ 0 := by nlinarith
      have : lam * (M * ws) ≤ 0 := by nlinarith
      have hMw : 0 < M * ws := mul_pos hM hpos
      have : lam ≤ 0 := by
        by_contra hc; have hc := not_le.mp hc; nlinarith
      linarith
    have hsumu : ∑ i, u i = 1 := by
      rw [sum_option_split] at hqsum; rw [← hlam, hl, zero_add] at hqsum; exact hqsum
    have hCu : 0 ≤ (Cmat A)ᵀ *ᵥ u := fun j => by
      have := hcol j; rw [hl, hd] at this
      simp only [Pi.zero_apply]
      have : 0 ≤ M * ((Cmat A)ᵀ *ᵥ u) j := by linarith
      exact nonneg_of_mul_nonneg_right (by linarith) hM
    refine ⟨hl, ⟨hu0, hCu, by rw [hd]; linarith⟩, hd, ⟨⟨fun j => ?_, by rw [hsumu]; ring,
      hu0, le_rfl, le_rfl⟩, fun u' l' r' h' => ?_⟩⟩
    · simp only [zero_smul, add_zero, Pi.add_apply, Pi.zero_apply]
      have := hCu j; simpa using this
    · have := pm_dm_weak A b c zb ws hopt.1 u' l' r' h'
      rw [hd]; linarith

/-! ## Section 4: the von Stengel game `F_M` -/

lemma fmat_some (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (i : Option (Idx m n)) :
    (Fmat A b c M *ᵥ a) (some i) = (Kmat A b c *ᵥ a) i := by
  simp [Fmat, mulVec, dotProduct]

lemma fmat_none (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) :
    (Fmat A b c M *ᵥ a) none = ∑ i, a (some i) - M * a none := by
  simp [Fmat, mulVec, dotProduct, Fintype.sum_option]; ring

lemma fmat_vec_some (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (q : Option (Option (Idx m n)) → ℝ) (j : Idx m n) :
    (q ᵥ* Fmat A b c M) (some j) =
      ((Cmat A)ᵀ *ᵥ (fun i => q (some (some i)))) j + q (some none) * dvec b c j + q none := by
  simp [Fmat, Kmat, vecMul, dotProduct, Fintype.sum_option, mulVec, transpose_apply, mul_comm]
  ring

lemma fmat_vec_none (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (q : Option (Option (Idx m n)) → ℝ) :
    (q ᵥ* Fmat A b c M) none = -(dvec b c ⬝ᵥ (fun i => q (some (some i)))) - M * q none := by
  simp [Fmat, Kmat, vecMul, dotProduct, Fintype.sum_option, mul_comm]
  ring

/-- Skew-symmetric games: some strategy `a` of `K` satisfies `Ka ≤ 0`. -/
lemma kmat_exists_nonpos (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    ∃ a, IsStrategy a ∧ Kmat A b c *ᵥ a ≤ 0 := by
  obtain ⟨v, ⟨p, hp⟩, ⟨q, hq⟩⟩ := matrix_game_value (Kmat A b c)
  -- `q` as a column strategy guarantees `-v`
  have hcol : ColGuarantees (Kmat A b c) q (-v) := by
    refine ⟨hq.1, fun j => ?_⟩
    have h : (Kmat A b c *ᵥ q) j = -(q ᵥ* Kmat A b c) j := by
      rw [← mulVec_transpose, kmat_transpose, neg_mulVec]; simp
    rw [h]; have := hq.2 j; simp only at this ⊢; linarith
  have hv : v ≤ -v := row_le_col _ hq hcol
  refine ⟨p, hp.1, fun j => ?_⟩
  have := hp.2 j
  simp only [Pi.zero_apply] at this ⊢
  linarith

/-- Duality chain used in Theorems 2 and 3: for `Cz - w𝟙 ≤ d`, `dᵀz ≤ w`, `z ≥ 0` and
`u, λ, ρ ≥ 0` with `Cᵀu + λd + ρ𝟙 ≥ 0`: `-dᵀu ≤ w(𝟙ᵀu + λ) + ρ𝟙ᵀz`. -/
lemma dual_chain (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (z : Idx m n → ℝ) (w : ℝ) (hC : Cmat A *ᵥ z - (fun _ => w) ≤ dvec b c)
    (hd : dvec b c ⬝ᵥ z ≤ w) (hz0 : 0 ≤ z) (u : Idx m n → ℝ) (lam rho : ℝ)
    (hD : 0 ≤ (Cmat A)ᵀ *ᵥ u + lam • dvec b c + (fun _ => rho)) (hu0 : 0 ≤ u)
    (hl : 0 ≤ lam) :
    -(dvec b c ⬝ᵥ u) ≤ w * (∑ i, u i + lam) + rho * ∑ i, z i := by
  have h1 := dotProduct_nonneg_of_nonneg hz0 hD
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, dot_const] at h1
  have h2 : z ⬝ᵥ ((Cmat A)ᵀ *ᵥ u) = u ⬝ᵥ (Cmat A *ᵥ z) := by
    rw [mulVec_transpose, dotProduct_comm z, ← dotProduct_mulVec]
  have h3 := dotProduct_le_dotProduct_of_nonneg_left hC hu0
  rw [dotProduct_sub, dot_const] at h3
  have h4 : lam * (dvec b c ⬝ᵥ z) ≤ lam * w := mul_le_mul_of_nonneg_left hd hl
  rw [dotProduct_comm z (dvec b c)] at h1
  rw [dotProduct_comm u (dvec b c)] at h3
  nlinarith

/-- Skew-symmetry kills `λ`: if `Cᵀu + λd + ρ𝟙 ≥ 0` with `u ≥ 0`, `dᵀu < 0`, `ρ ≤ 0`
... specialised: with `ρ = 0`, `λ dᵀu ≥ 0`. -/
lemma lam_dot_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (u : Idx m n → ℝ) (lam : ℝ) (hD : 0 ≤ (Cmat A)ᵀ *ᵥ u + lam • dvec b c) (hu0 : 0 ≤ u) :
    0 ≤ lam * (dvec b c ⬝ᵥ u) := by
  have h1 := dotProduct_nonneg_of_nonneg hu0 hD
  rw [dotProduct_add, cmat_transpose, neg_mulVec, dotProduct_neg, quad_cmat, dotProduct_smul,
    smul_eq_mul, dotProduct_comm] at h1
  linarith

lemma fmat_row_of_k (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (j : Option (Idx m n)) :
    ((fun r => Option.elim r 0 a) ᵥ* Fmat A b c M) j = -(Kmat A b c *ᵥ a) j := by
  have h1 : ((fun r => Option.elim r 0 a) ᵥ* Fmat A b c M) j = (a ᵥ* Kmat A b c) j := by
    simp [vecMul, dotProduct, Fintype.sum_option, Fmat]
  rw [h1, ← mulVec_transpose, kmat_transpose, neg_mulVec]; rfl

/-- Theorem 3 (i): the value of `F_M` is nonnegative. -/
lemma fmat_value_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    {v : ℝ} (hv : IsValue (Fmat A b c M) v) : 0 ≤ v := by
  obtain ⟨a, ha, hKa⟩ := kmat_exists_nonpos A b c
  obtain ⟨⟨p, hp⟩, -⟩ := hv
  have hrow : RowGuarantees (Fmat A b c M) (fun r => Option.elim r 0 a) 0 := by
    refine ⟨⟨fun r => ?_, ?_⟩, fun j => ?_⟩
    · cases r with
      | none => simp
      | some r => exact ha.1 r
    · simp [Fintype.sum_option, ha.2]
    · rw [fmat_row_of_k]; have := hKa j; simp only [Pi.zero_apply] at this ⊢; linarith
  exact row_le_col _ hrow hp

lemma colF_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (δ : ℝ) :
    ColGuarantees (Fmat A b c M) a δ ↔ IsStrategy a ∧ (Kmat A b c *ᵥ a ≤ fun _ => δ) ∧
      ∑ i, a (some i) - M * a none ≤ δ := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun i => ?_, ?_⟩
    · have := h (some i); rw [fmat_some] at this; exact this
    · have := h none; rw [fmat_none] at this; exact this
  · rintro ⟨hs, hK, hlast⟩
    refine ⟨hs, fun r => ?_⟩
    cases r with
    | none => rw [fmat_none]; exact hlast
    | some i => rw [fmat_some]; exact hK i

/-- Theorem 3 (ii), forward map: a column strategy of `F_M` guaranteeing `0` has `t > 0` and
`p / t` is feasible for `P_M` at `w = 0`. -/
lemma colF_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (a : Option (Idx m n) → ℝ) (ha : ColGuarantees (Fmat A b c M) a 0) :
    0 < a none ∧ PMFeas A b c M (fun i => a (some i) / a none) 0 := by
  rw [colF_iff] at ha
  obtain ⟨⟨ha0, hsum⟩, hK, hlast⟩ := ha
  rw [sum_option_split] at hsum
  have ht : 0 < a none := by
    by_contra h
    have h0 : a none = 0 := le_antisymm (not_lt.mp h) (ha0 none)
    rw [h0] at hsum hlast; linarith
  obtain ⟨hCp, hdp, -⟩ := kmat_compl A b c a ha0 hK
  have hz : (fun i => a (some i) / a none) = (a none)⁻¹ • (a ∘ some) := by
    funext k; simp [div_eq_mul_inv, mul_comm]
  refine ⟨ht, fun i => ?_, ?_, ?_, fun i => div_nonneg (ha0 _) ht.le⟩
  · rw [hz, mulVec_smul]
    have h := hCp i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_zero]
    have hi : 0 < (a none)⁻¹ := inv_pos.mpr ht
    calc (a none)⁻¹ * (Cmat A *ᵥ (a ∘ some)) i ≤ (a none)⁻¹ * (a none * dvec b c i) :=
          mul_le_mul_of_nonneg_left h hi.le
      _ = dvec b c i := by field_simp
  · rw [hz, dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hdp
  · rw [← Finset.sum_div, div_le_iff₀ ht]; linarith

/-- Theorem 3 (ii), backward map: a feasible `(z, 0)` of `P_M` gives the column strategy
`(z, 1) / (1 + 𝟙ᵀz)` of `F_M` guaranteeing `0`. -/
lemma PM_to_colF (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (z : Idx m n → ℝ) (hz : PMFeas A b c M z 0) :
    ColGuarantees (Fmat A b c M)
      (fun o => Option.elim o (1 / (1 + ∑ i, z i)) (fun i => z i / (1 + ∑ i, z i))) 0 := by
  obtain ⟨hC, hd, hS, hz0⟩ := hz
  have hS0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz0 i
  have hk : 0 < 1 + ∑ i, z i := by linarith
  set k := 1 + ∑ i, z i with hkdef
  have heq : (fun o => Option.elim o (1 / k) (fun i => z i / k)) =
      k⁻¹ • (fun o => Option.elim o 1 z : Option (Idx m n) → ℝ) := by
    funext o; cases o <;> simp [div_eq_mul_inv, mul_comm]
  rw [colF_iff]
  refine ⟨⟨fun o => ?_, ?_⟩, fun i => ?_, ?_⟩
  · cases o with
    | none => simp; exact hk.le
    | some i => exact div_nonneg (hz0 i) hk.le
  · rw [sum_option_split]; simp only [Option.elim]
    rw [← Finset.sum_div, ← add_div, div_eq_one_iff_eq hk.ne']
  · rw [heq, mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hk).le
    cases i with
    | none => rw [kmat_none]; exact hd
    | some i =>
      rw [kmat_some]
      have := hC i
      simp only [Pi.sub_apply, sub_zero] at this
      simp only [Option.elim, Function.comp_def]
      have hz' : (fun x => z x) = z := rfl
      rw [hz']; linarith
  · simp only [Option.elim]
    rw [← Finset.sum_div,
      show (∑ i, z i) / k - M * (1 / k) = (∑ i, z i - M) / k by ring]
    exact div_nonpos_iff.mpr (Or.inr ⟨by linarith, hk.le⟩)

/-- Theorem 3 (iii), the key estimate: a row strategy `(u, r, s)` of `F_M` guaranteeing `δ > 0`
has `δ ≤ s`, `dᵀu < 0`, and, against a feasible point `(z̄, w)` of `P_M`,
`(M + 1) δ + (s - δ)(M + w - 𝟙ᵀz̄) ≤ w (1 - δ)`. -/
lemma rowF_key (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (hM : 0 < M) {zb : Idx m n → ℝ} {ws : ℝ} (hz : PMFeas A b c M zb ws)
    (q : Option (Option (Idx m n)) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hq : RowGuarantees (Fmat A b c M) q δ) :
    δ ≤ q none ∧ dvec b c ⬝ᵥ (fun i => q (some (some i))) < 0 ∧
    (M + 1) * δ + (q none - δ) * (M + ws - ∑ i, zb i) ≤ ws * (1 - δ) ∧
    0 ≤ (Cmat A)ᵀ *ᵥ (fun i => q (some (some i))) + q (some none) • dvec b c +
      (fun _ => q none - δ) ∧
    -(dvec b c ⬝ᵥ (fun i => q (some (some i)))) - M * q none ≥ δ ∧
    ∑ i, q (some (some i)) + q (some none) + q none = 1 := by
  obtain ⟨⟨hq0, hqs⟩, hpay⟩ := hq
  set u : Idx m n → ℝ := fun i => q (some (some i)) with hu
  set r := q (some none)
  set s := q none
  have hsum : ∑ i, u i + r + s = 1 := by
    rw [sum_option_split, sum_option_split] at hqs; simp only [hu]; linarith
  have hu0 : 0 ≤ u := fun i => hq0 _
  have hr0 : 0 ≤ r := hq0 _
  have hs0 : 0 ≤ s := hq0 _
  have hlast : δ ≤ -(dvec b c ⬝ᵥ u) - M * s := by
    have := hpay none; rw [fmat_vec_none] at this; exact this
  have hD : 0 ≤ (Cmat A)ᵀ *ᵥ u + r • dvec b c + (fun _ => s - δ) := fun j => by
    have := hpay (some j); rw [fmat_vec_some] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simp only at this; linarith
  have hdu : dvec b c ⬝ᵥ u < 0 := by nlinarith [mul_nonneg hM.le hs0]
  have hsu : 0 < ∑ i, u i := by
    by_contra h
    have h0 : ∑ i, u i = 0 := le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun i _ => hu0 i)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hu0 i)).mp h0
    have : dvec b c ⬝ᵥ u = 0 := by
      simp only [dotProduct]
      exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, mul_zero]
    linarith
  have hsd : δ ≤ s := by
    have h1 := dotProduct_nonneg_of_nonneg hu0 hD
    rw [dotProduct_add, dotProduct_add, cmat_transpose, neg_mulVec, dotProduct_neg, quad_cmat,
      dotProduct_smul, smul_eq_mul, dot_const, dotProduct_comm] at h1
    have h2 : r * (dvec b c ⬝ᵥ u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 hdu.le
    by_contra h
    have h3 : (s - δ) * ∑ i, u i < 0 := mul_neg_of_neg_of_pos (by linarith) hsu
    linarith
  obtain ⟨hC, hd, -, hz0⟩ := hz
  have hch := dual_chain A b c zb ws hC hd hz0 u r (s - δ) hD hu0 hr0
  have hur : ∑ i, u i + r = 1 - s := by linarith
  rw [hur] at hch
  refine ⟨hsd, hdu, ?_, hD, hlast, hsum⟩
  nlinarith [hch, hlast]

lemma dantzig_of_pm0 (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) {M : ℝ}
    (z : Idx m n → ℝ) (hz : PMFeas A b c M z 0) : DantzigSol A b c z := by
  obtain ⟨hC, hd, -, hz0⟩ := hz
  exact ⟨fun i => by have := hC i; simpa using this, hd, hz0⟩

/-- Theorem 3 of the paper (von Stengel's game `F_M`). -/
theorem von_stengel (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (v : ℝ) (hv : IsValue (Fmat A b c M) v) :
    0 ≤ v ∧
    (v = 0 ↔ ∃ z, DantzigSol A b c z) ∧
    (v = 0 →
      (∀ a, ColGuarantees (Fmat A b c M) a v →
        0 < a none ∧ IsPMOpt A b c M (fun i => a (some i) / a none) 0 ∧
        (fun o => Option.elim o (1 / (1 + ∑ i, a (some i) / a none))
          (fun i => a (some i) / a none / (1 + ∑ i, a (some i) / a none))) = a ∧
        IsOptD A b c (fun k => a (some (Sum.inl k)) / a none) ∧
        IsOptP A b c (fun j => a (some (Sum.inr j)) / a none)) ∧
      (∀ z, IsPMOpt A b c M z 0 →
        ColGuarantees (Fmat A b c M)
          (fun o => Option.elim o (1 / (1 + ∑ i, z i)) (fun i => z i / (1 + ∑ i, z i))) v ∧
        (fun i => z i / (1 + ∑ i, z i) / (1 / (1 + ∑ i, z i))) = z)) ∧
    (0 < v ↔ ¬ ∃ z, DantzigSol A b c z) ∧
    (0 < v →
      v = ws / (M + 1 + ws) ∧
      (∀ q, RowGuarantees (Fmat A b c M) q v →
        q (some none) = 0 ∧ q none = v ∧ IsFarkas A b c (fun i => q (some (some i))) ∧
        IsDMOpt A b c M (fun i => q (some (some i)) / (1 - v)) 0 0 ∧
        (fun o => Option.elim o v
          (fun o' => Option.elim o' 0 (fun i => (1 - v) * (q (some (some i)) / (1 - v))))) = q) ∧
      (∀ u lam rho, IsDMOpt A b c M u lam rho → lam = 0 ∧ rho = 0 ∧
        RowGuarantees (Fmat A b c M)
          (fun o => Option.elim o v (fun o' => Option.elim o' 0 (fun i => (1 - v) * u i))) v ∧
        (fun i => (1 - v) * u i / (1 - v)) = u)) := by
  have hv0 := fmat_value_nonneg A b c M hv
  obtain ⟨hEval, hw0, hwiff, -, hwpos, hwrow⟩ := brooks_reny A b c M hM zb ws hopt hstrict
  have hzero : v = 0 ↔ ∃ z, DantzigSol A b c z := by
    constructor
    · rintro rfl
      obtain ⟨p, hp⟩ := hv.1
      exact ⟨_, dantzig_of_pm0 A b c _ (colF_zero A b c p hp).2⟩
    · intro hf
      have hws : ws = 0 := hwiff.mpr hf
      have hz : PMFeas A b c M zb 0 := hws ▸ hopt.1
      obtain ⟨q, hq⟩ := hv.2
      have := row_le_col _ hq (PM_to_colF A b c zb hz)
      linarith
  have hposiff : 0 < v ↔ ¬ ∃ z, DantzigSol A b c z := by
    rw [← hzero]; constructor
    · intro h h'; linarith
    · intro h; exact lt_of_le_of_ne hv0 (Ne.symm h)
  refine ⟨hv0, hzero, fun hv00 => ⟨fun a ha => ?_, fun z hz => ?_⟩, hposiff, fun hvpos => ?_⟩
  · -- zero value, forward map
    rw [hv00] at ha
    obtain ⟨ht, hpm⟩ := colF_zero A b c a ha
    have hsum : a none + ∑ i, a (some i) = 1 := by
      rw [← sum_option_split]; exact ha.1.2
    have hk : 1 + ∑ i, a (some i) / a none = 1 / a none := by
      rw [← Finset.sum_div]; field_simp; linarith
    have hDz := dantzig_of_pm0 A b c _ hpm
    obtain ⟨hD1, hP1, -⟩ := (dantzig_resolution A b c).1 _ hDz
    refine ⟨ht, ⟨hpm, fun z' w' h => pm_w_nonneg A b c z' w' h⟩, ?_, hD1, hP1⟩
    rw [hk]; funext o
    cases o with
    | none => simp
    | some i => simp only [Option.elim]; field_simp
  · -- zero value, backward map
    rw [hv00]
    refine ⟨PM_to_colF A b c z hz.1, ?_⟩
    have hS0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz.1.2.2.2 i
    have hk : (1 + ∑ i, z i) ≠ 0 := by linarith
    funext i; field_simp
  · -- positive value
    have hinf := hposiff.mp hvpos
    have hws : 0 < ws := hwpos.mpr hinf
    have hK : 0 < M + 1 + ws := by linarith
    have hslack : 0 < M + ws - ∑ i, zb i := by linarith
    obtain ⟨qE, hqE⟩ := hEval.2
    obtain ⟨-, hFar0, hdu0, hDM0⟩ := hwrow hws qE ⟨ws, hEval, hqE⟩
    set u0 := qE ∘ some
    obtain ⟨hD0, hs0, hu00, -, -⟩ := hDM0.1
    have hCu0 : 0 ≤ (Cmat A)ᵀ *ᵥ u0 := fun j => by have := hD0 j; simpa using this
    -- upper bound on `v`
    obtain ⟨q1, hq1⟩ := hv.2
    obtain ⟨hsd1, -, hin1, -, -, -⟩ := rowF_key A b c hM hopt.1 q1 hvpos hq1
    have hup : v * (M + 1 + ws) ≤ ws := by nlinarith [mul_nonneg (sub_nonneg.mpr hsd1) hslack.le]
    -- lower bound on `v`
    set δ := ws / (M + 1 + ws) with hδ
    have hδK : δ * (M + 1 + ws) = ws := by rw [hδ]; field_simp
    have hδ0 : 0 ≤ δ := div_nonneg hw0 hK.le
    have hδ1 : δ < 1 := by rw [hδ, div_lt_one hK]; linarith
    have hrowδ : RowGuarantees (Fmat A b c M)
        (fun o => Option.elim o δ (fun o' => Option.elim o' 0 (fun i => (1 - δ) * u0 i))) δ := by
      refine ⟨⟨fun o => ?_, ?_⟩, fun j => ?_⟩
      · rcases o with _ | _ | i
        · exact hδ0
        · exact le_refl _
        · exact mul_nonneg (by linarith) (hu00 i)
      · rw [sum_option_split, sum_option_split]; simp only [Option.elim]
        rw [← Finset.mul_sum]; simp only [add_zero] at hs0; rw [hs0]; ring
      · cases j with
        | some j =>
          rw [fmat_vec_some]; simp only [Option.elim]
          have : (fun i => (1 - δ) * u0 i) = (1 - δ) • u0 := by funext i; simp
          rw [this, mulVec_smul]; simp only [Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
          nlinarith [mul_nonneg (sub_nonneg.mpr hδ1.le) (hCu0 j)]
        | none =>
          rw [fmat_vec_none]; simp only [Option.elim]
          have : (fun i => (1 - δ) * u0 i) = (1 - δ) • u0 := by funext i; simp
          rw [this, dotProduct_smul, smul_eq_mul]
          have hdu0' : dvec b c ⬝ᵥ u0 = -ws := hdu0
          rw [hdu0']; nlinarith
    obtain ⟨p1, hp1⟩ := hv.1
    have hlow : δ ≤ v := row_le_col _ hrowδ hp1
    have hvK : v * (M + 1 + ws) = ws := by
      apply le_antisymm hup
      calc ws = δ * (M + 1 + ws) := hδK.symm
        _ ≤ v * (M + 1 + ws) := mul_le_mul_of_nonneg_right hlow hK.le
    have hveq : v = δ := by
      rw [hδ, eq_div_iff hK.ne']; exact hvK
    have hv1 : v < 1 := hveq ▸ hδ1
    have hv1' : 0 < 1 - v := by linarith
    refine ⟨hveq, fun q hq => ?_, fun u lam rho hu => ?_⟩
    · obtain ⟨hsd, hdu, hin, hD, hlast, hsum⟩ := rowF_key A b c hM hopt.1 q hvpos hq
      have hs : q none = v := by
        have : (q none - v) * (M + ws - ∑ i, zb i) ≤ 0 := by nlinarith
        have h2 : q none - v ≤ 0 := by
          by_contra h; have := mul_pos (not_le.mp h) hslack; linarith
        linarith
      set u : Idx m n → ℝ := fun i => q (some (some i))
      have hD' : 0 ≤ (Cmat A)ᵀ *ᵥ u + q (some none) • dvec b c := fun j => by
        have := hD j; rw [hs, sub_self] at this; simpa using this
      have hlam := lam_dot_nonneg A b c u _ hD' (fun i => hq.1.1 _)
      have hr : q (some none) = 0 := by
        have hr0 : 0 ≤ q (some none) := hq.1.1 _
        by_contra h
        have := mul_neg_of_pos_of_neg (lt_of_le_of_ne hr0 (Ne.symm h)) hdu
        linarith
      have hCu : 0 ≤ (Cmat A)ᵀ *ᵥ u := fun j => by
        have := hD' j; rw [hr] at this; simpa using this
      have hsumu : ∑ i, u i = 1 - v := by rw [hr, hs] at hsum; linarith
      refine ⟨hr, hs, ⟨fun i => hq.1.1 _, hCu, hdu⟩, ⟨⟨?_, ?_, ?_, le_refl _, le_refl _⟩, ?_⟩, ?_⟩
      · have : (fun i => u i / (1 - v)) = (1 - v)⁻¹ • u := by
          funext i; simp [div_eq_mul_inv, mul_comm]
        intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Pi.zero_apply]
        rw [show (fun i => q (some (some i)) / (1 - v)) = (1 - v)⁻¹ • u from this, mulVec_smul]
        exact mul_nonneg (inv_pos.mpr hv1').le (hCu j)
      · rw [← Finset.sum_div, add_zero]
        rw [show ∑ i, q (some (some i)) = ∑ i, u i from rfl, hsumu, div_self hv1'.ne']
      · exact fun i => div_nonneg (hq.1.1 _) hv1'.le
      · intro u' l' r' h'
        have hw := pm_dm_weak A b c zb ws hopt.1 u' l' r' h'
        have : (fun i => q (some (some i)) / (1 - v)) = (1 - v)⁻¹ • u := by
          funext i
          show q (some (some i)) / (1 - v) = (1 - v)⁻¹ * q (some (some i))
          rw [div_eq_inv_mul]
        rw [this, dotProduct_smul, smul_eq_mul, mul_zero, sub_zero]
        rw [hs] at hlast
        have h3 : ws ≤ -(dvec b c ⬝ᵥ u) / (1 - v) := by
          rw [le_div_iff₀ hv1']; nlinarith
        rw [neg_div] at h3
        calc -(dvec b c ⬝ᵥ u') - M * r' ≤ ws := hw
          _ ≤ -((1 - v)⁻¹ * (dvec b c ⬝ᵥ u)) := by rw [inv_mul_eq_div]; linarith
      · funext o
        rcases o with _ | _ | i
        · exact hs.symm
        · exact hr.symm
        · simp only [Option.elim]; field_simp
    · obtain ⟨⟨hDu, hsu, hu0, hl, hr⟩, hmax⟩ := hu
      have hge : ws ≤ -(dvec b c ⬝ᵥ u) - M * rho := by
        have := hmax u0 0 0 hDM0.1; rw [hdu0] at this; linarith
      obtain ⟨hC, hd, -, hz0⟩ := hopt.1
      have hch := dual_chain A b c zb ws hC hd hz0 u lam rho hDu hu0 hl
      rw [hsu, mul_one] at hch
      have hrho : rho = 0 := by
        have : rho * (M - ∑ i, zb i) ≤ 0 := by nlinarith
        have h2 : 0 < M - ∑ i, zb i := by linarith
        by_contra h
        have := mul_pos (lt_of_le_of_ne hr (Ne.symm h)) h2; linarith
      subst hrho
      have hdu : dvec b c ⬝ᵥ u < 0 := by linarith
      have hD' : 0 ≤ (Cmat A)ᵀ *ᵥ u + lam • dvec b c := fun j => by
        have := hDu j; simpa using this
      have hlam := lam_dot_nonneg A b c u lam hD' hu0
      have hl0 : lam = 0 := by
        by_contra h
        have := mul_neg_of_pos_of_neg (lt_of_le_of_ne hl (Ne.symm h)) hdu
        linarith
      subst hl0
      have hCu : 0 ≤ (Cmat A)ᵀ *ᵥ u := fun j => by have := hD' j; simpa using this
      have hsu' : ∑ i, u i = 1 := by linarith
      refine ⟨rfl, rfl, ⟨⟨fun o => ?_, ?_⟩, fun j => ?_⟩, ?_⟩
      · rcases o with _ | _ | i
        · exact hv0
        · exact le_refl _
        · exact mul_nonneg hv1'.le (hu0 i)
      · rw [sum_option_split, sum_option_split]; simp only [Option.elim]
        rw [← Finset.mul_sum, hsu']; ring
      · have hsm : (fun i => (1 - v) * u i) = (1 - v) • u := by funext i; simp
        cases j with
        | some j =>
          rw [fmat_vec_some]; simp only [Option.elim]
          rw [hsm, mulVec_smul]; simp only [Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
          nlinarith [mul_nonneg hv1'.le (hCu j)]
        | none =>
          rw [fmat_vec_none]; simp only [Option.elim]
          rw [hsm, dotProduct_smul, smul_eq_mul]
          nlinarith
      · funext i; field_simp

/-- Remark 1 of the paper: at positive value, every column equilibrium strategy `(p*, t*)` of
`F_M` is tight on the last row, `t* = (1 - v*)/(M + 1)`, `v*/t* = w*`, and `(p*/t*, v*/t*)` is
an optimum of `P̃_M` on the face `𝟙ᵀz - w = M`, which the strict-`M` optimum avoids; moreover
`𝟙ᵀ(p*/t*) = M + w* > M`, so `p*/t*` is not feasible for `P_M`. -/
theorem vs_remark (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (v : ℝ) (hv : IsValue (Fmat A b c M) v) (hvpos : 0 < v)
    (a : Option (Idx m n) → ℝ) (ha : ColGuarantees (Fmat A b c M) a v) :
    ∑ i, a (some i) - M * a none = v ∧ a none = (1 - v) / (M + 1) ∧ v / a none = ws ∧
    IsPMtOpt A b c M (fun i => a (some i) / a none) (v / a none) ∧
    ∑ i, a (some i) / a none - v / a none = M ∧ ∑ i, zb i - ws < M ∧
    ∑ i, a (some i) / a none = M + ws ∧ M < ∑ i, a (some i) / a none ∧
    ∀ w, ¬ PMFeas A b c M (fun i => a (some i) / a none) w := by
  obtain ⟨-, -, -, hposiff, hpos⟩ := von_stengel A b c M hM zb ws hopt hstrict v hv
  obtain ⟨hveq, hrowall, -⟩ := hpos hvpos
  obtain ⟨-, hw0, -, -, hwpos, hwrow⟩ := brooks_reny A b c M hM zb ws hopt hstrict
  have hws : 0 < ws := hwpos.mpr (hposiff.mp hvpos)
  have hK : 0 < M + 1 + ws := by linarith
  have hvK : v * (M + 1 + ws) = ws := by rw [hveq]; field_simp
  have hv1 : v < 1 := by
    rw [hveq, div_lt_one hK]; linarith
  -- complementary slackness on the last row
  obtain ⟨q, hq⟩ := hv.2
  obtain ⟨-, hsq, -, -, -⟩ := hrowall q hq
  obtain ⟨⟨hq0, hqs⟩, hqF⟩ := hq
  obtain ⟨⟨ha0, has⟩, haF⟩ := ha
  have h1 : q ⬝ᵥ (Fmat A b c M *ᵥ a) ≤ v := by
    have := dotProduct_le_dotProduct_of_nonneg_left haF hq0
    rw [dot_const, hqs, mul_one] at this; exact this
  have h2 : v ≤ q ⬝ᵥ (Fmat A b c M *ᵥ a) := by
    have := dotProduct_le_dotProduct_of_nonneg_right hqF ha0
    rw [dotProduct_comm, dot_const, has, mul_one] at this
    rw [dotProduct_mulVec]; exact this
  have hterm : ∀ o ∈ Finset.univ, 0 ≤ q o * (v - (Fmat A b c M *ᵥ a) o) := fun o _ =>
    mul_nonneg (hq0 o) (by have := haF o; simp only at this; linarith)
  have hsum0 : ∑ o, q o * (v - (Fmat A b c M *ᵥ a) o) = 0 := by
    have : ∑ o, q o * (v - (Fmat A b c M *ᵥ a) o) = v * ∑ o, q o - q ⬝ᵥ (Fmat A b c M *ᵥ a) := by
      simp only [mul_sub, Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun o _ => by ring
    rw [this, hqs]; linarith
  have hnone := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 none (Finset.mem_univ _)
  rw [hsq] at hnone
  have htight : (Fmat A b c M *ᵥ a) none = v := by
    have := mul_eq_zero.mp hnone
    rcases this with h | h
    · linarith
    · linarith
  rw [fmat_none] at htight
  rw [sum_option_split] at has
  have ht : a none = (1 - v) / (M + 1) := by
    rw [eq_div_iff (by linarith)]; linarith
  have htpos : 0 < a none := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have hvt : v / a none = ws := by
    rw [ht, div_div_eq_mul_div, div_eq_iff (by linarith)]; linarith
  have hz : (fun i => a (some i) / a none) = (a none)⁻¹ • (a ∘ some) := by
    funext k; simp [div_eq_mul_inv, mul_comm]
  have hsumz : ∑ i, a (some i) / a none = M + ws := by
    rw [← Finset.sum_div, div_eq_iff htpos.ne', ← hvt, add_mul, div_mul_cancel₀ _ htpos.ne']
    linarith
  have hfeas : PMtFeas A b c M (fun i => a (some i) / a none) (v / a none) := by
    refine ⟨fun i => ?_, ?_, ?_, fun i => div_nonneg (ha0 _) htpos.le⟩
    · have h := haF (some (some i))
      rw [fmat_some, kmat_some] at h
      rw [hz, mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only at h
      rw [← div_eq_inv_mul, div_sub_div_same, div_le_iff₀ htpos]; linarith
    · have h := haF (some none)
      rw [fmat_some, kmat_none] at h
      rw [hz, dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right h htpos.le
    · rw [hsumz, hvt]; linarith
  -- optimality on `P̃_M` via a Brooks–Reny row equilibrium
  have hopt' : ∀ z' w', PMtFeas A b c M z' w' → v / a none ≤ w' := by
    rintro z' w' ⟨hC, hd, -, hz0⟩
    obtain ⟨qE, hqE⟩ := (brooks_reny A b c M hM zb ws hopt hstrict).1.2
    obtain ⟨-, -, hdu0, hDM0⟩ := hwrow hws qE ⟨ws, (brooks_reny A b c M hM zb ws hopt hstrict).1,
      hqE⟩
    obtain ⟨hD0, hs0, hu00, -, -⟩ := hDM0.1
    have := dual_chain A b c z' w' hC hd hz0 _ 0 0 hD0 hu00 (le_refl _)
    rw [hdu0, hs0] at this; rw [hvt]; linarith
  refine ⟨by linarith, ht, hvt, ⟨hfeas, hopt'⟩, by rw [hsumz, hvt]; ring, by linarith, hsumz,
    by rw [hsumz]; linarith, fun w hw => ?_⟩
  have := hw.2.2.1; rw [hsumz] at this; linarith

/-! ## Section 5: Dantzig's game and complementarity -/

lemma colEq_iff {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) {v : ℝ}
    (hv : IsValue B v) (a : κ → ℝ) : IsColEq B a ↔ ColGuarantees B a v := by
  constructor
  · rintro ⟨v', hv', h⟩; rwa [value_unique B hv hv']
  · intro h; exact ⟨v, hv, h⟩

lemma rowEq_iff {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) {v : ℝ}
    (hv : IsValue B v) (q : ρ → ℝ) : IsRowEq B q ↔ RowGuarantees B q v := by
  constructor
  · rintro ⟨v', hv', h⟩; rwa [value_unique B hv hv']
  · intro h; exact ⟨v, hv, h⟩

/-- Dantzig's skew-symmetric game has value zero. -/
lemma kmat_value (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    IsValue (Kmat A b c) 0 := by
  obtain ⟨a, ha, hKa⟩ := kmat_exists_nonpos A b c
  refine ⟨⟨a, ha, hKa⟩, ⟨a, ha, fun j => ?_⟩⟩
  have h : (a ᵥ* Kmat A b c) j = -(Kmat A b c *ᵥ a) j := by
    rw [← mulVec_transpose, kmat_transpose, neg_mulVec]; rfl
  rw [h]; have := hKa j; simp only [Pi.zero_apply] at this ⊢; linarith

lemma dantzig_div (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) (ha0 : 0 ≤ a) (ht : 0 < a none)
    (hCp : Cmat A *ᵥ (a ∘ some) ≤ a none • dvec b c) (hdp : dvec b c ⬝ᵥ (a ∘ some) ≤ 0) :
    DantzigSol A b c (fun i => a (some i) / a none) := by
  have hz : (fun i => a (some i) / a none) = (a none)⁻¹ • (a ∘ some) := by
    funext k; simp [div_eq_mul_inv, mul_comm]
  refine ⟨fun i => ?_, ?_, fun i => div_nonneg (ha0 _) ht.le⟩
  · rw [hz, mulVec_smul]
    have h := hCp i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    have hi : 0 < (a none)⁻¹ := inv_pos.mpr ht
    calc (a none)⁻¹ * (Cmat A *ᵥ (a ∘ some)) i ≤ (a none)⁻¹ * (a none * dvec b c i) :=
          mul_le_mul_of_nonneg_left h hi.le
      _ = dvec b c i := by field_simp
  · rw [hz, dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hdp

/-- Section 5 (display before the assumption on `M`): for every column equilibrium strategy
`(p, t)` of Dantzig's game, `t` and the slack `-dᵀp` are complementary; `t > 0` gives a solution
`p / t` of the Dantzig system, and `-dᵀp > 0` gives `t = 0` with `p` a Farkas certificate. -/
theorem dantzig_complementarity (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) (ha : IsColEq (Kmat A b c) a) :
    a none * (-(dvec b c ⬝ᵥ (a ∘ some))) = 0 ∧
    (0 < a none → DantzigSol A b c (fun i => a (some i) / a none)) ∧
    (0 < -(dvec b c ⬝ᵥ (a ∘ some)) → a none = 0 ∧ IsFarkas A b c (a ∘ some)) := by
  rw [colEq_iff _ (kmat_value A b c)] at ha
  obtain ⟨⟨ha0, -⟩, hK⟩ := ha
  obtain ⟨hCp, hdp, hcompl⟩ := kmat_compl A b c a ha0 hK
  refine ⟨by rw [mul_neg, hcompl, neg_zero], fun ht => dantzig_div A b c a ha0 ht hCp hdp,
    fun hpos => ?_⟩
  have ht : a none = 0 := by
    rcases mul_eq_zero.mp hcompl with h | h
    · exact h
    · linarith
  refine ⟨ht, fun i => ha0 _, ?_, by linarith⟩
  intro j
  rw [cmat_transpose, neg_mulVec]
  have := hCp j
  simp only [ht, zero_smul, Pi.zero_apply] at this ⊢
  simp only [Pi.neg_apply]; linarith

/-! ## Section 6: bijections between the equilibrium sets -/

/-- Section 6 (i): with a feasible Dantzig system, the column equilibrium strategies of `E_M` and
`F_M` correspond bijectively through `mapEF` and `mapFE`, and `F_M` and `G_M` have the same
column equilibrium strategies. -/
theorem bijection_feasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (M : ℝ) (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (hB : GoodBound A b c M) (hf : ∃ z, DantzigSol A b c z) :
    (∀ h, IsColEq (Emat A b c M) h →
      IsColEq (Fmat A b c M) (mapEF M h) ∧ mapFE M (mapEF M h) = h) ∧
    (∀ a, IsColEq (Fmat A b c M) a →
      IsColEq (Emat A b c M) (mapFE M a) ∧ mapEF M (mapFE M a) = a) ∧
    (∀ a, IsColEq (Fmat A b c M) a ↔ IsColEq (Gmat A b c M) a) := by
  obtain ⟨hEval, -, hwiff, -⟩ := brooks_reny A b c M hM zb ws hopt hstrict
  have hws : ws = 0 := hwiff.mpr hf
  rw [hws] at hEval
  obtain ⟨v, hv⟩ := matrix_game_value (Fmat A b c M)
  have hv0 : v = 0 := (von_stengel A b c M hM zb ws hopt hstrict v hv).2.1.mpr hf
  rw [hv0] at hv
  have hGval := (zero_game A b c M hM hB).1
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨fun h hh => ?_, fun a ha => ?_, fun a => ?_⟩
  · rw [colEq_iff _ hEval] at hh
    rw [colEq_iff _ hv]
    have hpm := colE_to_PM A b c hM h 0 hh
    have hS0 : 0 ≤ ∑ i, h (some i) := Finset.sum_nonneg fun i _ => hh.1.1 _
    have hk : 0 < 1 + M * ∑ i, h (some i) := by nlinarith
    have hsum : h none + ∑ i, h (some i) = 1 := by rw [← sum_option_split]; exact hh.1.2
    have hmap : mapEF M h = fun o => Option.elim o (1 / (1 + ∑ i, (M • (h ∘ some)) i))
        (fun i => (M • (h ∘ some)) i / (1 + ∑ i, (M • (h ∘ some)) i)) := by
      funext o; cases o <;>
        simp only [mapEF, Option.elim, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
          ← Finset.mul_sum]
    refine ⟨hmap ▸ PM_to_colF A b c _ hpm, ?_⟩
    have hs : ∑ i, M * h (some i) / (1 + M * ∑ i, h (some i)) =
        M * (∑ i, h (some i)) / (1 + M * ∑ i, h (some i)) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    funext o
    cases o with
    | none =>
      simp only [mapFE, mapEF, Option.elim]
      rw [hs]; field_simp; linarith
    | some i =>
      simp only [mapFE, mapEF, Option.elim]; field_simp
  · rw [colEq_iff _ hv] at ha
    rw [colEq_iff _ hEval]
    obtain ⟨ht, hpm⟩ := colF_zero A b c a ha
    have hsum : a none + ∑ i, a (some i) = 1 := by rw [← sum_option_split]; exact ha.1.2
    have hmap : mapFE M a = fun o => Option.elim o
        (1 - (∑ i, a (some i) / a none) / M) (fun i => a (some i) / a none / M) := by
      funext o
      cases o with
      | none =>
        simp only [mapFE, Option.elim]; rw [← Finset.sum_div]; field_simp
      | some i => simp only [mapFE, Option.elim]; field_simp
    refine ⟨hmap ▸ PM_to_colE A b c hM _ 0 hpm, ?_⟩
    have hs : ∑ i, a (some i) / (M * a none) = (∑ i, a (some i)) / (M * a none) := by
      rw [← Finset.sum_div]
    have hk : 1 + M * ((∑ i, a (some i)) / (M * a none)) = 1 / a none := by
      field_simp; linarith
    funext o
    cases o with
    | none =>
      simp only [mapFE, mapEF, Option.elim]
      rw [hs, hk]; field_simp
    | some i =>
      simp only [mapFE, mapEF, Option.elim]
      rw [hs, hk]; field_simp
  · rw [colEq_iff _ hv, colEq_iff _ hGval, colF_iff, colG_iff]
    have hη : 0 < 1 / (M + 1) := by positivity
    constructor
    · rintro ⟨hs, hK, hlast⟩
      obtain ⟨ht, -⟩ := colF_zero A b c a ((colF_iff A b c M a 0).mpr ⟨hs, hK, hlast⟩)
      obtain ⟨-, -, hcompl⟩ := kmat_compl A b c a hs.1 hK
      have hdp : dvec b c ⬝ᵥ (a ∘ some) = 0 := by
        rcases mul_eq_zero.mp hcompl with h | h
        · linarith
        · exact h
      refine ⟨hs, hK, ?_⟩
      rw [hdp]
      have : 1 / (M + 1) * (∑ i, a (some i) - M * a none) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hη.le hlast
      linarith
    · rintro ⟨hs, hK, hlast⟩
      obtain ⟨hCp, hdp, hcompl⟩ := kmat_compl A b c a hs.1 hK
      have hsum : a none + ∑ i, a (some i) = 1 := by rw [← sum_option_split]; exact hs.2
      have ht : 0 < a none := by
        by_contra hneg
        have ht0 : a none = 0 := le_antisymm (not_lt.mp hneg) (hs.1 none)
        apply farkas_excludes A b c (a ∘ some) _ hf
        refine ⟨fun i => hs.1 _, fun j => ?_, ?_⟩
        · rw [cmat_transpose, neg_mulVec]
          have := hCp j
          simp only [ht0, zero_smul, Pi.zero_apply] at this ⊢
          simp only [Pi.neg_apply]; linarith
        · rw [ht0] at hlast hsum
          have : ∑ i, a (some i) = 1 := by linarith
          rw [this] at hlast; linarith
      have hdp0 : dvec b c ⬝ᵥ (a ∘ some) = 0 := by
        rcases mul_eq_zero.mp hcompl with h | h
        · linarith
        · exact h
      refine ⟨hs, hK, ?_⟩
      rw [hdp0] at hlast
      have h2 : 1 / (M + 1) * (∑ i, a (some i) - M * a none) ≤ 0 := by linarith
      by_contra hc
      have := mul_pos hη (by linarith : 0 < ∑ i, a (some i) - M * a none)
      linarith

/-- Section 6 (ii): with an infeasible Dantzig system, the column equilibrium strategies of `G_M`
are the triples `(p, 0, 0)` feasible for `D_M` with objective at least `η = 1/(M+1)`; hence
`w* ≥ η`; the optima of `D_M` (which all have `λ = ρ = 0`) are exactly the `G_M` column
equilibrium strategies on the face `-dᵀp = w*`, and they are exactly the Brooks–Reny row
equilibrium strategies `(u, 0)`. -/
theorem bijection_infeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (M : ℝ) (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (hB : GoodBound A b c M) (hinf : ¬ ∃ z, DantzigSol A b c z) :
    (∀ a, IsColEq (Gmat A b c M) a ↔
      a none = 0 ∧ DMFeas A b c (a ∘ some) 0 0 ∧ 1 / (M + 1) ≤ -(dvec b c ⬝ᵥ (a ∘ some))) ∧
    1 / (M + 1) ≤ ws ∧
    (∀ u, IsDMOpt A b c M u 0 0 ↔
      IsColEq (Gmat A b c M) (fun o => Option.elim o 0 u) ∧ -(dvec b c ⬝ᵥ u) = ws) ∧
    (∀ q, IsRowEq (Emat A b c M) q ↔ q none = 0 ∧ IsDMOpt A b c M (q ∘ some) 0 0) ∧
    (∀ u lam rho, IsDMOpt A b c M u lam rho → lam = 0 ∧ rho = 0) := by
  have hGval := (zero_game A b c M hM hB).1
  obtain ⟨hEval, -, -, -, hwpos, hwrow⟩ := brooks_reny A b c M hM zb ws hopt hstrict
  have hws : 0 < ws := hwpos.mpr hinf
  have hη : 0 < 1 / (M + 1) := by positivity
  have hchar : ∀ a, IsColEq (Gmat A b c M) a ↔
      a none = 0 ∧ DMFeas A b c (a ∘ some) 0 0 ∧ 1 / (M + 1) ≤ -(dvec b c ⬝ᵥ (a ∘ some)) := by
    intro a
    rw [colEq_iff _ hGval, colG_iff]
    constructor
    · rintro ⟨⟨ha0, has⟩, hK, hlast⟩
      obtain ⟨hCp, hdp, -⟩ := kmat_compl A b c a ha0 hK
      have ht : a none = 0 := by
        by_contra h
        exact hinf ⟨_, dantzig_div A b c a ha0 (lt_of_le_of_ne (ha0 none) (Ne.symm h)) hCp hdp⟩
      rw [sum_option_split, ht, zero_add] at has
      refine ⟨ht, ⟨fun j => ?_, by rw [add_zero]; exact has, fun i => ha0 _, le_refl _,
        le_refl _⟩, ?_⟩
      · have := hCp j
        simp only [ht, zero_smul, Pi.zero_apply] at this
        simp only [Pi.add_apply, cmat_transpose, neg_mulVec, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul, zero_mul, add_zero, Pi.zero_apply]
        linarith
      · rw [has, ht] at hlast; linarith
    · rintro ⟨ht, ⟨hD, hs, hu0, -, -⟩, hη'⟩
      have hs' : ∑ i, a (some i) = 1 := by rw [add_zero] at hs; exact hs
      refine ⟨⟨fun o => ?_, ?_⟩, fun o => ?_, ?_⟩
      · cases o with
        | none => rw [ht]; rfl
        | some i => exact hu0 i
      · rw [sum_option_split, ht, hs']; ring
      · cases o with
        | none => rw [kmat_none]; simp only [Pi.zero_apply]; linarith
        | some i =>
          rw [kmat_some, ht, mul_zero, sub_zero]
          have := hD i
          simp only [Pi.add_apply, cmat_transpose, neg_mulVec, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul, zero_mul, add_zero, Pi.zero_apply] at this
          simp only [Pi.zero_apply]; linarith
      · rw [ht, hs']; linarith
  -- a Brooks–Reny row equilibrium
  obtain ⟨qE, hqE⟩ := hEval.2
  obtain ⟨-, -, hdu0, hDM0⟩ := hwrow hws qE ⟨ws, hEval, hqE⟩
  have hopt_val : ∀ u, IsDMOpt A b c M u 0 0 → -(dvec b c ⬝ᵥ u) = ws := by
    intro u hu
    have h1 := pm_dm_weak A b c zb ws hopt.1 u 0 0 hu.1
    have h2 := hu.2 _ 0 0 hDM0.1
    rw [hdu0] at h2; linarith
  have hDMiff : ∀ u, IsDMOpt A b c M u 0 0 ↔
      IsColEq (Gmat A b c M) (fun o => Option.elim o 0 u) ∧ -(dvec b c ⬝ᵥ u) = ws := by
    intro u
    constructor
    · intro hu
      have hval := hopt_val u hu
      refine ⟨(hchar _).mpr ⟨rfl, hu.1, ?_⟩, hval⟩
      have hle : 1 / (M + 1) ≤ ws := by
        obtain ⟨a, ha⟩ := hGval.1
        obtain ⟨-, hDa, hηa⟩ := (hchar a).mp ⟨0, hGval, ha⟩
        have := pm_dm_weak A b c zb ws hopt.1 _ 0 0 hDa
        linarith
      show 1 / (M + 1) ≤ -(dvec b c ⬝ᵥ u); linarith
    · rintro ⟨hcol, hval⟩
      obtain ⟨-, hD, -⟩ := (hchar _).mp hcol
      refine ⟨hD, fun u' l' r' h' => ?_⟩
      have := pm_dm_weak A b c zb ws hopt.1 u' l' r' h'
      show _ ≤ -(dvec b c ⬝ᵥ u) - M * 0; linarith
  have hηw : 1 / (M + 1) ≤ ws := by
    obtain ⟨a, ha⟩ := hGval.1
    obtain ⟨-, hDa, hηa⟩ := (hchar a).mp ⟨0, hGval, ha⟩
    have := pm_dm_weak A b c zb ws hopt.1 _ 0 0 hDa
    linarith
  refine ⟨hchar, hηw, hDMiff, fun q => ?_, fun u lam rho hu => ?_⟩
  · constructor
    · intro hq
      obtain ⟨h1, -, -, h4⟩ := hwrow hws q hq
      exact ⟨h1, h4⟩
    · rintro ⟨hq0, hDM⟩
      rw [rowEq_iff _ hEval]
      obtain ⟨hD, hs, hu0, -, -⟩ := hDM.1
      have hval := hopt_val _ hDM
      refine ⟨⟨fun o => ?_, ?_⟩, fun o => ?_⟩
      · cases o with
        | none => rw [hq0]; rfl
        | some i => exact hu0 i
      · rw [sum_option_split, hq0, zero_add]; rw [add_zero] at hs; exact hs
      · cases o with
        | none => rw [emat_vec_none]; simp only; linarith
        | some j =>
          rw [emat_vec_some, hq0]
          have := hD j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero,
            Pi.zero_apply] at this
          simp only [mul_zero, zero_mul, add_zero]
          nlinarith [mul_nonneg hM.le this]
  · obtain ⟨v, hv⟩ := matrix_game_value (Fmat A b c M)
    obtain ⟨-, -, -, hposiff, hpos⟩ := von_stengel A b c M hM zb ws hopt hstrict v hv
    obtain ⟨-, -, h3⟩ := hpos (hposiff.mpr hinf)
    obtain ⟨h1, h2, -⟩ := h3 u lam rho hu
    exact ⟨h1, h2⟩

/-- Section 6 example: `A = (0)`, `b = -1`, `c = 0`, any `M ≥ 1`. The `P_M` optimum is `(0, 1)`
and the assumption on `M` for `G_M` holds. The `G_M` column equilibrium strategies form the
segment `t = 0`, `p₁ + p₂ = 1`, `p₁ ≥ η`, while the `D_M` optima and the Brooks–Reny row
equilibrium strategies are its endpoint `p₁ = 1`; the face is proper. -/
theorem face_proper_example (M : ℝ) (hM : 1 ≤ M) :
    IsPMOpt (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M 0 1 ∧
    GoodBound (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M ∧
    (∀ a, IsColEq (Gmat (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M) a ↔
      a none = 0 ∧ 0 ≤ a (some (Sum.inr 0)) ∧
      a (some (Sum.inl 0)) + a (some (Sum.inr 0)) = 1 ∧ 1 / (M + 1) ≤ a (some (Sum.inl 0))) ∧
    (∀ u, IsDMOpt (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M u 0 0 ↔
      u (Sum.inl 0) = 1 ∧ u (Sum.inr 0) = 0) ∧
    (∀ q, IsRowEq (Emat (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => -1) 0 M) q ↔
      q none = 0 ∧ q (some (Sum.inl 0)) = 1 ∧ q (some (Sum.inr 0)) = 0) := by
  set A : Matrix (Fin 1) (Fin 1) ℝ := 0
  set b : Fin 1 → ℝ := fun _ => -1
  set c : Fin 1 → ℝ := 0
  have hM0 : 0 < M := by linarith
  have hC : Cmat A = 0 := by
    ext (i | i) (j | j) <;> simp [Cmat, A]
  have hd : ∀ z : Idx 1 1 → ℝ, dvec b c ⬝ᵥ z = -z (Sum.inl 0) := by
    intro z; simp [dvec, dotProduct, Fintype.sum_sum_type, b, c]
  have hsum : ∀ z : Idx 1 1 → ℝ, ∑ i, z i = z (Sum.inl 0) + z (Sum.inr 0) := by
    intro z; simp [Fintype.sum_sum_type]
  have hdl : dvec b c (Sum.inl 0) = -1 := rfl
  have hinf : ¬ ∃ z, DantzigSol A b c z := by
    rintro ⟨z, hz, -, -⟩
    have := hz (Sum.inl 0)
    rw [hC, zero_mulVec, hdl] at this
    simp at this; linarith
  have hopt : IsPMOpt A b c M 0 1 := by
    refine ⟨⟨fun i => ?_, ?_, ?_, le_refl _⟩, fun z' w' h => ?_⟩
    · rw [hC, zero_mulVec]
      rcases i with i | i <;> simp [dvec, b, c]
    · rw [hd]; simp
    · simp; linarith
    · have := h.1 (Sum.inl 0)
      rw [hC, zero_mulVec, hdl] at this
      simp at this; linarith
  have hB : GoodBound A b c M := by
    refine ⟨fun h => absurd h hinf, fun _ => ⟨fun i => if i = Sum.inl 0 then 1 else 0, ?_, ?_, ?_⟩⟩
    · refine ⟨fun i => ?_, ?_, ?_⟩
      · simp only [Pi.zero_apply]; split_ifs <;> norm_num
      · rw [hC]; simp
      · rw [hd]; simp
    · rw [hd]; simp
    · rw [hsum]; simp; linarith
  have hstrict : ∑ i, (0 : Idx 1 1 → ℝ) i < M := by simp; linarith
  obtain ⟨hchar, -, hDMiff, hBR, -⟩ :=
    bijection_infeasible A b c M hM0 0 1 hopt hstrict hB hinf
  have hDM : ∀ u : Idx 1 1 → ℝ, DMFeas A b c u 0 0 ↔
      0 ≤ u (Sum.inl 0) ∧ 0 ≤ u (Sum.inr 0) ∧ u (Sum.inl 0) + u (Sum.inr 0) = 1 := by
    intro u
    constructor
    · rintro ⟨-, hs, hu0, -, -⟩
      rw [add_zero, hsum] at hs
      exact ⟨hu0 _, hu0 _, hs⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun j => ?_, by rw [add_zero, hsum]; exact h3, fun i => ?_, le_refl _, le_refl _⟩
      · rw [hC]; simp
      · rcases i with i | i <;> fin_cases i <;> assumption
  have hDMopt : ∀ u, IsDMOpt A b c M u 0 0 ↔ u (Sum.inl 0) = 1 ∧ u (Sum.inr 0) = 0 := by
    intro u
    rw [hDMiff, hchar]
    change ((0 : ℝ) = 0 ∧ DMFeas A b c u 0 0 ∧ 1 / (M + 1) ≤ -(dvec b c ⬝ᵥ u)) ∧
      -(dvec b c ⬝ᵥ u) = 1 ↔ _
    rw [hd, hDM]
    constructor
    · rintro ⟨⟨-, ⟨-, -, h3⟩, -⟩, hv⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨rfl, ⟨by rw [h1]; norm_num, by rw [h2], by rw [h1, h2]; norm_num⟩, ?_⟩,
        by rw [h1]; norm_num⟩
      rw [h1, neg_neg, div_le_one (by linarith)]; linarith
  refine ⟨hopt, hB, fun a => ?_, hDMopt, fun q => ?_⟩
  · rw [hchar, hDM, hd]
    simp only [Function.comp_apply, neg_neg]
    constructor
    · rintro ⟨h0, ⟨-, h2, h3⟩, h4⟩; exact ⟨h0, h2, h3, h4⟩
    · rintro ⟨h0, h2, h3, h4⟩
      have hη : 0 ≤ 1 / (M + 1) := by positivity
      exact ⟨h0, ⟨by linarith, h2, h3⟩, h4⟩
  · rw [hBR, hDMopt]; rfl

/-! ## Section 7.3: the Cook reduction, per-stage facts -/

/-- Section 7.3: an unresolved column equilibrium `(p, t)` of Dantzig's game (`t = dᵀp = 0`),
written `p = (k, h)`, satisfies `k, h ≥ 0`, `Aᵀk ≥ 0`, `Ah ≤ 0`, `bᵀk = cᵀh`, `(k, h) ≠ 0`; a
positive common value makes `h` a certificate of dual infeasibility, a negative one makes `k` a
certificate of primal infeasibility. -/
theorem cook_unresolved (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (a : Option (Idx m n) → ℝ) (ha : IsColEq (Kmat A b c) a) (ht : a none = 0)
    (hd : dvec b c ⬝ᵥ (a ∘ some) = 0) :
    0 ≤ (fun i => a (some (Sum.inl i))) ∧ 0 ≤ (fun j => a (some (Sum.inr j))) ∧
    0 ≤ Aᵀ *ᵥ (fun i => a (some (Sum.inl i))) ∧ A *ᵥ (fun j => a (some (Sum.inr j))) ≤ 0 ∧
    b ⬝ᵥ (fun i => a (some (Sum.inl i))) = c ⬝ᵥ (fun j => a (some (Sum.inr j))) ∧
    ((fun i => a (some (Sum.inl i))) ≠ 0 ∨ (fun j => a (some (Sum.inr j))) ≠ 0) ∧
    (0 < b ⬝ᵥ (fun i => a (some (Sum.inl i))) → ¬ ∃ y, DFeas A c y) ∧
    (b ⬝ᵥ (fun i => a (some (Sum.inl i))) < 0 → ¬ ∃ x, PFeas A b x) := by
  rw [colEq_iff _ (kmat_value A b c)] at ha
  obtain ⟨⟨ha0, has⟩, hK⟩ := ha
  set k : Fin m → ℝ := fun i => a (some (Sum.inl i))
  set h : Fin n → ℝ := fun j => a (some (Sum.inr j))
  have hk0 : 0 ≤ k := fun i => ha0 _
  have hh0 : 0 ≤ h := fun j => ha0 _
  have hAh : A *ᵥ h ≤ 0 := fun i => by
    have := hK (some (Sum.inl i))
    rw [kmat_some, ht, mul_zero, sub_zero, cmat_inl] at this; exact this
  have hAk : 0 ≤ Aᵀ *ᵥ k := fun j => by
    have := hK (some (Sum.inr j))
    rw [kmat_some, ht, mul_zero, sub_zero, cmat_inr,
      show (a ∘ some) ∘ Sum.inl = k from rfl] at this
    simp only [Pi.zero_apply] at this ⊢; linarith
  have hbc : b ⬝ᵥ k = c ⬝ᵥ h := by
    rw [dvec_dot, show (a ∘ some) ∘ Sum.inl = k from rfl,
      show (a ∘ some) ∘ Sum.inr = h from rfl] at hd
    linarith
  have hne : k ≠ 0 ∨ h ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    rw [sum_option_split, ht, zero_add, Fintype.sum_sum_type] at has
    have h1 : ∑ i, a (some (Sum.inl i)) = 0 := by
      simp only [show (fun i => a (some (Sum.inl i))) = k from rfl] at has ⊢
      rw [hc.1]; simp
    have h2 : ∑ j, a (some (Sum.inr j)) = 0 := by
      rw [show (fun j => a (some (Sum.inr j))) = h from rfl, hc.2]; simp
    linarith
  refine ⟨hk0, hh0, hAk, hAh, hbc, hne, fun hpos => ?_, fun hneg => ?_⟩
  · rintro ⟨y, hy⟩
    have h1 : c ⬝ᵥ h ≤ (Aᵀ *ᵥ y) ⬝ᵥ h := dotProduct_le_dotProduct_of_nonneg_right hy.1 hh0
    have h2 : (Aᵀ *ᵥ y) ⬝ᵥ h = y ⬝ᵥ (A *ᵥ h) := by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]; exact dotProduct_comm _ _
    have h3 : y ⬝ᵥ (A *ᵥ h) ≤ y ⬝ᵥ 0 := dotProduct_le_dotProduct_of_nonneg_left hAh hy.2
    simp at h3; linarith
  · rintro ⟨x, hx⟩
    have h1 : 0 ≤ (Aᵀ *ᵥ k) ⬝ᵥ x := dotProduct_nonneg_of_nonneg hAk hx.2
    have h2 : (Aᵀ *ᵥ k) ⬝ᵥ x = k ⬝ᵥ (A *ᵥ x) := by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]; exact dotProduct_comm _ _
    have h3 : k ⬝ᵥ (A *ᵥ x) ≤ k ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx.1 hk0
    rw [dotProduct_comm k b] at h3; linarith

/-- Section 7.3: the directions `H = (h, -Ah)` and `R = (Aᵀk, k)` have disjoint supports, since
`Hᵀ R = 0` and both are nonnegative. -/
theorem cook_supports_disjoint (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin m → ℝ) (h : Fin n → ℝ)
    (hk : 0 ≤ k) (hh : 0 ≤ h) (hAk : 0 ≤ Aᵀ *ᵥ k) (hAh : A *ᵥ h ≤ 0) :
    (∀ j, h j * (Aᵀ *ᵥ k) j = 0) ∧ (∀ i, -(A *ᵥ h) i * k i = 0) := by
  have hS1 : 0 ≤ ∑ j, h j * (Aᵀ *ᵥ k) j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hh j) (hAk j)
  have hS2 : 0 ≤ ∑ i, -(A *ᵥ h) i * k i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by have := hAh i; simp at this ⊢; linarith) (hk i)
  have heq : ∑ j, h j * (Aᵀ *ᵥ k) j = ∑ i, (A *ᵥ h) i * k i := by
    have : h ⬝ᵥ (Aᵀ *ᵥ k) = (A *ᵥ h) ⬝ᵥ k := by
      rw [mulVec_transpose, dotProduct_comm h, ← dotProduct_mulVec, dotProduct_comm]
    simpa [dotProduct] using this
  have hsum : ∑ j, h j * (Aᵀ *ᵥ k) j + ∑ i, -(A *ᵥ h) i * k i = 0 := by
    rw [heq, ← Finset.sum_add_distrib]; simp
  have z1 : ∑ j, h j * (Aᵀ *ᵥ k) j = 0 := by linarith
  have z2 : ∑ i, -(A *ᵥ h) i * k i = 0 := by linarith
  refine ⟨fun j => ?_, fun i => ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hh j) (hAk j))).mp z1 j
      (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg
      (by have := hAh i; simp at this ⊢; linarith) (hk i))).mp z2 i (Finset.mem_univ _)

/-- The shift step: for `H ≥ 0` and `X` nonnegative off the support of `H`, the step
`θ = max({0} ∪ {-Xᵢ/Hᵢ : Hᵢ > 0})` makes `X + θH ≥ 0`. -/
lemma shift_nonneg {ι : Type*} [Fintype ι] (X H : ι → ℝ) (hH : 0 ≤ H)
    (hX : ∀ i, H i = 0 → 0 ≤ X i) :
    0 ≤ max 0 (⨆ i, if 0 < H i then -X i / H i else 0) ∧
    0 ≤ X + max 0 (⨆ i, if 0 < H i then -X i / H i else 0) • H := by
  set f : ι → ℝ := fun i => if 0 < H i then -X i / H i else 0
  set θ := max 0 (⨆ i, f i)
  refine ⟨le_max_left _ _, fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hHi : 0 ≤ H i := hH i
  rcases hHi.lt_or_eq with hpos | hzero
  · have h1 : f i ≤ ⨆ i, f i := le_ciSup (Set.finite_range f).bddAbove i
    have h2 : -X i / H i ≤ θ := by
      have : f i = -X i / H i := if_pos hpos
      rw [← this]; exact h1.trans (le_max_right _ _)
    rw [div_le_iff₀ hpos] at h2; linarith
  · rw [← hzero, mul_zero, add_zero]; exact hX i hzero.symm

/-- Section 7.3, primal shift: with `h ≥ 0`, `Ah ≤ 0`, `cᵀh = 0`, a point `x` whose slack form
`X = (x, b - Ax)` is nonnegative off the support of `H = (h, -Ah)` is lifted by
`X ← X + θH` to a feasible point of `(P)` with the same objective. -/
theorem cook_shift_primal (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (h : Fin n → ℝ) (hh : 0 ≤ h) (hAh : A *ᵥ h ≤ 0) (hch : c ⬝ᵥ h = 0) (x : Fin n → ℝ)
    (hx : ∀ j, h j = 0 → 0 ≤ x j) (hs : ∀ i, (A *ᵥ h) i = 0 → 0 ≤ (b - A *ᵥ x) i) :
    PFeas A b (x + max 0 (⨆ i, if 0 < Sum.elim h (-(A *ᵥ h)) i then
        -Sum.elim x (b - A *ᵥ x) i / Sum.elim h (-(A *ᵥ h)) i else 0) • h) ∧
    c ⬝ᵥ (x + max 0 (⨆ i, if 0 < Sum.elim h (-(A *ᵥ h)) i then
        -Sum.elim x (b - A *ᵥ x) i / Sum.elim h (-(A *ᵥ h)) i else 0) • h) = c ⬝ᵥ x := by
  have hH : 0 ≤ Sum.elim h (-(A *ᵥ h)) := by
    rintro (j | i)
    · exact hh j
    · have := hAh i; simp at this ⊢; linarith
  have hX : ∀ i, Sum.elim h (-(A *ᵥ h)) i = 0 → 0 ≤ Sum.elim x (b - A *ᵥ x) i := by
    rintro (j | i) hi
    · exact hx j hi
    · simp at hi; exact hs i hi
  obtain ⟨-, hpos⟩ := shift_nonneg _ _ hH hX
  set θ := max 0 (⨆ i, if 0 < Sum.elim h (-(A *ᵥ h)) i then
    -Sum.elim x (b - A *ᵥ x) i / Sum.elim h (-(A *ᵥ h)) i else 0)
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩
  · have := hpos (Sum.inr i)
    simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply,
      smul_eq_mul, Pi.zero_apply] at this
    rw [mulVec_add, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · have := hpos (Sum.inl j)
    simpa using this
  · rw [dotProduct_add, dotProduct_smul, hch, smul_zero, add_zero]

/-- Section 7.3, dual shift: with `k ≥ 0`, `Aᵀk ≥ 0`, `bᵀk = 0`, a point `y` whose dual slack
form `Y = (Aᵀy - c, y)` is nonnegative off the support of `R = (Aᵀk, k)` is lifted by
`y ← y + φk` to a feasible point of `(D)` with the same objective. -/
theorem cook_shift_dual (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (k : Fin m → ℝ) (hk : 0 ≤ k) (hAk : 0 ≤ Aᵀ *ᵥ k) (hbk : b ⬝ᵥ k = 0) (y : Fin m → ℝ)
    (hy : ∀ i, k i = 0 → 0 ≤ y i) (hs : ∀ j, (Aᵀ *ᵥ k) j = 0 → 0 ≤ (Aᵀ *ᵥ y - c) j) :
    DFeas A c (y + max 0 (⨆ i, if 0 < Sum.elim (Aᵀ *ᵥ k) k i then
        -Sum.elim (Aᵀ *ᵥ y - c) y i / Sum.elim (Aᵀ *ᵥ k) k i else 0) • k) ∧
    b ⬝ᵥ (y + max 0 (⨆ i, if 0 < Sum.elim (Aᵀ *ᵥ k) k i then
        -Sum.elim (Aᵀ *ᵥ y - c) y i / Sum.elim (Aᵀ *ᵥ k) k i else 0) • k) = b ⬝ᵥ y := by
  have hR : 0 ≤ Sum.elim (Aᵀ *ᵥ k) k := by
    rintro (j | i)
    · exact hAk j
    · exact hk i
  have hY : ∀ i, Sum.elim (Aᵀ *ᵥ k) k i = 0 → 0 ≤ Sum.elim (Aᵀ *ᵥ y - c) y i := by
    rintro (j | i) hi
    · exact hs j hi
    · exact hy i hi
  obtain ⟨-, hpos⟩ := shift_nonneg _ _ hR hY
  refine ⟨⟨fun j => ?_, fun i => ?_⟩, ?_⟩
  · have := hpos (Sum.inl j)
    simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Pi.sub_apply, smul_eq_mul,
      Pi.zero_apply] at this
    rw [mulVec_add, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · have := hpos (Sum.inr i)
    simpa using this
  · rw [dotProduct_add, dotProduct_smul, hbk, smul_zero, add_zero]

end AdlerVonStengel2026.Lib

/-! ## Tucker's theorem for skew-symmetric matrices

The code in this section is reused from the accepted Prove2Me submission 5c5178e5 (user "max",
2026-12-04) to `AdlerVonStengel2026.tucker_skew`, under Apache 2.0. Changes: wrapped in a
namespace, `solution` renamed `tucker_main`, and unused `simp` arguments removed. -/

namespace AdlerVonStengel2026.TuckerLib

open Matrix

/-- Farkas' lemma for finitely many generators, by induction on their number. -/
theorem tucker_farkas_fin {ρ : Type*} [Fintype ρ] :
    ∀ (n : ℕ) (f : Fin n → ρ → ℝ) (b : ρ → ℝ),
      (∃ c : Fin n → ℝ, 0 ≤ c ∧ b = ∑ j, c j • f j) ∨
        ∃ y : ρ → ℝ, (∀ j, 0 ≤ f j ⬝ᵥ y) ∧ b ⬝ᵥ y < 0 := by
  intro n
  induction n with
  | zero =>
    intro f b
    by_cases hb : b = 0
    · left; exact ⟨0, le_rfl, by simp [hb]⟩
    · right
      refine ⟨-b, fun j => j.elim0, ?_⟩
      have : 0 < b ⬝ᵥ b := by
        rcases Function.ne_iff.mp hb with ⟨r, hr⟩
        unfold dotProduct
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg (b i))
          ⟨r, Finset.mem_univ _, mul_self_pos.mpr hr⟩
      simpa [dotProduct_neg] using this
  | succ n ih =>
    intro f b
    set a := f 0
    set g : Fin n → ρ → ℝ := fun j => f j.succ
    rcases ih g b with ⟨c, hc, hb⟩ | ⟨y, hy, hby⟩
    · left
      refine ⟨Fin.cons 0 c, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simpa using hc j
      · rw [Fin.sum_univ_succ]; simp [hb, g]
    by_cases hay : 0 ≤ a ⬝ᵥ y
    · right
      refine ⟨y, fun j => Fin.cases hay (fun j => hy j) j, hby⟩
    rw [not_le] at hay
    have hay0 : a ⬝ᵥ y ≠ 0 := hay.ne
    set proj : (ρ → ℝ) → ρ → ℝ := fun v => v - ((v ⬝ᵥ y) / (a ⬝ᵥ y)) • a with hproj
    rcases ih (fun j => proj (g j)) (proj b) with ⟨c, hc, hb'⟩ | ⟨y', hy', hby'⟩
    · left
      set T := ∑ j, c j * (g j ⬝ᵥ y)
      have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (hy j))
      refine ⟨Fin.cons ((b ⬝ᵥ y - T) / (a ⬝ᵥ y)) c, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero, Pi.zero_apply]
          exact (div_pos_of_neg_of_neg (by linarith) hay).le
        · simpa using hc j
      · funext r
        have h := congrFun hb' r
        simp only [hproj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply]
        have e1 : ∑ j, c j * (g j r - g j ⬝ᵥ y / (a ⬝ᵥ y) * a r)
            = ∑ j, c j * g j r - T / (a ⬝ᵥ y) * a r := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
        rw [e1] at h
        have : (b ⬝ᵥ y - T) / (a ⬝ᵥ y) * a r = b ⬝ᵥ y / (a ⬝ᵥ y) * a r - T / (a ⬝ᵥ y) * a r := by
          ring
        rw [this]
        simp only [g] at h ⊢
        linarith
    · right
      refine ⟨y' - ((a ⬝ᵥ y') / (a ⬝ᵥ y)) • y, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          field_simp
          simp [a]
        · have := hy' j
          simp only [hproj, sub_dotProduct, smul_dotProduct, smul_eq_mul] at this
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          have e : f j.succ ⬝ᵥ y' - a ⬝ᵥ y' / (a ⬝ᵥ y) * (f j.succ ⬝ᵥ y)
              = g j ⬝ᵥ y' - g j ⬝ᵥ y / (a ⬝ᵥ y) * (a ⬝ᵥ y') := by
            simp only [g]; ring
          rw [e]; exact this
      · simp only [hproj, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hby'
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have e : b ⬝ᵥ y' - a ⬝ᵥ y' / (a ⬝ᵥ y) * (b ⬝ᵥ y)
            = b ⬝ᵥ y' - b ⬝ᵥ y / (a ⬝ᵥ y) * (a ⬝ᵥ y') := by ring
        rw [e]; exact hby'

/-- Farkas' lemma for generators indexed by any finite type. -/
theorem tucker_farkas {ρ κ : Type*} [Fintype ρ] [Fintype κ] (f : κ → ρ → ℝ) (b : ρ → ℝ) :
    (∃ c : κ → ℝ, 0 ≤ c ∧ b = ∑ j, c j • f j) ∨
      ∃ y : ρ → ℝ, (∀ j, 0 ≤ f j ⬝ᵥ y) ∧ b ⬝ᵥ y < 0 := by
  classical
  set e := Fintype.equivFin κ
  rcases tucker_farkas_fin _ (f ∘ e.symm) b with ⟨c, hc, hb⟩ | ⟨y, hy, hby⟩
  · left
    refine ⟨c ∘ e, fun j => hc (e j), ?_⟩
    rw [hb, ← e.symm.sum_comp]
    simp
  · right
    exact ⟨y, fun j => by simpa using hy (e j), hby⟩

theorem tucker_main {ι : Type*} [Fintype ι] [Nonempty ι] (K : Matrix ι ι ℝ) (hK : Kᵀ = -K) :
    ∃ a : ι → ℝ, AdlerVonStengel2026.IsStrategy a ∧ K *ᵥ a ≤ 0 ∧ ∀ i, 0 < a i - (K *ᵥ a) i := by
  classical
  have hT : ∀ y : ι → ℝ, ∀ j, ∑ r, K r j * y r = -(K *ᵥ y) j := by
    intro y j
    have h := congrFun (congrArg (· *ᵥ y) hK) j
    simp only [neg_mulVec, Pi.neg_apply] at h
    rw [← h]
    simp [mulVec, dotProduct, transpose_apply]
  have key : ∀ i, ∃ x : ι → ℝ, 0 ≤ x ∧ K *ᵥ x ≤ 0 ∧ 0 < x i - (K *ᵥ x) i := by
    intro i
    rcases tucker_farkas (fun o : ι ⊕ ι => Sum.elim (fun j r => K r j) (fun q => Pi.single q 1) o)
      (fun r => -K r i) with ⟨c, hc, hb⟩ | ⟨y, hy, hby⟩
    · have hr : ∀ r, -K r i = (K *ᵥ (c ∘ Sum.inl)) r + c (Sum.inr r) := by
        intro r
        have := congrFun hb r
        simp only [Finset.sum_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero] at this
        rw [this]
        simp [mulVec, dotProduct, mul_comm]
      have hx : ∀ r, (K *ᵥ (Pi.single i 1 + c ∘ Sum.inl)) r = -c (Sum.inr r) := by
        intro r
        rw [mulVec_add, Pi.add_apply]
        have := hr r
        simp
        linarith
      refine ⟨Pi.single i 1 + c ∘ Sum.inl, ?_, ?_, ?_⟩
      · intro r
        have := hc (Sum.inl r)
        simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply] at this ⊢
        have : (0 : ℝ) ≤ Pi.single (M := fun _ => ℝ) i 1 r := by
          by_cases h : r = i <;> simp [h]
        linarith
      · intro r
        rw [hx r]
        simpa using hc (Sum.inr r)
      · rw [hx i]
        have h1 := hc (Sum.inl i)
        have h2 := hc (Sum.inr i)
        simp only [Pi.zero_apply] at h1 h2
        simp
        linarith
    · refine ⟨y, fun r => ?_, fun j => ?_, ?_⟩
      · simpa [dotProduct, Pi.single_apply] using hy (Sum.inr r)
      · have := hy (Sum.inl j)
        simp only [Sum.elim_inl, dotProduct] at this
        rw [hT] at this
        simp only [Pi.zero_apply]
        linarith
      · have : ∑ r, -K r i * y r < 0 := by simpa [dotProduct] using hby
        simp only [neg_mul, Finset.sum_neg_distrib, hT, neg_neg] at this
        have h0 : 0 ≤ y i := by simpa [dotProduct, Pi.single_apply] using hy (Sum.inr i)
        linarith
  choose x hx0 hxK hxi using key
  set s : ι → ℝ := ∑ i, x i
  have hs0 : 0 ≤ s := fun j => by
    simp only [s, Finset.sum_apply]; exact Finset.sum_nonneg (fun i _ => hx0 i j)
  have hsK : ∀ j, (K *ᵥ s) j = ∑ i, (K *ᵥ x i) j := by
    intro j; simp [s, mulVec_sum, Finset.sum_apply]
  have hsK0 : K *ᵥ s ≤ 0 := fun j => by
    rw [hsK]; exact Finset.sum_nonpos (fun i _ => hxK i j)
  have hsj : ∀ j, 0 < s j - (K *ᵥ s) j := by
    intro j
    rw [hsK]
    simp only [s, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine lt_of_lt_of_le (hxi j) ?_
    exact Finset.single_le_sum (f := fun i => x i j - (K *ᵥ x i) j)
      (fun i _ => by have := hx0 i j; have := hxK i j; simp only [Pi.zero_apply] at *; linarith)
      (Finset.mem_univ j)
  have hS : 0 < ∑ j, s j := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    by_contra hneg
    have h0 : ∑ j, s j = 0 := le_antisymm (not_lt.mp hneg) (Finset.sum_nonneg (fun i _ => hs0 i))
    have hz : s = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hs0 i)).mp h0 i (Finset.mem_univ i)
    have := hsj j
    rw [hz] at this
    simp at this
  refine ⟨(∑ j, s j)⁻¹ • s, ⟨fun j => ?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simpa using mul_nonneg (inv_nonneg.mpr hS.le) (hs0 j)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · rw [mulVec_smul]
    simpa using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hS.le) (hsK0 j)
  · rw [mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    exact mul_pos (inv_pos.mpr hS) (hsj j)
end AdlerVonStengel2026.TuckerLib

/-! ## Remark 2: complete strict complementarity -/

namespace AdlerVonStengel2026.SC

open Matrix AdlerVonStengel2026.Lib

variable {m n : ℕ}

lemma ghat_inl (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (r : Option (Idx m n)) :
    (Ghat A b c M *ᵥ a) (Sum.inl r) = (Kmat A b c *ᵥ a) r := by
  simp [Ghat, mulVec, dotProduct]

lemma ghat_inr (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (a : Option (Idx m n) → ℝ) (r : Option (Idx m n)) :
    (Ghat A b c M *ᵥ a) (Sum.inr r) =
      (Kmat A b c *ᵥ a) r - a r + 1 / (M + 1) * ∑ j, a j := by
  simp [Ghat, mulVec, dotProduct, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [mul_add, Finset.mul_sum]

lemma kmat_skew_dot (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (u v : Option (Idx m n) → ℝ) :
    u ⬝ᵥ (Kmat A b c *ᵥ v) = -(v ⬝ᵥ (Kmat A b c *ᵥ u)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, kmat_transpose, neg_mulVec, neg_dotProduct,
    dotProduct_comm]

lemma terms_zero {ι : Type*} [Fintype ι] (u w : ι → ℝ) (hu : 0 ≤ u) (hw : w ≤ 0)
    (h : u ⬝ᵥ w = 0) (i : ι) : u i * w i = 0 := by
  have hle : ∀ j ∈ Finset.univ, u j * w j ≤ 0 :=
    fun j _ => mul_nonpos_of_nonneg_of_nonpos (hu j) (hw j)
  exact (Finset.sum_eq_zero_iff_of_nonpos hle).1 h i (Finset.mem_univ i)

lemma dot_nonpos {ι : Type*} [Fintype ι] (u w : ι → ℝ) (hu : 0 ≤ u) (hw : w ≤ 0) :
    u ⬝ᵥ w ≤ 0 :=
  Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hu j) (hw j)

lemma col_props (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (a : Option (Idx m n) → ℝ) (ha : ColGuarantees (Ghat A b c M) a 0) :
    Kmat A b c *ᵥ a ≤ 0 ∧ (fun _ => 1 / (M + 1)) ≤ a - Kmat A b c *ᵥ a ∧
      (∀ o, (0 < a o ∧ (Kmat A b c *ᵥ a) o = 0) ∨ (a o = 0 ∧ (Kmat A b c *ᵥ a) o < 0)) := by
  obtain ⟨hs, hG⟩ := ha
  have hK : Kmat A b c *ᵥ a ≤ 0 := fun r => by
    have := hG (Sum.inl r)
    rwa [ghat_inl] at this
  have hη : (fun _ => 1 / (M + 1)) ≤ a - Kmat A b c *ᵥ a := fun r => by
    have := hG (Sum.inr r)
    rw [ghat_inr, hs.2] at this
    simp only [Pi.sub_apply]
    linarith
  have hpos : 0 < 1 / (M + 1) := by positivity
  have hself : a ⬝ᵥ (Kmat A b c *ᵥ a) = 0 := by
    have := kmat_skew_dot A b c a a
    linarith
  refine ⟨hK, hη, fun o => ?_⟩
  have h0 := terms_zero a _ hs.1 hK hself o
  rcases (show (0 : ℝ) ≤ a o from hs.1 o).lt_or_eq with h | h
  · left
    refine ⟨h, ?_⟩
    rcases mul_eq_zero.1 h0 with h' | h'
    · linarith
    · exact h'
  · right
    refine ⟨h.symm, ?_⟩
    have := hη o
    simp only [Pi.sub_apply] at this
    rw [← h] at this
    linarith

end AdlerVonStengel2026.SC

open AdlerVonStengel2026 AdlerVonStengel2026.Lib AdlerVonStengel2026.SC Matrix in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M, M₀ ≤ M →
      IsValue (Ghat A b c M) 0 ∧
      ∀ a, IsColEq (Ghat A b c M) a →
        Kmat A b c *ᵥ a ≤ 0 ∧ (fun _ => 1 / (M + 1)) ≤ a - Kmat A b c *ᵥ a ∧
        (∀ o, (0 < a o ∧ (Kmat A b c *ᵥ a) o = 0) ∨ (a o = 0 ∧ (Kmat A b c *ᵥ a) o < 0)) ∧
        ((∃ x, PFeas A b x) → (∃ y, DFeas A c y) →
          0 < a none ∧
          IsOptD A b c (fun i => a (some (Sum.inl i)) / a none) ∧
          IsOptP A b c (fun j => a (some (Sum.inr j)) / a none) ∧
          (∀ i, 0 < a (some (Sum.inl i)) / a none +
            (b - A *ᵥ (fun j => a (some (Sum.inr j)) / a none)) i) ∧
          (∀ j, 0 < a (some (Sum.inr j)) / a none +
            (Aᵀ *ᵥ (fun i => a (some (Sum.inl i)) / a none) - c) j)) ∧
        ((¬ ∃ z, DantzigSol A b c z) →
          a none = 0 ∧ IsFarkas A b c (a ∘ some) ∧
          ∀ q, IsFarkas A b c q → ∀ i, 0 < q i → 0 < a (some i)) := by
  obtain ⟨a0, hs0, hK0, hstr0⟩ :=
    AdlerVonStengel2026.TuckerLib.tucker_main (Kmat A b c) (kmat_transpose A b c)
  obtain ⟨o0, -, ho0⟩ := Finset.exists_min_image Finset.univ
    (fun o => a0 o - (Kmat A b c *ᵥ a0) o) Finset.univ_nonempty
  set ε := a0 o0 - (Kmat A b c *ᵥ a0) o0 with hεdef
  have hε : 0 < ε := hstr0 o0
  refine ⟨1 / ε, by positivity, fun M hM => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hηε : 1 / (M + 1) ≤ ε := by
    rw [div_le_iff₀ hε] at hM
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hval : IsValue (Ghat A b c M) 0 := by
    refine ⟨⟨a0, hs0, fun r => ?_⟩, ⟨fun r => Sum.elim a0 0 r, ⟨fun r => ?_, ?_⟩, fun j => ?_⟩⟩
    · cases r with
      | inl r => rw [ghat_inl]; exact hK0 r
      | inr r =>
        rw [ghat_inr, hs0.2]
        have := ho0 r (Finset.mem_univ _)
        linarith
    · cases r with
      | inl r => exact hs0.1 r
      | inr r => simp
    · simp [Fintype.sum_sum_type, hs0.2]
    · have h1 : ((fun r => Sum.elim a0 0 r) ᵥ* Ghat A b c M) j = (a0 ᵥ* Kmat A b c) j := by
        simp [vecMul, dotProduct, Fintype.sum_sum_type, Ghat]
      have h2 : (a0 ᵥ* Kmat A b c) j = -(Kmat A b c *ᵥ a0) j := by
        rw [← mulVec_transpose, kmat_transpose, neg_mulVec]; rfl
      rw [h1, h2]
      have := hK0 j
      simp only [Pi.zero_apply] at this ⊢
      linarith
  refine ⟨hval, fun a ha => ?_⟩
  have hcol : ColGuarantees (Ghat A b c M) a 0 := (colEq_iff _ hval a).1 ha
  obtain ⟨hK, hη, hcomp⟩ := col_props A b c M hMpos a hcol
  have ha0 : 0 ≤ a := hcol.1.1
  have hpos : 0 < 1 / (M + 1) := by positivity
  obtain ⟨hCp, hdp, -⟩ := kmat_compl A b c a ha0 hK
  have farkas_of_t0 : a none = 0 → IsFarkas A b c (a ∘ some) := by
    intro ht
    refine ⟨fun i => ha0 (some i), ?_, ?_⟩
    · rw [cmat_transpose, neg_mulVec]
      intro i
      have := hCp i
      simp only [ht, zero_smul, Pi.zero_apply, Pi.neg_apply] at this ⊢
      linarith
    · have := hη none
      simp only [Pi.sub_apply, kmat_none, ht] at this
      linarith
  refine ⟨hK, hη, hcomp, ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    have ht : 0 < a none := by
      rcases (show (0 : ℝ) ≤ a none from ha0 none).lt_or_eq with h | h
      · exact h
      · exfalso
        rcases ((dantzig_resolution A b c).2 _ (farkas_of_t0 h.symm)).2.2.2.2 with
          ⟨-, hP⟩ | ⟨-, hD⟩
        · exact hP ⟨x, hx⟩
        · exact hD ⟨y, hy⟩
    obtain ⟨hD, hP, -⟩ := (dantzig_resolution A b c).1 _ (dantzig_div A b c a ha0 ht hCp hdp)
    have hvx : (fun j => a (some (Sum.inr j)) / a none) =
        (a none)⁻¹ • ((a ∘ some) ∘ Sum.inr) := by
      ext j; simp [div_eq_inv_mul]
    have hvy : (fun i => a (some (Sum.inl i)) / a none) =
        (a none)⁻¹ • ((a ∘ some) ∘ Sum.inl) := by
      ext i; simp [div_eq_inv_mul]
    refine ⟨ht, hD, hP, fun i => ?_, fun j => ?_⟩
    · have h1 := hη (some (Sum.inl i))
      simp only [Pi.sub_apply, kmat_some, cmat_inl, dvec, Sum.elim_inl] at h1
      rw [hvx, mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have key : a (some (Sum.inl i)) / a none +
          (b i - (a none)⁻¹ * (A *ᵥ ((a ∘ some) ∘ Sum.inr)) i) =
          (a (some (Sum.inl i)) - ((A *ᵥ ((a ∘ some) ∘ Sum.inr)) i - b i * a none)) / a none := by
        field_simp
        ring
      rw [key]
      exact div_pos (by linarith) ht
    · have h1 := hη (some (Sum.inr j))
      simp only [Pi.sub_apply, kmat_some, cmat_inr, dvec, Sum.elim_inr, Pi.neg_apply] at h1
      rw [hvy, mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have key : a (some (Sum.inr j)) / a none +
          ((a none)⁻¹ * (Aᵀ *ᵥ ((a ∘ some) ∘ Sum.inl)) j - c j) =
          (a (some (Sum.inr j)) - (-(Aᵀ *ᵥ ((a ∘ some) ∘ Sum.inl)) j - -c j * a none)) /
            a none := by
        field_simp
        ring
      rw [key]
      exact div_pos (by linarith) ht
  · intro hnd
    have ht : a none = 0 := by
      rcases (show (0 : ℝ) ≤ a none from ha0 none).lt_or_eq with h | h
      · exact absurd ⟨_, dantzig_div A b c a ha0 h hCp hdp⟩ hnd
      · exact h.symm
    refine ⟨ht, farkas_of_t0 ht, fun q hq i hqi => ?_⟩
    set qh : Option (Idx m n) → ℝ := fun o => Option.elim o 0 q with hqhdef
    have hqh0 : 0 ≤ qh := fun o => by
      cases o with
      | none => simp [qh]
      | some o => exact hq.1 o
    have hqs : qh ∘ some = q := rfl
    have hKq : Kmat A b c *ᵥ qh ≤ 0 := fun o => by
      cases o with
      | none =>
        rw [kmat_none, hqs]
        exact hq.2.2.le
      | some o =>
        rw [kmat_some, hqs]
        have h2 := hq.2.1 o
        rw [cmat_transpose, neg_mulVec] at h2
        simp only [Pi.zero_apply, Pi.neg_apply] at h2 ⊢
        simp [qh]
        linarith
    have h1 := dot_nonpos a _ ha0 hKq
    have h2 := dot_nonpos qh _ hqh0 hK
    have h3 := kmat_skew_dot A b c qh a
    have hz : qh ⬝ᵥ (Kmat A b c *ᵥ a) = 0 := by linarith
    have h4 := terms_zero qh _ hqh0 hK hz (some i)
    have hKi : (Kmat A b c *ᵥ a) (some i) = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h (ne_of_gt hqi)
      · exact h
    rcases hcomp (some i) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd hKi (ne_of_lt h)
