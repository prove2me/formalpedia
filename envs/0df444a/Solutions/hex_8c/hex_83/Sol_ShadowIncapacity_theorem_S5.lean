-- Prove2me | solution 1 for ShadowIncapacity.theorem_S5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:05:14.10577+00:00
-- url     : https://prove2.me/submissions/d4bbd12d-d216-4066-9209-a47e37262af6

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace S4Aux

variable {A B E R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

/-! ### Linear maps -/

/-- The linear map underlying a complex-linear superoperator. -/
def toLin (Φ : SOp A B) (h : IsCLinear Φ) : Op A →ₗ[ℂ] Op B where
  toFun := Φ
  map_add' := h.1
  map_smul' := h.2

lemma map_zero' (Φ : SOp A B) (h : IsCLinear Φ) : Φ 0 = 0 := map_zero (toLin Φ h)

lemma lin_expand (Φ : SOp A B) (h : IsCLinear Φ) (X : Op A) :
    Φ X = ∑ a, ∑ a', X a a' • Φ (Matrix.single a a' 1) := by
  have hX : X = ∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  calc Φ X = toLin Φ h X := rfl
    _ = toLin Φ h (∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ))) := by rw [← hX]
    _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [map_smul]; rfl

/-! ### Blocks -/

/-- The block `X_{st}` of an operator on `R × A`. -/
def blk {A' B' : Type} (X : Matrix (R × A') (R × B') ℂ) (s t : R) : Matrix A' B' ℂ :=
  Matrix.of fun a b => X (s, a) (t, b)

lemma blk_ampR (Φ : SOp A B) (X : Op (R × A)) (s t : R) :
    blk (ampR Φ X) s t = Φ (blk X s t) := by
  ext a b; rfl

lemma blk_mul {A' B' C' : Type} [Fintype B'] (X : Matrix (R × A') (R × B') ℂ)
    (Y : Matrix (R × B') (R × C') ℂ) (s t : R) :
    blk (X * Y) s t = ∑ u, blk X s u * blk Y u t := by
  ext a c
  simp [blk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma blk_conjTranspose {A' : Type} (X : Matrix (R × A') (R × A') ℂ) (s t : R) :
    blk Xᴴ s t = (blk X t s)ᴴ := by
  ext a b; simp [blk, Matrix.conjTranspose_apply]

lemma trace_blk {A' : Type} [Fintype A'] (X : Matrix (R × A') (R × A') ℂ) :
    X.trace = ∑ s, (blk X s s).trace := by
  simp [Matrix.trace, blk, Fintype.sum_prod_type]

/-- `Tr(Z† W Z)` in blocks. -/
lemma trace_sandwich (Z W : Op (R × B)) :
    (Zᴴ * W * Z).trace = ∑ c, ∑ s, ∑ t, ((blk Z s c)ᴴ * blk W s t * blk Z t c).trace := by
  rw [trace_blk]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [blk_mul]
  simp_rw [blk_mul, blk_conjTranspose, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_comm]

/-! ### Reference amplification -/

lemma ampR_apply (Φ : SOp A B) (X : Op (R × A)) (x y : R × B) :
    ampR Φ X x y = Φ (blk X x.1 y.1) x.2 y.2 := rfl

lemma ampR_lin (Φ : SOp A B) (h : IsCLinear Φ) : IsCLinear (ampR (R := R) Φ) := by
  refine ⟨fun X Y => ?_, fun c X => ?_⟩
  · ext x y
    have : blk (X + Y) x.1 y.1 = blk X x.1 y.1 + blk Y x.1 y.1 := by ext a a'; rfl
    rw [Matrix.add_apply, ampR_apply, ampR_apply, ampR_apply, this, h.1]; rfl
  · ext x y
    have : blk (c • X) x.1 y.1 = c • blk X x.1 y.1 := by ext a a'; rfl
    rw [Matrix.smul_apply, ampR_apply, ampR_apply, this, h.2]; rfl

lemma ampR_zero (Φ : SOp A B) (h : IsCLinear Φ) : ampR (R := R) Φ 0 = 0 :=
  map_zero' _ (ampR_lin Φ h)

lemma ampR_adj (J : SOp B E) (hJ : IsAdjPres J) (Z : Op (R × B)) :
    ampR J Zᴴ = (ampR J Z)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, ampR_apply, ampR_apply, blk_conjTranspose, hJ,
    Matrix.conjTranspose_apply]

lemma ampR_comp (Φ : SOp B E) (Ψ : SOp A B) (X : Op (R × A)) :
    ampR Φ (ampR Ψ X) = ampR (fun Y => Φ (Ψ Y)) X := by
  ext x y; rfl

/-! ### Hilbert–Schmidt adjoints -/

lemma hsAdj_lin (Φ : SOp A B) : IsCLinear (hsAdj Φ) := by
  refine ⟨fun X Y => ?_, fun c X => ?_⟩
  · ext a a'
    simp only [hsAdj, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  · ext a a'
    simp only [hsAdj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    ring

lemma sum4_comm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

lemma trace_conj_mul {m n : Type} [Fintype m] [Fintype n] (V W : Matrix m n ℂ) :
    (Vᴴ * W).trace = ∑ k, ∑ i, star (V k i) * W k i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- The defining property of the Hilbert–Schmidt adjoint. -/
lemma hs_identity (Φ : SOp A B) (h : IsCLinear Φ) (V : Op A) (Y : Op B) :
    (Vᴴ * hsAdj Φ Y).trace = ((Φ V)ᴴ * Y).trace := by
  rw [trace_conj_mul, trace_conj_mul, lin_expand Φ h V]
  simp only [hsAdj, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [sum4_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))))
  ring

lemma blk_single {A' : Type} [DecidableEq A'] (s t : R) (a a' : A') (u v : R) :
    blk (Matrix.single (s, a) (t, a') (1 : ℂ)) u v =
      if u = s ∧ v = t then Matrix.single a a' 1 else 0 := by
  ext b b'
  simp only [blk, Matrix.of_apply, Matrix.single_apply, Prod.mk.injEq]
  by_cases h1 : u = s <;> by_cases h2 : v = t
  · subst h1; subst h2; simp [Matrix.single_apply]
  · rw [if_neg (fun h => h2 h.2.1.symm), if_neg (fun h => h2 h.2)]; rfl
  · rw [if_neg (fun h => h1 h.1.1.symm), if_neg (fun h => h1 h.1)]; rfl
  · rw [if_neg (fun h => h1 h.1.1.symm), if_neg (fun h => h1 h.1)]; rfl

lemma hsAdj_ampR (J : SOp B E) (hJ : IsCLinear J) (Z : Op (R × E)) :
    hsAdj (ampR (R := R) J) Z = ampR (hsAdj J) Z := by
  ext p q
  obtain ⟨s, a⟩ := p
  obtain ⟨t, a'⟩ := q
  rw [ampR_apply]
  simp only [hsAdj, Matrix.of_apply]
  have hterm : ∀ (x y : R × E), star (ampR J (Matrix.single (s, a) (t, a') 1) x y) * Z x y =
      if x.1 = s ∧ y.1 = t then star (J (Matrix.single a a' 1) x.2 y.2) * Z x y else 0 := by
    intro x y
    rw [ampR_apply, blk_single]
    split_ifs with h
    · rfl
    · rw [map_zero' J hJ]; simp
  simp_rw [hterm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl (fun b' _ => ?_)
      simp [blk]
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro b' _
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ t) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro b' _
    simp [hu]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The first moments agree: `Tr(M_R(ρ) J_R(Y)) = Tr(N_R(ρ) Y)` for Hermitian `Y`. -/
lemma mean_eq (N : SOp A B) (M : SOp A E) (J : SOp B E) (hJlin : IsCLinear J)
    (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X) (ρ : Op (R × A))
    (Y : Op (R × B)) (hY : Y.IsHermitian) :
    (ampR M ρ * ampR J Y).trace = (ampR N ρ * Y).trace := by
  have h1 := hs_identity (ampR (R := R) J) (ampR_lin J hJlin) Y (ampR M ρ)
  rw [hsAdj_ampR J hJlin, ampR_comp] at h1
  have hN : (fun X => hsAdj J (M X)) = N := funext hJ
  have hY' : Yᴴ = Y := hY.eq
  rw [hN, ← ampR_adj J hJadj, hY'] at h1
  rw [Matrix.trace_mul_comm (ampR M ρ), Matrix.trace_mul_comm (ampR N ρ), h1]

/-! ### Doubling the reference -/

/-- The selection isometry onto the `i`-th copy of the reference. -/
def sel {A' : Type} [DecidableEq A'] (i : Fin 2) : Matrix (R × A') ((Fin 2 × R) × A') ℂ :=
  Matrix.of fun x q => if q.1.1 = i ∧ q.1.2 = x.1 ∧ q.2 = x.2 then 1 else 0

lemma sel_mul {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) :
    sel (R := R) (A' := A') i * (sel (R := R) (A' := A') j)ᴴ = if i = j then 1 else 0 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [sel, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((i, x.1), x.2)]
  · by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg, if_pos rfl]
        · simp [Matrix.one_apply_ne hxy]
        · rintro ⟨-, h1, h2⟩; exact hxy (Prod.ext h1 h2)
    · rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg (fun h => hij h.1), if_neg hij]; simp
  · intro q _ hq
    rw [if_neg]; · simp
    rintro ⟨h1, h2, h3⟩
    exact hq (Prod.ext (Prod.ext h1 h2) h3)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `X` placed in the `(i, j)` block of the doubled reference. -/
def emb {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    Op ((Fin 2 × R) × A') := (sel (R := R) (A' := A') i)ᴴ * X * sel (R := R) (A' := A') j

lemma emb_apply {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A'))
    (p q : (Fin 2 × R) × A') :
    emb i j X p q = if p.1.1 = i ∧ q.1.1 = j then X (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  unfold emb
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, sel, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (q.1.2, q.2)]
  · rw [Finset.sum_eq_single (p.1.2, p.2)]
    · by_cases h1 : p.1.1 = i <;> by_cases h2 : q.1.1 = j <;> simp [h1, h2]
    · intro x _ hx
      rw [if_neg]; · simp
      rintro ⟨-, h2, h3⟩; exact hx (Prod.ext h2.symm h3.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    rw [if_neg]; · simp
    rintro ⟨-, h2, h3⟩; exact hy (Prod.ext h2.symm h3.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma emb_mul {A' : Type} [Fintype A'] [DecidableEq A'] (i j k l : Fin 2) (X Y : Op (R × A')) :
    emb i j X * emb k l Y = if j = k then emb i l (X * Y) else 0 := by
  unfold emb
  have : (sel (R := R) (A' := A') i)ᴴ * X * sel (R := R) (A' := A') j *
      ((sel (R := R) (A' := A') k)ᴴ * Y * sel (R := R) (A' := A') l) =
      (sel (R := R) (A' := A') i)ᴴ * X * (sel (R := R) (A' := A') j * (sel (R := R) (A' := A') k)ᴴ) *
        Y * sel (R := R) (A' := A') l := by
    simp only [Matrix.mul_assoc]
  rw [this, sel_mul]
  split_ifs <;> simp [Matrix.mul_assoc]

lemma emb_trace {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    (emb i j X).trace = if j = i then X.trace else 0 := by
  unfold emb
  rw [Matrix.trace_mul_cycle, sel_mul]
  split_ifs <;> simp

lemma emb_conjTranspose {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    (emb i j X)ᴴ = emb j i Xᴴ := by
  unfold emb
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma ampR_emb (Φ : SOp A B) (hΦ : IsCLinear Φ) (i j : Fin 2) (X : Op (R × A)) :
    ampR Φ (emb i j X) = emb i j (ampR Φ X) := by
  ext p q
  rw [ampR_apply, emb_apply]
  have : blk (emb i j X) p.1 q.1 = if p.1.1 = i ∧ q.1.1 = j then blk X p.1.2 q.1.2 else 0 := by
    ext a a'
    simp only [blk, Matrix.of_apply, emb_apply]
    split_ifs <;> rfl
  rw [this]
  split_ifs
  · rfl
  · rw [map_zero' Φ hΦ]; rfl

/-! ### Transport of the variance condition between references -/

lemma trace_submatrix_equiv {m n : Type} [Fintype m] [Fintype n] (X : Matrix n n ℂ) (e : m ≃ n) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => X i i)

lemma variance_submatrix {m n : Type} [Fintype m] [Fintype n] (θ Y : Matrix n n ℂ) (e : m ≃ n) :
    variance (θ.submatrix e e) (Y.submatrix e e) = variance θ Y := by
  unfold variance
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, trace_submatrix_equiv]

lemma ampR_submatrix (Φ : SOp A B) {R' : Type} (e : R' ≃ R) (X : Op (R × A)) :
    ampR Φ (X.submatrix (Equiv.prodCongr e (Equiv.refl A)) (Equiv.prodCongr e (Equiv.refl A))) =
      (ampR Φ X).submatrix (Equiv.prodCongr e (Equiv.refl B)) (Equiv.prodCongr e (Equiv.refl B)) := by
  ext x y; rfl

lemma var_transport (N : SOp A B) (M : SOp A E) (J : SOp B E)
    (hvar : ∀ (r : ℕ) (ρ : Op (Fin r × A)) (Y : Op (Fin r × B)), IsDensity ρ → Y.IsHermitian →
      variance (ampR M ρ) (ampR J Y) ≤ variance (ampR N ρ) Y)
    (ρ : Op (R × A)) (Y : Op (R × B)) (hρ : IsDensity ρ) (hY : Y.IsHermitian) :
    variance (ampR M ρ) (ampR J Y) ≤ variance (ampR N ρ) Y := by
  set e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm with he
  have h := hvar (Fintype.card R)
    (ρ.submatrix (Equiv.prodCongr e (Equiv.refl A)) (Equiv.prodCongr e (Equiv.refl A)))
    (Y.submatrix (Equiv.prodCongr e (Equiv.refl B)) (Equiv.prodCongr e (Equiv.refl B)))
    ⟨hρ.1.submatrix _, by rw [trace_submatrix_equiv]; exact hρ.2⟩ (hY.submatrix _)
  rw [ampR_submatrix, ampR_submatrix, ampR_submatrix, variance_submatrix, variance_submatrix] at h
  exact h

/-! ### The quadratic form of the outer defect -/

lemma herm_of_nonneg {n : Type} [Fintype n] [DecidableEq n] (A' : Matrix n n ℂ)
    (h : ∀ x, 0 ≤ star x ⬝ᵥ (A' *ᵥ x)) : A'.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have key : inner ℂ (A'.toEuclideanLin v) v = star (star (WithLp.ofLp v) ⬝ᵥ (A' *ᵥ WithLp.ofLp v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, dotProduct, star_sum, star_mul', WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.star_apply, star_star]
  have hre : (star (WithLp.ofLp v) ⬝ᵥ (A' *ᵥ WithLp.ofLp v)).im = 0 := by
    have := (Complex.le_def.mp (h (WithLp.ofLp v))).2
    simpa using this.symm
  rw [key]
  set z := star (WithLp.ofLp v) ⬝ᵥ (A' *ᵥ WithLp.ofLp v)
  have hz : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.mpr hre
  have : star z = z := hz
  rw [this, hz]

/-- The operator `V_s` attached to a vector on `R × (B × B)`. -/
def vmat (v : R × (B × B) → ℂ) (s : R) : Op B := Matrix.of fun j k => v (s, (j, k))

lemma KF (N : SOp A B) (M : SOp A E) (J : SOp B E) (hJlin : IsCLinear J) (X : Op (R × A))
    (v : R × (B × B) → ℂ) :
    star v ⬝ᵥ (ampR (outerDefect N M J) X *ᵥ v) =
      ∑ s, ∑ t, (((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace -
        ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace) := by
  have hDlin : ∀ τ : Op A, IsCLinear (fun Y : Op B => N τ * Y - hsAdj J (M τ * J Y)) := by
    intro τ
    refine ⟨fun X Y => ?_, fun c X => ?_⟩
    · simp only [Matrix.mul_add, hJlin.1, (hsAdj_lin J).1]; abel
    · simp only [Matrix.mul_smul, hJlin.2, (hsAdj_lin J).2, smul_sub]
  have hrow : ∀ (τ : Op A) (t : R) (j k : B),
      ∑ q2 : B × B, outerDefect N M J τ (j, k) q2 * v (t, q2) =
        (N τ * vmat v t - hsAdj J (M τ * J (vmat v t))) j k := by
    intro τ t j k
    rw [lin_expand _ (hDlin τ) (vmat v t)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [outerDefect, Matrix.of_apply, vmat]
    ring
  have hmv : ∀ (s : R) (j k : B), (ampR (outerDefect N M J) X *ᵥ v) (s, (j, k)) =
      ∑ t, (N (blk X s t) * vmat v t - hsAdj J (M (blk X s t) * J (vmat v t))) j k := by
    intro s j k
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← hrow (blk X s t) t j k]
    rfl
  have htr : ∀ s t, ((vmat v s)ᴴ * (N (blk X s t) * vmat v t -
      hsAdj J (M (blk X s t) * J (vmat v t)))).trace =
      ((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace -
        ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace := by
    intro s t
    rw [Matrix.mul_sub, Matrix.trace_sub, hs_identity J hJlin, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [← htr]
  simp only [trace_conj_mul]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [hmv, Finset.mul_sum]
  calc _ = ∑ j : B, ∑ t : R, ∑ k : B, star v (s, j, k) *
        (N (blk X s t) * vmat v t - hsAdj J (M (blk X s t) * J (vmat v t))) j k :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ t : R, ∑ j : B, ∑ k : B, star v (s, j, k) *
        (N (blk X s t) * vmat v t - hsAdj J (M (blk X s t) * J (vmat v t))) j k := Finset.sum_comm
    _ = _ := rfl

/-! ### The implications -/

lemma key_var {C : Type} [Fintype C] [DecidableEq C] (θ W : Op (R × C)) :
    variance (emb 0 0 θ) (emb 0 1 W + emb 1 0 Wᴴ) = (θ * (W * Wᴴ)).trace.re := by
  unfold variance
  simp [emb_mul, emb_trace, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

lemma trace_sw {C : Type} [Fintype C] (θ W : Matrix C C ℂ) :
    (Wᴴ * θ * W).trace = (θ * (W * Wᴴ)).trace := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

lemma imp12 (N : SOp A B) (M : SOp A E) (J : SOp B E) (hN : IsChannel N) (hM : IsChannel M)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J) (hsh : IsShadowMap M N J) :
    ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re := by
  intro r τ Z hτ
  have hvar := hsh.2.2.2
  have hdens : ∀ ρ : Op (Fin r × A), IsDensity ρ →
      ((ampR J Z)ᴴ * ampR M ρ * ampR J Z).trace.re ≤ (Zᴴ * ampR N ρ * Z).trace.re := by
    intro ρ hρ
    have hρ2 : IsDensity (emb (R := Fin r) 0 0 ρ) := by
      refine ⟨hρ.1.conjTranspose_mul_mul_same _, ?_⟩
      rw [emb_trace, if_pos rfl, hρ.2]
    have hY2 : (emb (R := Fin r) 0 1 Z + emb 1 0 Zᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, emb_conjTranspose, emb_conjTranspose,
        Matrix.conjTranspose_conjTranspose, add_comm]
    have h := var_transport N M J hvar _ _ hρ2 hY2
    have hJY2 : ampR J (emb (R := Fin r) 0 1 Z + emb 1 0 Zᴴ) =
        emb 0 1 (ampR J Z) + emb 1 0 (ampR J Z)ᴴ := by
      rw [(ampR_lin J hJlin).1, ampR_emb J hJlin, ampR_emb J hJlin, ampR_adj J hJadj]
    rw [ampR_emb M hM.1, ampR_emb N hN.1, hJY2, key_var, key_var] at h
    rw [trace_sw, trace_sw]
    exact h
  by_cases h0 : τ = 0
  · subst h0
    rw [ampR_zero M hM.1, ampR_zero N hN.1]
    simp
  · have htr := hτ.trace_nonneg
    have hre0 : 0 ≤ τ.trace.re := (Complex.le_def.mp htr).1
    have him : τ.trace.im = 0 := ((Complex.le_def.mp htr).2).symm
    have hc : 0 < τ.trace.re := by
      rcases lt_or_eq_of_le hre0 with h | h
      · exact h
      · exfalso; apply h0
        apply (hτ.trace_eq_zero_iff).mp
        exact Complex.ext h.symm him
    set c := τ.trace.re with hcdef
    have htrc : τ.trace = (c : ℂ) := Complex.ext rfl him
    set ρ : Op (Fin r × A) := ((c : ℂ)⁻¹) • τ with hρdef
    have hρ : IsDensity ρ := by
      refine ⟨hτ.smul ?_, ?_⟩
      · rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)
      · rw [hρdef, Matrix.trace_smul, htrc, smul_eq_mul, inv_mul_cancel₀]
        exact_mod_cast hc.ne'
    have hτρ : τ = (c : ℂ) • ρ := by
      rw [hρdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hc.ne'), one_smul]
    have h := hdens ρ hρ
    rw [hτρ, (ampR_lin M hM.1).2, (ampR_lin N hN.1).2]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left h hc.le

lemma imp21 (N : SOp A B) (M : SOp A E) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X)
    (h : ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re) :
    IsShadowMap M N J := by
  refine ⟨hJlin, hJadj, hJ, ?_⟩
  intro r ρ Y hρ hY
  have hW : (ampR J Y)ᴴ = ampR J Y := by rw [← ampR_adj J hJadj, hY.eq]
  have hmean := mean_eq N M J hJlin hJadj hJ ρ Y hY
  have h2 := h r ρ Y hρ.1
  unfold variance
  have e1 : (ampR M ρ * (ampR J Y * ampR J Y)).trace =
      ((ampR J Y)ᴴ * ampR M ρ * ampR J Y).trace := by
    rw [trace_sw]; nth_rewrite 2 [← hW]; rfl
  have e2 : (ampR N ρ * (Y * Y)).trace = (Yᴴ * ampR N ρ * Y).trace := by
    rw [trace_sw]; nth_rewrite 2 [← hY.eq]; rfl
  rw [hmean, e1, e2]
  linarith

lemma trace_sandwich_eq (W : Op (R × B)) (Φ : SOp A B) (X : Op (R × A)) :
    (Wᴴ * ampR Φ X * W).trace =
      ∑ c, ∑ s, ∑ t, ((blk W s c)ᴴ * Φ (blk X s t) * blk W t c).trace := by
  rw [trace_sandwich]
  simp only [blk_ampR]

lemma trace_sandwich_eq' (Z : Op (R × B)) (J : SOp B E) (Φ : SOp A E) (X : Op (R × A)) :
    ((ampR J Z)ᴴ * ampR Φ X * ampR J Z).trace =
      ∑ c, ∑ s, ∑ t, ((J (blk Z s c))ᴴ * Φ (blk X s t) * J (blk Z t c)).trace := by
  rw [trace_sandwich]
  simp only [blk_ampR]

lemma re_nonneg_of {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re := by
  have := (Complex.le_def.mp h).1; simpa using this

lemma imp32 (N : SOp A B) (M : SOp A E) (J : SOp B E) (hJlin : IsCLinear J)
    (h : IsCP (outerDefect N M J)) :
    ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re := by
  intro r τ Z hτ
  have hcp := h r τ hτ
  set v : Fin r → (Fin r × (B × B) → ℂ) := fun c x => blk Z x.1 c x.2.1 x.2.2 with hv
  have hvm : ∀ c s, vmat (v c) s = blk Z s c := by intro c s; ext j k; rfl
  have hdiff : (Zᴴ * ampR N τ * Z).trace - ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace =
      ∑ c, star (v c) ⬝ᵥ (ampR (outerDefect N M J) τ *ᵥ v c) := by
    rw [trace_sandwich_eq, trace_sandwich_eq', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [KF N M J hJlin τ (v c)]
    simp only [hvm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_sub_distrib]
  have hpos : 0 ≤ ∑ c, star (v c) ⬝ᵥ (ampR (outerDefect N M J) τ *ᵥ v c) :=
    Finset.sum_nonneg (fun c _ => hcp.dotProduct_mulVec_nonneg (v c))
  rw [← hdiff] at hpos
  have := re_nonneg_of hpos
  rw [Complex.sub_re] at this
  linarith

lemma imp23 (N : SOp A B) (M : SOp A E) (J : SOp B E) (hN : IsChannel N) (hM : IsChannel M)
    (hJlin : IsCLinear J)
    (h : ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re) :
    IsCP (outerDefect N M J) := by
  intro r X hX
  have hθN := hN.2.1 r X hX
  have hθM := hM.2.1 r X hX
  have hq : ∀ v, 0 ≤ star v ⬝ᵥ (ampR (outerDefect N M J) X *ᵥ v) := by
    intro v
    rw [KF N M J hJlin X v]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · set t0 : Fin r := ⟨0, hr⟩ with ht0
      set Z : Op (Fin r × B) := Matrix.of fun p q => if q.1 = t0 then vmat v p.1 p.2 q.2 else 0
        with hZ
      have hZblk : ∀ s c, blk Z s c = if c = t0 then vmat v s else 0 := by
        intro s c
        ext j k
        simp only [blk, hZ, Matrix.of_apply]
        split_ifs <;> rfl
      have eN : (Zᴴ * ampR N X * Z).trace =
          ∑ s, ∑ t, ((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace := by
        rw [trace_sandwich_eq, Finset.sum_eq_single t0]
        · simp only [hZblk, if_true]
        · intro c _ hc
          simp [hZblk, hc]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      have eM : ((ampR J Z)ᴴ * ampR M X * ampR J Z).trace =
          ∑ s, ∑ t, ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace := by
        rw [trace_sandwich_eq', Finset.sum_eq_single t0]
        · simp only [hZblk, if_true]
        · intro c _ hc
          simp [hZblk, hc, map_zero' J hJlin]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      have hsplit : ∑ s, ∑ t, (((vmat v s)ᴴ * N (blk X s t) * vmat v t).trace -
          ((J (vmat v s))ᴴ * M (blk X s t) * J (vmat v t)).trace) =
          (Zᴴ * ampR N X * Z).trace - ((ampR J Z)ᴴ * ampR M X * ampR J Z).trace := by
        rw [eN, eM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← Finset.sum_sub_distrib]
      rw [hsplit]
      have h1 := h r X Z hX
      have hNr := (hθN.conjTranspose_mul_mul_same Z).trace_nonneg
      have hMr := (hθM.conjTranspose_mul_mul_same (ampR J Z)).trace_nonneg
      rw [Complex.le_def] at hNr hMr ⊢
      simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im] at hNr hMr ⊢
      constructor
      · linarith
      · linarith [hNr.2, hMr.2]
  exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨herm_of_nonneg _ hq, hq⟩

end S4Aux

namespace PRAux

variable {A B E R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

/-! ### Linear maps -/

/-- The linear map underlying a complex-linear superoperator. -/
def toLin (Φ : SOp A B) (h : IsCLinear Φ) : Op A →ₗ[ℂ] Op B where
  toFun := Φ
  map_add' := h.1
  map_smul' := h.2

lemma map_zero' (Φ : SOp A B) (h : IsCLinear Φ) : Φ 0 = 0 := map_zero (toLin Φ h)

lemma lin_expand (Φ : SOp A B) (h : IsCLinear Φ) (X : Op A) :
    Φ X = ∑ a, ∑ a', X a a' • Φ (Matrix.single a a' 1) := by
  have hX : X = ∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  calc Φ X = toLin Φ h X := rfl
    _ = toLin Φ h (∑ a, ∑ a', X a a' • (Matrix.single a a' (1 : ℂ))) := by rw [← hX]
    _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [map_smul]; rfl

/-! ### Blocks -/

/-- The block `X_{st}` of an operator on `R × A`. -/
def blk {A' B' : Type} (X : Matrix (R × A') (R × B') ℂ) (s t : R) : Matrix A' B' ℂ :=
  Matrix.of fun a b => X (s, a) (t, b)

lemma blk_ampR (Φ : SOp A B) (X : Op (R × A)) (s t : R) :
    blk (ampR Φ X) s t = Φ (blk X s t) := by
  ext a b; rfl

lemma blk_mul {A' B' C' : Type} [Fintype B'] (X : Matrix (R × A') (R × B') ℂ)
    (Y : Matrix (R × B') (R × C') ℂ) (s t : R) :
    blk (X * Y) s t = ∑ u, blk X s u * blk Y u t := by
  ext a c
  simp [blk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma blk_conjTranspose {A' : Type} (X : Matrix (R × A') (R × A') ℂ) (s t : R) :
    blk Xᴴ s t = (blk X t s)ᴴ := by
  ext a b; simp [blk, Matrix.conjTranspose_apply]

lemma trace_blk {A' : Type} [Fintype A'] (X : Matrix (R × A') (R × A') ℂ) :
    X.trace = ∑ s, (blk X s s).trace := by
  simp [Matrix.trace, blk, Fintype.sum_prod_type]

/-- `Tr(Z† W Z)` in blocks. -/
lemma trace_sandwich (Z W : Op (R × B)) :
    (Zᴴ * W * Z).trace = ∑ c, ∑ s, ∑ t, ((blk Z s c)ᴴ * blk W s t * blk Z t c).trace := by
  rw [trace_blk]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [blk_mul]
  simp_rw [blk_mul, blk_conjTranspose, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_comm]

/-! ### Reference amplification -/

lemma ampR_apply (Φ : SOp A B) (X : Op (R × A)) (x y : R × B) :
    ampR Φ X x y = Φ (blk X x.1 y.1) x.2 y.2 := rfl

lemma ampR_lin (Φ : SOp A B) (h : IsCLinear Φ) : IsCLinear (ampR (R := R) Φ) := by
  refine ⟨fun X Y => ?_, fun c X => ?_⟩
  · ext x y
    have : blk (X + Y) x.1 y.1 = blk X x.1 y.1 + blk Y x.1 y.1 := by ext a a'; rfl
    rw [Matrix.add_apply, ampR_apply, ampR_apply, ampR_apply, this, h.1]; rfl
  · ext x y
    have : blk (c • X) x.1 y.1 = c • blk X x.1 y.1 := by ext a a'; rfl
    rw [Matrix.smul_apply, ampR_apply, ampR_apply, this, h.2]; rfl

lemma ampR_zero (Φ : SOp A B) (h : IsCLinear Φ) : ampR (R := R) Φ 0 = 0 :=
  map_zero' _ (ampR_lin Φ h)

lemma ampR_adj (J : SOp B E) (hJ : IsAdjPres J) (Z : Op (R × B)) :
    ampR J Zᴴ = (ampR J Z)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, ampR_apply, ampR_apply, blk_conjTranspose, hJ,
    Matrix.conjTranspose_apply]

lemma ampR_comp (Φ : SOp B E) (Ψ : SOp A B) (X : Op (R × A)) :
    ampR Φ (ampR Ψ X) = ampR (fun Y => Φ (Ψ Y)) X := by
  ext x y; rfl

/-! ### Hilbert–Schmidt adjoints -/

lemma hsAdj_lin (Φ : SOp A B) : IsCLinear (hsAdj Φ) := by
  refine ⟨fun X Y => ?_, fun c X => ?_⟩
  · ext a a'
    simp only [hsAdj, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  · ext a a'
    simp only [hsAdj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    ring

lemma sum4_comm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

lemma trace_conj_mul {m n : Type} [Fintype m] [Fintype n] (V W : Matrix m n ℂ) :
    (Vᴴ * W).trace = ∑ k, ∑ i, star (V k i) * W k i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- The defining property of the Hilbert–Schmidt adjoint. -/
lemma hs_identity (Φ : SOp A B) (h : IsCLinear Φ) (V : Op A) (Y : Op B) :
    (Vᴴ * hsAdj Φ Y).trace = ((Φ V)ᴴ * Y).trace := by
  rw [trace_conj_mul, trace_conj_mul, lin_expand Φ h V]
  simp only [hsAdj, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [sum4_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))))
  ring

lemma blk_single {A' : Type} [DecidableEq A'] (s t : R) (a a' : A') (u v : R) :
    blk (Matrix.single (s, a) (t, a') (1 : ℂ)) u v =
      if u = s ∧ v = t then Matrix.single a a' 1 else 0 := by
  ext b b'
  simp only [blk, Matrix.of_apply, Matrix.single_apply, Prod.mk.injEq]
  by_cases h1 : u = s <;> by_cases h2 : v = t
  · subst h1; subst h2; simp [Matrix.single_apply]
  · rw [if_neg (fun h => h2 h.2.1.symm), if_neg (fun h => h2 h.2)]; rfl
  · rw [if_neg (fun h => h1 h.1.1.symm), if_neg (fun h => h1 h.1)]; rfl
  · rw [if_neg (fun h => h1 h.1.1.symm), if_neg (fun h => h1 h.1)]; rfl

lemma hsAdj_ampR (J : SOp B E) (hJ : IsCLinear J) (Z : Op (R × E)) :
    hsAdj (ampR (R := R) J) Z = ampR (hsAdj J) Z := by
  ext p q
  obtain ⟨s, a⟩ := p
  obtain ⟨t, a'⟩ := q
  rw [ampR_apply]
  simp only [hsAdj, Matrix.of_apply]
  have hterm : ∀ (x y : R × E), star (ampR J (Matrix.single (s, a) (t, a') 1) x y) * Z x y =
      if x.1 = s ∧ y.1 = t then star (J (Matrix.single a a' 1) x.2 y.2) * Z x y else 0 := by
    intro x y
    rw [ampR_apply, blk_single]
    split_ifs with h
    · rfl
    · rw [map_zero' J hJ]; simp
  simp_rw [hterm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl (fun b' _ => ?_)
      simp [blk]
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro b' _
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ t) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro b' _
    simp [hu]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The first moments agree: `Tr(M_R(ρ) J_R(Y)) = Tr(N_R(ρ) Y)` for Hermitian `Y`. -/
lemma mean_eq (N : SOp A B) (M : SOp A E) (J : SOp B E) (hJlin : IsCLinear J)
    (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X) (ρ : Op (R × A))
    (Y : Op (R × B)) (hY : Y.IsHermitian) :
    (ampR M ρ * ampR J Y).trace = (ampR N ρ * Y).trace := by
  have h1 := hs_identity (ampR (R := R) J) (ampR_lin J hJlin) Y (ampR M ρ)
  rw [hsAdj_ampR J hJlin, ampR_comp] at h1
  have hN : (fun X => hsAdj J (M X)) = N := funext hJ
  have hY' : Yᴴ = Y := hY.eq
  rw [hN, ← ampR_adj J hJadj, hY'] at h1
  rw [Matrix.trace_mul_comm (ampR M ρ), Matrix.trace_mul_comm (ampR N ρ), h1]

/-! ### Doubling the reference -/

/-- The selection isometry onto the `i`-th copy of the reference. -/
def sel {A' : Type} [DecidableEq A'] (i : Fin 2) : Matrix (R × A') ((Fin 2 × R) × A') ℂ :=
  Matrix.of fun x q => if q.1.1 = i ∧ q.1.2 = x.1 ∧ q.2 = x.2 then 1 else 0

lemma sel_mul {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) :
    sel (R := R) (A' := A') i * (sel (R := R) (A' := A') j)ᴴ = if i = j then 1 else 0 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [sel, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((i, x.1), x.2)]
  · by_cases hij : i = j
    · subst hij
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg, if_pos rfl]
        · simp [Matrix.one_apply_ne hxy]
        · rintro ⟨-, h1, h2⟩; exact hxy (Prod.ext h1 h2)
    · rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg (fun h => hij h.1), if_neg hij]; simp
  · intro q _ hq
    rw [if_neg]; · simp
    rintro ⟨h1, h2, h3⟩
    exact hq (Prod.ext (Prod.ext h1 h2) h3)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `X` placed in the `(i, j)` block of the doubled reference. -/
def emb {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    Op ((Fin 2 × R) × A') := (sel (R := R) (A' := A') i)ᴴ * X * sel (R := R) (A' := A') j

lemma emb_apply {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A'))
    (p q : (Fin 2 × R) × A') :
    emb i j X p q = if p.1.1 = i ∧ q.1.1 = j then X (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  unfold emb
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, sel, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (q.1.2, q.2)]
  · rw [Finset.sum_eq_single (p.1.2, p.2)]
    · by_cases h1 : p.1.1 = i <;> by_cases h2 : q.1.1 = j <;> simp [h1, h2]
    · intro x _ hx
      rw [if_neg]; · simp
      rintro ⟨-, h2, h3⟩; exact hx (Prod.ext h2.symm h3.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    rw [if_neg]; · simp
    rintro ⟨-, h2, h3⟩; exact hy (Prod.ext h2.symm h3.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma emb_mul {A' : Type} [Fintype A'] [DecidableEq A'] (i j k l : Fin 2) (X Y : Op (R × A')) :
    emb i j X * emb k l Y = if j = k then emb i l (X * Y) else 0 := by
  unfold emb
  have : (sel (R := R) (A' := A') i)ᴴ * X * sel (R := R) (A' := A') j *
      ((sel (R := R) (A' := A') k)ᴴ * Y * sel (R := R) (A' := A') l) =
      (sel (R := R) (A' := A') i)ᴴ * X * (sel (R := R) (A' := A') j * (sel (R := R) (A' := A') k)ᴴ) *
        Y * sel (R := R) (A' := A') l := by
    simp only [Matrix.mul_assoc]
  rw [this, sel_mul]
  split_ifs <;> simp [Matrix.mul_assoc]

lemma emb_trace {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    (emb i j X).trace = if j = i then X.trace else 0 := by
  unfold emb
  rw [Matrix.trace_mul_cycle, sel_mul]
  split_ifs <;> simp

lemma emb_conjTranspose {A' : Type} [Fintype A'] [DecidableEq A'] (i j : Fin 2) (X : Op (R × A')) :
    (emb i j X)ᴴ = emb j i Xᴴ := by
  unfold emb
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma ampR_emb (Φ : SOp A B) (hΦ : IsCLinear Φ) (i j : Fin 2) (X : Op (R × A)) :
    ampR Φ (emb i j X) = emb i j (ampR Φ X) := by
  ext p q
  rw [ampR_apply, emb_apply]
  have : blk (emb i j X) p.1 q.1 = if p.1.1 = i ∧ q.1.1 = j then blk X p.1.2 q.1.2 else 0 := by
    ext a a'
    simp only [blk, Matrix.of_apply, emb_apply]
    split_ifs <;> rfl
  rw [this]
  split_ifs
  · rfl
  · rw [map_zero' Φ hΦ]; rfl

/-! ### Transport of the variance condition between references -/

lemma trace_submatrix_equiv {m n : Type} [Fintype m] [Fintype n] (X : Matrix n n ℂ) (e : m ≃ n) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => X i i)

lemma variance_submatrix {m n : Type} [Fintype m] [Fintype n] (θ Y : Matrix n n ℂ) (e : m ≃ n) :
    variance (θ.submatrix e e) (Y.submatrix e e) = variance θ Y := by
  unfold variance
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, trace_submatrix_equiv]

lemma ampR_submatrix (Φ : SOp A B) {R' : Type} (e : R' ≃ R) (X : Op (R × A)) :
    ampR Φ (X.submatrix (Equiv.prodCongr e (Equiv.refl A)) (Equiv.prodCongr e (Equiv.refl A))) =
      (ampR Φ X).submatrix (Equiv.prodCongr e (Equiv.refl B)) (Equiv.prodCongr e (Equiv.refl B)) := by
  ext x y; rfl

lemma var_transport (N : SOp A B) (M : SOp A E) (J : SOp B E)
    (hvar : ∀ (r : ℕ) (ρ : Op (Fin r × A)) (Y : Op (Fin r × B)), IsDensity ρ → Y.IsHermitian →
      variance (ampR M ρ) (ampR J Y) ≤ variance (ampR N ρ) Y)
    (ρ : Op (R × A)) (Y : Op (R × B)) (hρ : IsDensity ρ) (hY : Y.IsHermitian) :
    variance (ampR M ρ) (ampR J Y) ≤ variance (ampR N ρ) Y := by
  set e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm with he
  have h := hvar (Fintype.card R)
    (ρ.submatrix (Equiv.prodCongr e (Equiv.refl A)) (Equiv.prodCongr e (Equiv.refl A)))
    (Y.submatrix (Equiv.prodCongr e (Equiv.refl B)) (Equiv.prodCongr e (Equiv.refl B)))
    ⟨hρ.1.submatrix _, by rw [trace_submatrix_equiv]; exact hρ.2⟩ (hY.submatrix _)
  rw [ampR_submatrix, ampR_submatrix, ampR_submatrix, variance_submatrix, variance_submatrix] at h
  exact h


lemma trace_sw {C : Type} [Fintype C] (θ W : Matrix C C ℂ) :
    (Wᴴ * θ * W).trace = (θ * (W * Wᴴ)).trace := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]


lemma imp21 (N : SOp A B) (M : SOp A E) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X)
    (h : ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
      ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re) :
    IsShadowMap M N J := by
  refine ⟨hJlin, hJadj, hJ, ?_⟩
  intro r ρ Y hρ hY
  have hW : (ampR J Y)ᴴ = ampR J Y := by rw [← ampR_adj J hJadj, hY.eq]
  have hmean := mean_eq N M J hJlin hJadj hJ ρ Y hY
  have h2 := h r ρ Y hρ.1
  unfold variance
  have e1 : (ampR M ρ * (ampR J Y * ampR J Y)).trace =
      ((ampR J Y)ᴴ * ampR M ρ * ampR J Y).trace := by
    rw [trace_sw]; nth_rewrite 2 [← hW]; rfl
  have e2 : (ampR N ρ * (Y * Y)).trace = (Yᴴ * ampR N ρ * Y).trace := by
    rw [trace_sw]; nth_rewrite 2 [← hY.eq]; rfl
  rw [hmean, e1, e2]
  linarith


/-! ### Channels are adjoint preserving -/

lemma channel_psd (D : SOp E B) (hD : IsChannel D) (X : Op E) (hX : X.PosSemidef) :
    (D X).PosSemidef := by
  have hX1 : (X.submatrix (Prod.snd : Fin 1 × E → E) Prod.snd).PosSemidef := hX.submatrix _
  have h1 := hD.2.1 1 _ hX1
  have e1 : ampR (R := Fin 1) D (X.submatrix Prod.snd Prod.snd) =
      (D X).submatrix (Prod.snd : Fin 1 × B → B) Prod.snd := by
    ext x y
    rw [ampR_apply]
    rfl
  rw [e1] at h1
  have := h1.submatrix (fun b : B => ((0 : Fin 1), b))
  exact this

lemma ketbra_expand (a a' : E) (c : ℂ) :
    vecMulVec ((Pi.single a (1 : ℂ) : E → ℂ) + c • (Pi.single a' (1 : ℂ) : E → ℂ))
      (star ((Pi.single a (1 : ℂ) : E → ℂ) + c • (Pi.single a' (1 : ℂ) : E → ℂ))) =
      Matrix.single a a 1 + (star c) • Matrix.single a a' 1 + c • Matrix.single a' a 1 +
        (c * star c) • Matrix.single a' a' (1 : ℂ) := by
  have hs : ∀ x : E, star (Pi.single x (1 : ℂ) : E → ℂ) = (Pi.single x (1 : ℂ) : E → ℂ) := by
    intro x; ext i; by_cases h : i = x
    · subst h; simp
    · simp [Pi.single_apply, h]
  have hv : ∀ x y : E, vecMulVec (Pi.single x (1 : ℂ) : E → ℂ) (Pi.single y (1 : ℂ) : E → ℂ) =
      Matrix.single x y 1 :=
    fun x y => (Matrix.single_eq_single_vecMulVec_single x y).symm
  rw [star_add, star_smul, hs, hs, add_vecMulVec, vecMulVec_add, vecMulVec_add, smul_vecMulVec,
    smul_vecMulVec, vecMulVec_smul, vecMulVec_smul, hv, hv, hv, hv, smul_smul]
  abel

lemma channel_adj (D : SOp E B) (hD : IsChannel D) : IsAdjPres D := by
  have hherm : ∀ X : Op E, X.PosSemidef → (D X)ᴴ = D X := fun X hX => (channel_psd D hD X hX).1
  have hlin := hD.1
  have hQ : ∀ (a a' : E) (c : ℂ), (D (Matrix.single a a 1) + (star c) • D (Matrix.single a a' 1) +
      c • D (Matrix.single a' a 1) + (c * star c) • D (Matrix.single a' a' 1))ᴴ =
      D (Matrix.single a a 1) + (star c) • D (Matrix.single a a' 1) +
      c • D (Matrix.single a' a 1) + (c * star c) • D (Matrix.single a' a' 1) := by
    intro a a' c
    have h := hherm _ (Matrix.posSemidef_vecMulVec_self_star
      ((Pi.single a (1 : ℂ) : E → ℂ) + c • (Pi.single a' (1 : ℂ) : E → ℂ)))
    rw [ketbra_expand, hlin.1, hlin.1, hlin.1, hlin.2, hlin.2, hlin.2] at h
    exact h
  have hD0 : ∀ a : E, (D (Matrix.single a a 1))ᴴ = D (Matrix.single a a 1) := by
    intro a
    have h := hQ a a 0
    simpa using h
  have hunit : ∀ a a' : E, (D (Matrix.single a a' 1))ᴴ = D (Matrix.single a' a 1) := by
    intro a a'
    set P := D (Matrix.single a a 1)
    set Q := D (Matrix.single a' a' 1)
    set S := D (Matrix.single a a' 1)
    set T := D (Matrix.single a' a 1)
    have hP : Pᴴ = P := hD0 a
    have hQ' : Qᴴ = Q := hD0 a'
    have h1 := hQ a a' 1
    simp only [star_one, one_smul, one_mul] at h1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add, hP, hQ'] at h1
    have k1 : Sᴴ + Tᴴ = S + T := by
      have := congrArg (fun M => M - P - Q) h1
      calc Sᴴ + Tᴴ = P + Sᴴ + Tᴴ + Q - P - Q := by abel
        _ = P + S + T + Q - P - Q := this
        _ = S + T := by abel
    have h2 := hQ a a' Complex.I
    have hsI : star Complex.I = -Complex.I := by simp [Complex.star_def]
    rw [hsI, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h2
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add, hP, hQ',
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_neg, hsI, neg_neg] at h2
    have k2 : Complex.I • Sᴴ + (-Complex.I) • Tᴴ = (-Complex.I) • S + Complex.I • T := by
      have := congrArg (fun M => M - P - Q) h2
      calc Complex.I • Sᴴ + (-Complex.I) • Tᴴ =
            P + Complex.I • Sᴴ + (-Complex.I) • Tᴴ + Q - P - Q := by abel
        _ = P + (-Complex.I) • S + Complex.I • T + Q - P - Q := this
        _ = (-Complex.I) • S + Complex.I • T := by abel
    have k3 : (2 * Complex.I) • Sᴴ = (2 * Complex.I) • T := by
      calc (2 * Complex.I) • Sᴴ = (Complex.I • Sᴴ + (-Complex.I) • Tᴴ) + Complex.I • (Sᴴ + Tᴴ) := by
            module
        _ = ((-Complex.I) • S + Complex.I • T) + Complex.I • (S + T) := by rw [k1, k2]
        _ = (2 * Complex.I) • T := by module
    have h2I : (2 * Complex.I) ≠ 0 := by simp
    exact smul_right_injective (Matrix B B ℂ) h2I k3
  intro X
  rw [lin_expand D hlin Xᴴ, lin_expand D hlin X]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hunit, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-! ### Hilbert–Schmidt adjoints of channels -/

lemma hsAdj_adj (D : SOp E B) (hD : IsAdjPres D) : IsAdjPres (hsAdj D) := by
  intro Z
  ext a a'
  simp only [hsAdj, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  have hu : ∀ b b' : B, D (Matrix.single a' a 1) b b' = star (D (Matrix.single a a' 1) b' b) := by
    intro b b'
    have : Matrix.single a' a (1 : ℂ) = (Matrix.single a a' 1)ᴴ := by
      rw [Matrix.conjTranspose_single, star_one]
    rw [this, hD, Matrix.conjTranspose_apply]
  simp only [hu]
  rw [Finset.sum_comm]

lemma hsAdj_hsAdj (D : SOp E B) (hD : IsCLinear D) (Y : Op E) : hsAdj (hsAdj D) Y = D Y := by
  rw [lin_expand D hD Y]
  ext b b'
  simp only [hsAdj, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun e' _ => ?_))
  rw [Finset.sum_eq_single b, Finset.sum_eq_single b']
  · simp [Matrix.single_apply, mul_comm]
  · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro c' _
    simp [Matrix.single_apply, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dual (Φ : SOp A B) (h : IsCLinear Φ) (hadj : IsAdjPres Φ) (X : Op A) (Y : Op B) :
    (Φ X * Y).trace = (X * hsAdj Φ Y).trace := by
  have := hs_identity Φ h Xᴴ Y
  rw [Matrix.conjTranspose_conjTranspose, hadj, Matrix.conjTranspose_conjTranspose] at this
  exact this.symm

lemma ampR_tp (D : SOp A B) (hD : IsTP D) (X : Op (R × A)) : (ampR D X).trace = X.trace := by
  rw [trace_blk, trace_blk]
  simp only [blk_ampR]
  exact Finset.sum_congr rfl (fun s _ => hD _)

lemma cp_transport (Φ : SOp A B) (hΦ : IsCP Φ) (X : Op (R × A)) (hX : X.PosSemidef) :
    (ampR Φ X).PosSemidef := by
  set e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm with he
  have h := hΦ (Fintype.card R)
    (X.submatrix (Equiv.prodCongr e (Equiv.refl A)) (Equiv.prodCongr e (Equiv.refl A)))
    (hX.submatrix _)
  rw [ampR_submatrix] at h
  exact (Matrix.posSemidef_submatrix_equiv _).mp h

/-! ### The Kadison–Schwarz-type inequality -/

lemma QembQ {C : Type} [Fintype C] [DecidableEq C] (Z : Op (R × C)) (i j : Fin 2) (X : Op (R × C)) :
    ((sel (R := R) (A' := C) 0)ᴴ * Z - (sel (R := R) (A' := C) 1)ᴴ)ᴴ * emb i j X *
      ((sel (R := R) (A' := C) 0)ᴴ * Z - (sel (R := R) (A' := C) 1)ᴴ) =
      (if i = 0 then Zᴴ else -1) * X * (if j = 0 then Z else -1) := by
  unfold emb
  have e1 : ((sel (R := R) (A' := C) 0)ᴴ * Z - (sel (R := R) (A' := C) 1)ᴴ)ᴴ *
      (sel (R := R) (A' := C) i)ᴴ = (if i = 0 then Zᴴ else -1) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_assoc, sel_mul, sel_mul]
    fin_cases i <;> simp
  have e2 : sel (R := R) (A' := C) j * ((sel (R := R) (A' := C) 0)ᴴ * Z -
      (sel (R := R) (A' := C) 1)ᴴ) = (if j = 0 then Z else -1) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, sel_mul, sel_mul]
    fin_cases j <;> simp
  calc ((sel (R := R) (A' := C) 0)ᴴ * Z - (sel (R := R) (A' := C) 1)ᴴ)ᴴ *
        ((sel (R := R) (A' := C) i)ᴴ * X * sel (R := R) (A' := C) j) *
        ((sel (R := R) (A' := C) 0)ᴴ * Z - (sel (R := R) (A' := C) 1)ᴴ)
      = (((sel (R := R) (A' := C) 0)ᴴ * Z - (sel (R := R) (A' := C) 1)ᴴ)ᴴ *
          (sel (R := R) (A' := C) i)ᴴ) * X * (sel (R := R) (A' := C) j *
          ((sel (R := R) (A' := C) 0)ᴴ * Z - (sel (R := R) (A' := C) 1)ᴴ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e1, e2]

lemma ks (D : SOp E B) (hD : IsChannel D) (θ : Op (R × E)) (hθ : θ.PosSemidef) (Z : Op (R × B)) :
    ((hsAdj (ampR (R := R) D) Z)ᴴ * θ * hsAdj (ampR (R := R) D) Z).trace.re ≤
      (Zᴴ * ampR D θ * Z).trace.re := by
  have hlin := hD.1
  have hadj := channel_adj D hD
  set Dr := ampR (R := R) D with hDr
  have hDrlin : IsCLinear Dr := ampR_lin D hlin
  have hDradj : IsAdjPres Dr := fun X => ampR_adj D hadj X
  set W := hsAdj Dr Z with hW
  have hWadj : hsAdj Dr Zᴴ = Wᴴ := by
    rw [hW, hDr, hsAdj_ampR D hlin, hsAdj_ampR D hlin, ampR_adj _ (hsAdj_adj D hadj)]
  set G : Op ((Fin 2 × R) × E) := ((sel (R := R) (A' := E) 0) + W * sel (R := R) (A' := E) 1)ᴴ * θ *
    ((sel (R := R) (A' := E) 0) + W * sel (R := R) (A' := E) 1) with hG
  have hGpsd : G.PosSemidef := hθ.conjTranspose_mul_mul_same _
  have hGexp : G = emb 0 0 θ + emb 0 1 (θ * W) + emb 1 0 (Wᴴ * θ) + emb 1 1 (Wᴴ * θ * W) := by
    rw [hG]
    simp only [emb, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hDG : ampR (R := Fin 2 × R) D G = emb 0 0 (Dr θ) + emb 0 1 (Dr (θ * W)) +
      emb 1 0 (Dr (Wᴴ * θ)) + emb 1 1 (Dr (Wᴴ * θ * W)) := by
    rw [hGexp, (ampR_lin D hlin).1, (ampR_lin D hlin).1, (ampR_lin D hlin).1, ampR_emb D hlin,
      ampR_emb D hlin, ampR_emb D hlin, ampR_emb D hlin]
  have hDGpsd : (ampR (R := Fin 2 × R) D G).PosSemidef := cp_transport D hD.2.1 G hGpsd
  set Q : Matrix ((Fin 2 × R) × B) (R × B) ℂ := (sel (R := R) (A' := B) 0)ᴴ * Z -
    (sel (R := R) (A' := B) 1)ᴴ with hQ
  have hnn := (hDGpsd.conjTranspose_mul_mul_same Q).trace_nonneg
  have hexp : (Qᴴ * ampR (R := Fin 2 × R) D G * Q).trace =
      (Zᴴ * Dr θ * Z).trace - (Zᴴ * Dr (θ * W)).trace - (Dr (Wᴴ * θ) * Z).trace +
        (Dr (Wᴴ * θ * W)).trace := by
    rw [hDG]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hQ, QembQ]
    simp only [Fin.isValue, if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_neg,
      neg_neg]
    ring
  have t1 : (Zᴴ * Dr (θ * W)).trace = (Wᴴ * θ * W).trace := by
    rw [Matrix.trace_mul_comm, dual Dr hDrlin hDradj, hWadj, trace_sw, Matrix.mul_assoc]
  have t2 : (Dr (Wᴴ * θ) * Z).trace = (Wᴴ * θ * W).trace := by
    rw [dual Dr hDrlin hDradj]
  have t3 : (Dr (Wᴴ * θ * W)).trace = (Wᴴ * θ * W).trace := ampR_tp D hD.2.2 _
  rw [hexp, t1, t2, t3] at hnn
  have := (Complex.le_def.mp hnn).1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re] at this
  linarith

/-- Part (a): physical reconstruction gives a shadow map. -/
lemma partA (M : SOp A E) (D : SOp E B) (hM : IsChannel M) (hD : IsChannel D) :
    IsShadowMap M (fun X => D (M X)) (hsAdj D) := by
  apply imp21 (fun X => D (M X)) M (hsAdj D) (hsAdj_lin D) (hsAdj_adj D (channel_adj D hD))
    (fun X => hsAdj_hsAdj D hD.1 (M X))
  intro r τ Z hτ
  rw [← ampR_comp, ← hsAdj_ampR D hD.1]
  exact ks D hD (ampR M τ) (hM.2.1 r τ hτ) Z

/-! ### Kraus maps -/

/-- The amplified Kraus operator `1_R ⊗ K`. -/
def ampK {C : Type} (K : Matrix C A ℂ) : Matrix (R × C) (R × A) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then K p.2 q.2 else 0

lemma ampK_mul_apply {C : Type} (K : Matrix C A ℂ) (X : Op (R × A)) (p : R × C) (y : R × A) :
    (ampK (R := R) K * X) p y = ∑ a, K p.2 a * X (p.1, a) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp [ampK]
  · intro x _ hx
    apply Finset.sum_eq_zero; intro a _
    simp [ampK, Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ampR_kraus1 {C : Type} [Fintype C] [DecidableEq C] (K : Matrix C A ℂ) (X : Op (R × A)) :
    ampR (fun Y : Op A => K * Y * Kᴴ) X = ampK (R := R) K * X * (ampK (R := R) K)ᴴ := by
  ext p q
  rw [ampR_apply]
  symm
  conv_lhs => rw [Matrix.mul_apply]
  simp only [ampK_mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [Matrix.conjTranspose_apply, ampK, Matrix.of_apply, if_true,
      Matrix.mul_apply, blk]
  · intro x _ hx
    apply Finset.sum_eq_zero; intro a _
    simp [ampK, Matrix.conjTranspose_apply, Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ampR_sum {ι : Type} [Fintype ι] (Φ : ι → SOp A B) (X : Op (R × A)) :
    ampR (fun Y => ∑ i, Φ i Y) X = ∑ i, ampR (Φ i) X := by
  ext p q
  rw [ampR_apply, Matrix.sum_apply, Matrix.sum_apply]
  rfl

lemma kraus_cp {ι C : Type} [Fintype ι] [Fintype C] [DecidableEq C] (K : ι → Matrix C A ℂ) :
    IsCP (fun X : Op A => ∑ i, K i * X * (K i)ᴴ) := by
  intro r X hX
  rw [ampR_sum (fun i => fun Y : Op A => K i * Y * (K i)ᴴ)]
  simp only [ampR_kraus1]
  exact Matrix.posSemidef_sum _ (fun i _ => hX.mul_mul_conjTranspose_same _)

lemma kraus_channel {ι C : Type} [Fintype ι] [Fintype C] [DecidableEq C] (K : ι → Matrix C A ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) : IsChannel (fun X : Op A => ∑ i, K i * X * (K i)ᴴ) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, kraus_cp K, fun X => ?_⟩
  · simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  · rw [Matrix.trace_sum]
    have : ∀ i, (K i * X * (K i)ᴴ).trace = ((K i)ᴴ * K i * X).trace := by
      intro i; rw [Matrix.trace_mul_cycle]
    simp only [this, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

lemma comp_channel (M : SOp A E) (D : SOp E B) (hM : IsChannel M) (hD : IsChannel D) :
    IsChannel (fun X => D (M X)) := by
  refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun r X hX => ?_, fun X => ?_⟩
  · simp only [hM.1.1, hD.1.1]
  · simp only [hM.1.2, hD.1.2]
  · rw [← ampR_comp]; exact hD.2.1 r _ (hM.2.1 r X hX)
  · show (D (M X)).trace = X.trace
    rw [hD.2.2, hM.2.2]

/-! ### Pseudo-inverse -/

lemma pinv_facts {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) (hG : G.IsHermitian) :
    (hermFun (fun x => x⁻¹) G)ᴴ = hermFun (fun x => x⁻¹) G ∧
      G * hermFun (fun x => x⁻¹) G * G = G ∧
      hermFun (fun x => x⁻¹) G * G * hermFun (fun x => x⁻¹) G = hermFun (fun x => x⁻¹) G := by
  set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  set d : n → ℂ := fun i => ((hG.eigenvalues i : ℝ) : ℂ) with hd
  set d' : n → ℂ := fun i => (((hG.eigenvalues i)⁻¹ : ℝ) : ℂ) with hd'
  have hG' : G = U * diagonal d * star U := by
    have := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hGp : hermFun (fun x => x⁻¹) G = U * diagonal d' * star U := by
    unfold hermFun; rw [dif_pos hG]
  rw [hGp]
  rw [hG']
  refine ⟨?_, ?_, ?_⟩
  · have hd'r : star d' = d' := by
      funext i; simp [hd', Complex.conj_ofReal]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, hd'r,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · have e : U * diagonal d * star U * (U * diagonal d' * star U) * (U * diagonal d * star U) =
        U * (diagonal d * (star U * U) * diagonal d' * (star U * U) * diagonal d) * star U := by
      simp only [Matrix.mul_assoc]
    rw [e, hU1, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    have hf : (fun i => d i * d' i * d i) = d := by
      funext i
      simp only [hd, hd']
      by_cases h : hG.eigenvalues i = 0
      · simp [h]
      · push_cast; field_simp
    rw [hf]
  · have e : U * diagonal d' * star U * (U * diagonal d * star U) * (U * diagonal d' * star U) =
        U * (diagonal d' * (star U * U) * diagonal d * (star U * U) * diagonal d') * star U := by
      simp only [Matrix.mul_assoc]
    rw [e, hU1, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    have hf : (fun i => d' i * d i * d' i) = d' := by
      funext i
      simp only [hd, hd']
      by_cases h : hG.eigenvalues i = 0
      · simp [h]
      · push_cast; field_simp
    rw [hf]

/-! ### Stinespring dilations -/

section Dil

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The environment-side matrix `e ↦ (V|a⟩)_{(b,e)}` indexed by `(b, a)`. -/
def VV (V : Matrix (B × K) A ℂ) : Matrix K (B × A) ℂ := Matrix.of fun e p => V (p.1, e) p.2

/-- The Kraus operator `V_b = (⟨b| ⊗ 1) V`. -/
def Vb (V : Matrix (B × K) A ℂ) (b : B) : Matrix K A ℂ := Matrix.of fun e a => V (b, e) a

/-- The inclusion `|a⟩ ↦ |b, a⟩`. -/
def iota (b : B) : Matrix (B × A) A ℂ := Matrix.of fun p a => if p = (b, a) then 1 else 0

lemma Vb_eq (V : Matrix (B × K) A ℂ) (b : B) : Vb V b = VV V * iota (A := A) b := by
  ext e a
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a)]
  · simp [Vb, VV, iota]
  · intro p _ hp; simp [iota, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma comp_kraus (V : Matrix (B × K) A ℂ) (X : Op A) :
    stinespringComp V X = ∑ b, Vb V b * X * (Vb V b)ᴴ := by
  ext e e'
  simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Vb]

lemma kraus_sum_V (V : Matrix (B × K) A ℂ) (hV : Vᴴ * V = 1) :
    ∑ b, (Vb V b)ᴴ * Vb V b = 1 := by
  rw [← hV]
  ext a a'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Vb, Matrix.of_apply,
    Fintype.sum_prod_type]

lemma gram_entry (V : Matrix (B × K) A ℂ) (b b' : B) (a a' : A) :
    ((VV V)ᴴ * VV V) (b, a) (b', a') = stinespringMap V (Matrix.single a' a 1) b' b := by
  have h1 : ∀ e, (V * Matrix.single a' a (1 : ℂ)) (b', e) = fun y => if y = a then V (b', e) a' else 0 := by
    intro e; funext y
    rw [Matrix.mul_apply, Finset.sum_eq_single a']
    · by_cases hy : y = a
      · subst hy; simp [Matrix.single_apply]
      · simp [Matrix.single_apply, Ne.symm hy, hy]
    · intro x _ hx; simp [Matrix.single_apply, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.of_apply]
  simp only [Matrix.mul_apply (M := V * Matrix.single a' a (1 : ℂ)), h1, Matrix.conjTranspose_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, VV, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

lemma kill {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ)
    (G Gp : Matrix n n ℂ) (hG : Xᴴ * X = G) (h1 : Gpᴴ = Gp) (h2 : G * Gp * G = G) :
    X * Gp * G = X := by
  have hGh : Gᴴ = G := by rw [← hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  set Y := X - X * Gp * G with hY
  have hYh : Yᴴ = Xᴴ - G * Gp * Xᴴ := by
    rw [hY, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, hGh,
      Matrix.mul_assoc]
  have hYY : Yᴴ * Y = 0 := by
    rw [hYh, hY]
    have e : (Xᴴ - G * Gp * Xᴴ) * (X - X * Gp * G) = Xᴴ * X - Xᴴ * X * Gp * G -
        G * Gp * (Xᴴ * X) + G * Gp * (Xᴴ * X) * Gp * G := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [e, hG, h2, h2]
    abel
  have hY0 : Y = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hYY
  rw [hY, sub_eq_zero] at hY0
  exact hY0.symm

end Dil

section Degrade

variable {K : Type} [Fintype K] [DecidableEq K]

lemma sum_single_diag {n : Type} [Fintype n] [DecidableEq n] :
    ∑ e : n, Matrix.single e e (1 : ℂ) = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases h : x = y
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro e _ he; simp [Matrix.single_apply, he]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero; intro e _
    rw [Matrix.single_apply]
    split_ifs with h'
    · exact absurd (h'.1.symm.trans h'.2) h
    · rfl

lemma degrade_exists {k : ℕ} (V : Matrix (B × K) A ℂ) (V' : Matrix (B × Fin k) A ℂ)
    (hmap : ∀ X, stinespringMap V' X = stinespringMap V X) (i0 : Fin k) :
    ∃ W : SOp K (Fin k), IsChannel W ∧ ∀ X, W (stinespringComp V X) = stinespringComp V' X := by
  set G := (VV V)ᴴ * VV V with hGdef
  have hGG : (VV V')ᴴ * VV V' = G := by
    ext p q
    obtain ⟨b, a⟩ := p
    obtain ⟨b', a'⟩ := q
    rw [gram_entry, hGdef, gram_entry, hmap]
  have hGh : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  obtain ⟨hp1, hp2, hp3⟩ := pinv_facts G hGh
  set Gp := hermFun (fun x => x⁻¹) G with hGp
  set U : Matrix (Fin k) K ℂ := VV V' * Gp * (VV V)ᴴ with hU
  have hUV : U * VV V = VV V' := by
    rw [hU, Matrix.mul_assoc, ← hGdef]
    exact kill (VV V') G Gp hGG hp1 hp2
  set Pi_ : Matrix K K ℂ := VV V * Gp * (VV V)ᴴ with hPi
  have hUU : Uᴴ * U = Pi_ := by
    rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hp1]
    have e : VV V * (Gp * (VV V')ᴴ) * (VV V' * Gp * (VV V)ᴴ) =
        VV V * (Gp * ((VV V')ᴴ * VV V') * Gp) * (VV V)ᴴ := by simp only [Matrix.mul_assoc]
    rw [e, hGG, hp3]
  have hPiV : Pi_ * VV V = VV V := by
    rw [hPi, Matrix.mul_assoc, ← hGdef]
    exact kill (VV V) G Gp rfl hp1 hp2
  have hPih : Pi_ᴴ = Pi_ := by
    rw [hPi, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hp1, Matrix.mul_assoc]
  have hPiPi : Pi_ * Pi_ = Pi_ := by
    have e : Pi_ * Pi_ = VV V * (Gp * ((VV V)ᴴ * VV V) * Gp) * (VV V)ᴴ := by
      rw [hPi]; simp only [Matrix.mul_assoc]
    rw [e, ← hGdef, hp3]
  set P : Matrix K K ℂ := 1 - Pi_ with hP
  have hPV : P * VV V = 0 := by rw [hP, Matrix.sub_mul, Matrix.one_mul, hPiV, sub_self]
  have hPP : Pᴴ * P = P := by
    rw [hP, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPih, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPiPi]
    abel
  set Kf : Option K → Matrix (Fin k) K ℂ := fun m => match m with
    | none => U
    | some e => Matrix.single i0 e (1 : ℂ) * P with hKf
  have hK : ∑ m, (Kf m)ᴴ * Kf m = 1 := by
    rw [Fintype.sum_option]
    simp only [hKf]
    rw [hUU]
    have : ∀ e : K, (Matrix.single i0 e (1 : ℂ) * P)ᴴ * (Matrix.single i0 e (1 : ℂ) * P) =
        Pᴴ * Matrix.single e e (1 : ℂ) * P := by
      intro e
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
      have e2 : Pᴴ * Matrix.single e i0 (1 : ℂ) * (Matrix.single i0 e (1 : ℂ) * P) =
          Pᴴ * (Matrix.single e i0 (1 : ℂ) * Matrix.single i0 e (1 : ℂ)) * P := by simp only [Matrix.mul_assoc]
      rw [e2, Matrix.single_mul_single_same, mul_one]
    simp only [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_diag, Matrix.mul_one, hPP, hP]
    abel
  refine ⟨fun Y => ∑ m, Kf m * Y * (Kf m)ᴴ, kraus_channel Kf hK, fun X => ?_⟩
  rw [comp_kraus, comp_kraus]
  have hconj : ∀ L : Matrix (Fin k) K ℂ, L * (∑ b, Vb V b * X * (Vb V b)ᴴ) * Lᴴ =
      ∑ b, (L * Vb V b) * X * (L * Vb V b)ᴴ := by
    intro L
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [hconj]
  rw [Fintype.sum_option]
  have h0 : ∀ (e : K) (b : B), Kf (some e) * Vb V b = 0 := by
    intro e b
    simp only [hKf]
    rw [Vb_eq, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPV, Matrix.zero_mul, Matrix.mul_zero]
  have h1 : ∀ b : B, Kf none * Vb V b = Vb V' b := by
    intro b
    simp only [hKf]
    rw [Vb_eq, Vb_eq, ← Matrix.mul_assoc, hUV]
  simp only [h0, h1, Matrix.zero_mul, Matrix.conjTranspose_zero, Matrix.mul_zero,
    Finset.sum_const_zero, add_zero]

end Degrade

section PartB

variable {K : Type} [Fintype K] [DecidableEq K]

lemma comp_channel_V (V : Matrix (B × K) A ℂ) (hV : Vᴴ * V = 1) :
    IsChannel (stinespringComp V) := by
  have h := kraus_channel (fun b => Vb V b) (kraus_sum_V V hV)
  have e : stinespringComp V = fun X => ∑ b, Vb V b * X * (Vb V b)ᴴ := funext (comp_kraus V)
  rw [e]; exact h

lemma partB (V : Matrix (B × K) A ℂ) (hV : Vᴴ * V = 1) (hanti : IsAntidegradable (stinespringMap V)) :
    CompleteShadowing (stinespringComp V) (stinespringMap V) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · refine ⟨fun _ => 0, ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ => by simp, ?_, ?_⟩⟩
    · intro X
      have hX : X = 0 := Subsingleton.elim _ _
      subst hX
      ext b b'
      simp [hsAdj, stinespringMap, WildeQIT.partialTraceRight]
    · intro r ρ Y hρ hY
      exfalso
      have h := hρ.2
      have : ρ.trace = 0 := by simp [Matrix.trace]
      rw [this] at h
      exact zero_ne_one h
  · obtain ⟨k, V', hV', hmap, D, hD, hDc⟩ := hanti
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        subst h0
        obtain ⟨a⟩ := hA
        have := congrFun (congrFun hV' a) a
        simp [Matrix.mul_apply] at this
      · exact h0
    obtain ⟨W, hW, hWrel⟩ := degrade_exists V V' hmap ⟨0, hk⟩
    have hD' : IsChannel (fun Y => D (W Y)) := comp_channel W D hW hD
    have hrel : (fun X => (fun Y => D (W Y)) (stinespringComp V X)) = stinespringMap V := by
      funext X
      simp only
      rw [hWrel, hDc]
    have h := partA (stinespringComp V) (fun Y => D (W Y)) (comp_channel_V V hV) hD'
    rw [hrel] at h
    exact ⟨_, h⟩

end PartB

end PRAux

namespace S6Aux

lemma integral_invLogMean (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∫ t in (0 : ℝ)..1, 1 / (t * x + (1 - t) * y) = invLogMean x y := by
  unfold invLogMean
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have : ∀ t : ℝ, t * x + (1 - t) * x = x := by intro t; ring
    simp only [this]
    simp
  · rw [if_neg hxy]
    have e : ∀ t : ℝ, t * x + (1 - t) * y = y + (x - y) * t := by intro t; ring
    simp only [e]
    rw [intervalIntegral.integral_comp_add_mul (f := fun u => 1 / u) (sub_ne_zero.mpr hxy) y]
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
    simp only [one_div]
    rw [integral_inv_of_pos hy hx, Real.log_div hx.ne' hy.ne', smul_eq_mul]
    field_simp

variable {B : Type} [Fintype B] [DecidableEq B]

/-- `K_t = t L_σ + (1 - t) R_σ`. -/
def Kop (σ : Op B) (t : ℝ) (X : Op B) : Op B := (t : ℂ) • (σ * X) + ((1 - t : ℝ) : ℂ) • (X * σ)

/-- The inverse of `K_t` in an eigenbasis of `σ`. -/
noncomputable def Fop (σ : Op B) (hσ : σ.IsHermitian) (t : ℝ) (X : Op B) : Op B :=
  (hσ.eigenvectorUnitary : Op B) *
    (Matrix.of fun i j => (star (hσ.eigenvectorUnitary : Op B) * X * (hσ.eigenvectorUnitary : Op B)) i j /
      ((t * hσ.eigenvalues i + (1 - t) * hσ.eigenvalues j : ℝ) : ℂ)) *
    star (hσ.eigenvectorUnitary : Op B)

lemma spec (σ : Op B) (hσ : σ.IsHermitian) :
    σ = (hσ.eigenvectorUnitary : Op B) * diagonal (fun i => ((hσ.eigenvalues i : ℝ) : ℂ)) *
      star (hσ.eigenvectorUnitary : Op B) := by
  have := hσ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma denom_pos (σ : Op B) (hσ : σ.PosDef) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : B) :
    0 < t * hσ.1.eigenvalues i + (1 - t) * hσ.1.eigenvalues j := by
  have hi := hσ.eigenvalues_pos i
  have hj := hσ.eigenvalues_pos j
  obtain ⟨h0, h1⟩ := ht
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [hj]
  · have : 0 < t * hσ.1.eigenvalues i := mul_pos h hi
    have : 0 ≤ (1 - t) * hσ.1.eigenvalues j := mul_nonneg (by linarith) hj.le
    linarith

lemma KF (σ : Op B) (hσ : σ.PosDef) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (X : Op B) :
    Kop σ t (Fop σ hσ.1 t X) = X := by
  set U : Op B := (hσ.1.eigenvectorUnitary : Op B) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set d : B → ℂ := fun i => ((hσ.1.eigenvalues i : ℝ) : ℂ) with hd
  set M : Op B := Matrix.of fun i j => (star U * X * U) i j /
      ((t * hσ.1.eigenvalues i + (1 - t) * hσ.1.eigenvalues j : ℝ) : ℂ) with hM
  have hF : Fop σ hσ.1 t X = U * M * star U := rfl
  have hσ' : σ = U * diagonal d * star U := spec σ hσ.1
  have hDM : (t : ℂ) • (diagonal d * M) + ((1 - t : ℝ) : ℂ) • (M * diagonal d) = star U * X * U := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, hM, Matrix.of_apply, hd]
    have hne : ((t * hσ.1.eigenvalues i + (1 - t) * hσ.1.eigenvalues j : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (denom_pos σ hσ t ht i j).ne'
    field_simp
    push_cast
    ring
  unfold Kop
  rw [hF, hσ']
  have e1 : U * diagonal d * star U * (U * M * star U) = U * (diagonal d * M) * star U := by
    calc U * diagonal d * star U * (U * M * star U)
        = U * diagonal d * (star U * U) * M * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc U]
  have e2 : U * M * star U * (U * diagonal d * star U) = U * (M * diagonal d) * star U := by
    calc U * M * star U * (U * diagonal d * star U)
        = U * M * (star U * U) * diagonal d * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc U]
  rw [e1, e2]
  have e3 : (t : ℂ) • (U * (diagonal d * M) * star U) +
      ((1 - t : ℝ) : ℂ) • (U * (M * diagonal d) * star U) =
      U * ((t : ℂ) • (diagonal d * M) + ((1 - t : ℝ) : ℂ) • (M * diagonal d)) * star U := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e3, hDM]
  calc U * (star U * X * U) * star U = (U * star U) * X * (U * star U) := by
        simp only [Matrix.mul_assoc]
    _ = X := by rw [hU2, Matrix.one_mul, Matrix.mul_one]

lemma conj_re {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ((Aᴴ * B).trace).re = ((Bᴴ * A).trace).re := by
  have : Bᴴ * A = (Aᴴ * B)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [this, Matrix.trace_conjTranspose]
  simp

lemma Kself {E : Type} [Fintype E] [DecidableEq E] (ω : Op E) (hω : ω.IsHermitian) (t : ℝ)
    (A B : Op E) : (Aᴴ * Kop ω t B).trace = ((Kop ω t A)ᴴ * B).trace := by
  unfold Kop
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hω.eq,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  · rw [Matrix.mul_assoc]
  · congr 1
    calc (Aᴴ * (B * ω)).trace = ((B * ω) * Aᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (B * (ω * Aᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = ((ω * Aᴴ) * B).trace := Matrix.trace_mul_comm _ _

lemma Kpos {E : Type} [Fintype E] [DecidableEq E] (ω : Op E) (hω : ω.PosSemidef) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (A : Op E) : 0 ≤ (Aᴴ * Kop ω t A).trace.re := by
  unfold Kop
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  have h1 : 0 ≤ (Aᴴ * (ω * A)).trace.re := by
    rw [← Matrix.mul_assoc]
    exact (Complex.le_def.mp (hω.conjTranspose_mul_mul_same A).trace_nonneg).1
  have h2 : 0 ≤ (Aᴴ * (A * ω)).trace.re := by
    have : (Aᴴ * (A * ω)).trace = (A * ω * Aᴴ).trace := Matrix.trace_mul_comm _ _
    rw [this]
    exact (Complex.le_def.mp (hω.mul_mul_conjTranspose_same A).trace_nonneg).1
  obtain ⟨ht0, ht1⟩ := ht
  have := mul_nonneg ht0 (by simpa using h1)
  have := mul_nonneg (sub_nonneg.mpr ht1) (by simpa using h2)
  nlinarith

lemma Klin {E : Type} [Fintype E] [DecidableEq E] (ω : Op E) (t : ℝ) (A B : Op E) :
    Kop ω t (A - B) = Kop ω t A - Kop ω t B := by
  unfold Kop
  simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  abel

lemma hs_identity {E : Type} [Fintype E] [DecidableEq E] (J : SOp B E) (h : IsCLinear J)
    (V : Op B) (Y : Op E) : (Vᴴ * hsAdj J Y).trace = ((J V)ᴴ * Y).trace := by
  have hX : V = ∑ a, ∑ a', V a a' • (Matrix.single a a' (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single V]
    simp [Matrix.smul_single]
  have hexp : J V = ∑ a, ∑ a', V a a' • J (Matrix.single a a' 1) := by
    let L : Op B →ₗ[ℂ] Op E := { toFun := J, map_add' := h.1, map_smul' := h.2 }
    calc J V = L V := rfl
      _ = L (∑ a, ∑ a', V a a' • (Matrix.single a a' (1 : ℂ))) := by rw [← hX]
      _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [map_sum]
          refine Finset.sum_congr rfl (fun a' _ => ?_)
          rw [map_smul]; rfl
  have tcm : ∀ {m n : Type} [Fintype m] [Fintype n] (P Q : Matrix m n ℂ),
      (Pᴴ * Q).trace = ∑ k, ∑ i, star (P k i) * Q k i := by
    intro m n _ _ P Q
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [tcm, tcm, hexp]
  simp only [hsAdj, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  have sum4 : ∀ (F : B → B → E → E → ℂ),
      ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
    intro F
    calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
      _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
      _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  rw [sum4]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))))
  ring

lemma inv_ineq {E : Type} [Fintype E] [DecidableEq E] (σ : Op B) (ω : Op E) (hσ : σ.PosDef)
    (hω : ω.PosDef) (J : SOp B E) (hJ : IsCLinear J) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (H : ∀ Y : Op B, ((J Y)ᴴ * Kop ω t (J Y)).trace.re ≤ (Yᴴ * Kop σ t Y).trace.re) (Z : Op E) :
    ((hsAdj J Z)ᴴ * Fop σ hσ.1 t (hsAdj J Z)).trace.re ≤ (Zᴴ * Fop ω hω.1 t Z).trace.re := by
  set w := Fop σ hσ.1 t (hsAdj J Z) with hw
  have hKw : Kop σ t w = hsAdj J Z := KF σ hσ t ht _
  set FZ := Fop ω hω.1 t Z with hFZ
  set u := FZ - J w with hu
  have hpos := Kpos ω hω.posSemidef t ht u
  have hKu : Kop ω t u = Z - Kop ω t (J w) := by rw [hu, Klin, hFZ, KF ω hω t ht Z]
  rw [hKu] at hpos
  have hexp : (uᴴ * (Z - Kop ω t (J w))).trace = (FZᴴ * Z).trace - (FZᴴ * Kop ω t (J w)).trace -
      ((J w)ᴴ * Z).trace + ((J w)ᴴ * Kop ω t (J w)).trace := by
    rw [hu, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    ring
  rw [hexp] at hpos
  have t1 : (FZᴴ * Z).trace.re = (Zᴴ * FZ).trace.re := conj_re FZ Z
  have t2 : (FZᴴ * Kop ω t (J w)).trace = (Zᴴ * J w).trace := by
    rw [Kself ω hω.1 t FZ (J w), hFZ, KF ω hω t ht Z]
  have t2' : (Zᴴ * J w).trace.re = ((J w)ᴴ * Z).trace.re := conj_re Z (J w)
  have t3 : ((J w)ᴴ * Z).trace = (wᴴ * Kop σ t w).trace := by rw [hKw, hs_identity J hJ w Z]
  have t4 := H w
  have t5 : (wᴴ * Kop σ t w).trace.re = ((hsAdj J Z)ᴴ * w).trace.re := by
    rw [hKw]; exact conj_re w (hsAdj J Z)
  simp only [Complex.add_re, Complex.sub_re] at hpos
  rw [t1, t2, t2', t3] at hpos
  rw [← t5]
  linarith

lemma trace_F_re (σ : Op B) (hσ : σ.IsHermitian) (t : ℝ) (X : Op B) :
    (Xᴴ * Fop σ hσ t X).trace.re =
      ∑ i, ∑ j, Complex.normSq ((star (hσ.eigenvectorUnitary : Op B) * X *
        (hσ.eigenvectorUnitary : Op B)) i j) / (t * hσ.eigenvalues i + (1 - t) * hσ.eigenvalues j) := by
  set U : Op B := (hσ.eigenvectorUnitary : Op B) with hU
  set Xt := star U * X * U with hXt
  set M : Op B := Matrix.of fun i j => Xt i j /
      ((t * hσ.eigenvalues i + (1 - t) * hσ.eigenvalues j : ℝ) : ℂ) with hM
  have hF : Fop σ hσ t X = U * M * star U := rfl
  have e1 : (Xᴴ * (U * M * star U)).trace = (Xtᴴ * M).trace := by
    have : Xtᴴ = star U * Xᴴ * U := by
      rw [hXt, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [this]
    calc (Xᴴ * (U * M * star U)).trace = ((Xᴴ * U * M) * star U).trace := by
          simp only [Matrix.mul_assoc]
      _ = (star U * (Xᴴ * U * M)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hF, e1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hM,
    Matrix.of_apply]
  rw [Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  set d := t * hσ.eigenvalues j + (1 - t) * hσ.eigenvalues i
  have : star (Xt j i) * (Xt j i / (d : ℂ)) = ((Complex.normSq (Xt j i) / d : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  rw [this, Complex.ofReal_re]

lemma bkm_integral (σ : Op B) (hσ : σ.PosDef) (X : Op B) (hX : X.IsHermitian) :
    IntervalIntegrable (fun t => (Xᴴ * Fop σ hσ.1 t X).trace.re) MeasureTheory.volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (Xᴴ * Fop σ hσ.1 t X).trace.re = bkm σ X := by
  set U : Op B := (hσ.1.eigenvectorUnitary : Op B) with hU
  set Xt := star U * X * U with hXt
  set p := hσ.1.eigenvalues with hp
  have hfun : (fun t => (Xᴴ * Fop σ hσ.1 t X).trace.re) =
      fun t => ∑ i, ∑ j, Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j) := by
    funext t; exact trace_F_re σ hσ.1 t X
  have hint : ∀ i j, IntervalIntegrable (fun t : ℝ => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
      MeasureTheory.volume 0 1 := by
    intro i j
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (denom_pos σ hσ t ht i j).ne'
  have hcont : ∀ i j, ContinuousOn (fun t : ℝ => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
      (Set.uIcc 0 1) := by
    intro i j
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (denom_pos σ hσ t ht i j).ne'
  rw [hfun]
  refine ⟨?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_finset_sum; intro i _
    apply continuousOn_finset_sum; intro j _
    exact hcont i j
  · have hint2 : ∀ i ∈ (Finset.univ : Finset B), IntervalIntegrable
        (fun t : ℝ => ∑ j, Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
        MeasureTheory.volume 0 1 := by
      intro i _
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_finset_sum; intro j _
      exact hcont i j
    rw [intervalIntegral.integral_finsetSum
      (f := fun i (t : ℝ) => ∑ j, Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j)) hint2]
    unfold bkm
    rw [dif_pos hσ.1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_finsetSum
      (f := fun j (t : ℝ) => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j))
      (fun j _ => hint i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : (fun t : ℝ => Complex.normSq (Xt i j) / (t * p i + (1 - t) * p j)) =
        fun t => Complex.normSq (Xt i j) * (1 / (t * p i + (1 - t) * p j)) := by
      funext t; ring
    rw [e, intervalIntegral.integral_const_mul,
      integral_invLogMean (p i) (p j) (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)]
    have hXth : Xt j i = star (Xt i j) := by
      have hh : Xtᴴ = Xt := by
        rw [hXt, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.eq,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have := congrFun (congrFun hh j) i
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    change Complex.normSq (Xt i j) * invLogMean (p i) (p j) =
      invLogMean (p i) (p j) * (Xt i j * Xt j i).re
    rw [hXth, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    ring

lemma hsAdj_adj {E : Type} [Fintype E] [DecidableEq E] (D : SOp B E) (hD : IsAdjPres D) :
    IsAdjPres (hsAdj D) := by
  intro Z
  ext a a'
  simp only [hsAdj, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  have hu : ∀ b b' : E, D (Matrix.single a' a 1) b b' = star (D (Matrix.single a a' 1) b' b) := by
    intro b b'
    have : Matrix.single a' a (1 : ℂ) = (Matrix.single a a' 1)ᴴ := by
      rw [Matrix.conjTranspose_single, star_one]
    rw [this, hD, Matrix.conjTranspose_apply]
  simp only [hu]
  rw [Finset.sum_comm]

lemma hyp_K {E : Type} [Fintype E] [DecidableEq E] (σ : Op B) (ω : Op E) (J : SOp B E)
    (hJadj : IsAdjPres J)
    (hdom : ∀ Y : Op B, ((J Y)ᴴ * ω * J Y).trace.re ≤ (Yᴴ * σ * Y).trace.re)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (Y : Op B) :
    ((J Y)ᴴ * Kop ω t (J Y)).trace.re ≤ (Yᴴ * Kop σ t Y).trace.re := by
  have expand : ∀ {C : Type} [Fintype C] [DecidableEq C] (θ A : Op C),
      (Aᴴ * Kop θ t A).trace.re = t * (Aᴴ * θ * A).trace.re + (1 - t) * (A * θ * Aᴴ).trace.re := by
    intro C _ _ θ A
    unfold Kop
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    have e1 : (Aᴴ * (θ * A)).trace = (Aᴴ * θ * A).trace := by rw [Matrix.mul_assoc]
    have e2 : (Aᴴ * (A * θ)).trace = (A * θ * Aᴴ).trace := Matrix.trace_mul_comm _ _
    rw [e1, e2]
  rw [expand, expand]
  have h1 := hdom Y
  have h2 : (J Y * ω * (J Y)ᴴ).trace.re ≤ (Y * σ * Yᴴ).trace.re := by
    have := hdom Yᴴ
    rw [hJadj, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at this
    exact this
  obtain ⟨ht0, ht1⟩ := ht
  have := mul_le_mul_of_nonneg_left h1 ht0
  have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht1)
  linarith

end S6Aux


namespace S5Aux

open S4Aux PRAux S6Aux

variable {A B E R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

lemma s6_core (σ : Op B) (ω : Op E) (hσ : σ.PosDef) (hω : ω.PosDef) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J)
    (hdom : ∀ Y : Op B, ((J Y)ᴴ * ω * J Y).trace.re ≤ (Yᴴ * σ * Y).trace.re) :
    ∀ Z : Op E, Z.IsHermitian → bkm σ (hsAdj J Z) ≤ bkm ω Z := by
  intro Z hZ
  have hJZ : (hsAdj J Z).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← S6Aux.hsAdj_adj J hJadj Z, hZ.eq]
  obtain ⟨i1, e1⟩ := bkm_integral σ hσ (hsAdj J Z) hJZ
  obtain ⟨i2, e2⟩ := bkm_integral ω hω Z hZ
  rw [← e1, ← e2]
  apply intervalIntegral.integral_mono_on zero_le_one i1 i2
  intro t ht
  exact inv_ineq σ ω hσ hω J hJlin t ht (hyp_K σ ω J hJadj hdom t ht) Z

lemma ampR_one_quad (N : SOp A B) (hN : IsCLinear N) (v : R × B → ℂ) :
    star v ⬝ᵥ (ampR N (1 : Op (R × A)) *ᵥ v) =
      ∑ s, star (fun b => v (s, b)) ⬝ᵥ (N 1 *ᵥ fun b => v (s, b)) := by
  have hblk : ∀ s t : R, S4Aux.blk (1 : Op (R × A)) s t = if s = t then 1 else 0 := by
    intro s t
    ext a a'
    by_cases h : s = t
    · subst h; simp [S4Aux.blk, Matrix.one_apply]
    · simp [S4Aux.blk, Matrix.one_apply, h]
  have happ : ∀ (x y : R × B), ampR N (1 : Op (R × A)) x y = if x.1 = y.1 then N 1 x.2 y.2 else 0 := by
    intro x y
    rw [S4Aux.ampR_apply, hblk]
    split_ifs
    · rfl
    · rw [S4Aux.map_zero' N hN]; rfl
  simp only [dotProduct, Matrix.mulVec, happ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
  congr 1
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    apply Finset.sum_eq_zero; intro b' _
    simp [Ne.symm ht]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ampR_one_posdef (N : SOp A B) (hN : IsChannel N) (hN1 : (N 1).PosDef) :
    (ampR (R := R) N (1 : Op (R × A))).PosDef := by
  have hherm : (ampR (R := R) N (1 : Op (R × A))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← S4Aux.ampR_adj N (PRAux.channel_adj N hN), Matrix.conjTranspose_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm (fun v hv => ?_)
  rw [ampR_one_quad N hN.1 v]
  obtain ⟨⟨s0, b0⟩, hs0⟩ : ∃ x, v x ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hnn : ∀ s, 0 ≤ star (fun b => v (s, b)) ⬝ᵥ (N 1 *ᵥ fun b => v (s, b)) :=
    fun s => hN1.posSemidef.dotProduct_mulVec_nonneg _
  have hpos : 0 < star (fun b => v (s0, b)) ⬝ᵥ (N 1 *ᵥ fun b => v (s0, b)) := by
    apply hN1.dotProduct_mulVec_pos
    intro h
    exact hs0 (congrFun h b0)
  calc (0 : ℂ) < star (fun b => v (s0, b)) ⬝ᵥ (N 1 *ᵥ fun b => v (s0, b)) := hpos
    _ ≤ ∑ s, star (fun b => v (s, b)) ⬝ᵥ (N 1 *ᵥ fun b => v (s, b)) :=
        Finset.single_le_sum (fun s _ => hnn s) (Finset.mem_univ s0)

lemma ampR_posdef (N : SOp A B) (hN : IsChannel N) (hN1 : (N 1).PosDef) (ρ : Op (R × A))
    (hρ : ρ.PosDef) (hne : Nonempty (R × A)) : (ampR N ρ).PosDef := by
  obtain ⟨i0, hi0⟩ := Finite.exists_min hρ.1.eigenvalues
  set c := hρ.1.eigenvalues i0 with hc
  have hcpos : 0 < c := hρ.eigenvalues_pos i0
  have hpsd : (ρ - (c : ℂ) • (1 : Op (R × A))).PosSemidef := by
    set U : Op (R × A) := (hρ.1.eigenvectorUnitary : Op (R × A)) with hU
    have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
    have hρ' := S6Aux.spec ρ hρ.1
    have e : ρ - (c : ℂ) • (1 : Op (R × A)) =
        U * diagonal (fun i => (((hρ.1.eigenvalues i - c : ℝ)) : ℂ)) * star U := by
      conv_lhs => rw [hρ']
      rw [← hU2]
      have : diagonal (fun i => (((hρ.1.eigenvalues i - c : ℝ)) : ℂ)) =
          diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ)) - (c : ℂ) • 1 := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.diagonal_apply_ne _ h, h]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [e, Matrix.star_eq_conjTranspose]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hi0 i))
  have hsplit : ampR N ρ = (c : ℂ) • ampR N (1 : Op (R × A)) +
      ampR N (ρ - (c : ℂ) • (1 : Op (R × A))) := by
    rw [← (S4Aux.ampR_lin N hN.1).2, ← (S4Aux.ampR_lin N hN.1).1]
    congr 1; abel
  rw [hsplit]
  apply Matrix.PosDef.add_posSemidef
  · exact (ampR_one_posdef N hN hN1).smul (by exact_mod_cast hcpos)
  · exact PRAux.cp_transport N hN.2.1 _ hpsd

end S5Aux

open S5Aux S4Aux PRAux S6Aux in
/-- **Theorem S5** (BKM domination from complete shadowing; arXiv:2607.24693v3, p. S9). Let
`N : A → B` and `M : A → E` be finite-dimensional quantum channels with `N(1_A) ≻ 0` and
`M(1_A) ≻ 0` (S38). If `M` provides complete observable shadowing of `N`, then `M ⪰_cBKM N` (S39). -/
theorem solution {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (N : SOp A B) (M : SOp A E) (hN : IsChannel N) (hM : IsChannel M)
    (hN1 : (N 1).PosDef) (hM1 : (M 1).PosDef) (hsh : CompleteShadowing M N) :
    CBKM M N := by
  obtain ⟨J, hsh⟩ := hsh
  have hJlin := hsh.1
  have hJadj := hsh.2.1
  have hJ := hsh.2.2.1
  intro r ρ hρ X hX hX0
  have hne : Nonempty (Fin r × A) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have hσ : (ampR N ρ).PosDef := ampR_posdef N hN hN1 ρ hρ.1 hne
  have hω : (ampR M ρ).PosDef := ampR_posdef M hM hM1 ρ hρ.1 hne
  have hdom : ∀ Y : Op (Fin r × B), ((ampR J Y)ᴴ * ampR M ρ * ampR J Y).trace.re ≤
      (Yᴴ * ampR N ρ * Y).trace.re :=
    fun Y => S4Aux.imp12 N M J hN hM hJlin hJadj hsh r ρ Y hρ.1.posSemidef
  have hMX : (ampR M X).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← S4Aux.ampR_adj M (PRAux.channel_adj M hM), hX.eq]
  have hcore := s6_core (ampR N ρ) (ampR M ρ) hσ hω (ampR J) (S4Aux.ampR_lin J hJlin)
    (fun Y => S4Aux.ampR_adj J hJadj Y) hdom (ampR M X) hMX
  rw [S4Aux.hsAdj_ampR J hJlin, S4Aux.ampR_comp] at hcore
  have hN' : (fun Y => hsAdj J (M Y)) = N := funext hJ
  rw [hN'] at hcore
  exact hcore
