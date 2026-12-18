-- Prove2me | solution 1 for ShadowIncapacity.claim_physical_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:53:38.456701+00:00
-- url     : https://prove2.me/submissions/4aa56be5-b0ad-4998-8c49-78f775ced457

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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

open PRAux in
/-- **Unnumbered claim of Section 2** (arXiv:2607.24693v3, p. 3). (a) If `N = D ∘ M` for a
physical channel `D`, then `J = D†` (Hilbert–Schmidt adjoint) satisfies both conditions of complete
observable shadowing (it is a shadow map for `M` and `N`). (b) In particular, every antidegradable
channel `N` is completely shadowed by its complement `N^c` (for every isometric extension). -/
theorem solution :
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] (M : SOp A E) (D : SOp E B),
      IsChannel M → IsChannel D → IsShadowMap M (fun X => D (M X)) (hsAdj D)) ∧
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] (V : Matrix (B × E) A ℂ),
      Vᴴ * V = 1 → IsAntidegradable (stinespringMap V) →
      CompleteShadowing (stinespringComp V) (stinespringMap V)) := by
  refine ⟨fun M D hM hD => partA M D hM hD, fun V hV hanti => partB V hV hanti⟩
