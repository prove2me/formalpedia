-- Prove2me | solution 1 for DHRUniq.concentration_dilution
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T18:46:53.021531+00:00
-- url     : https://prove2.me/submissions/7350c4c1-b85b-4ff0-8193-9c7e4e631af7

import Mathlib
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_7e.hex_ec.Def_DHRUniq_IsSchmidtDecomp
import Definitions.hex_40.hex_d4.Def_DHRUniq_IsMaxEntRep
import Definitions.hex_f9.hex_76.Def_DHRUniq_IsLQCC
import Definitions.hex_85.hex_95.Def_DHRUniq_truncatedState
import Definitions.hex_fc.hex_89.Def_WildeQIT_EntManip_entEntropy
import Definitions.hex_d0.hex_6e.Def_WildeQIT_EntManip_tensorPowVec
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Theorems.hex_32.hex_37.Thm_DHRUniq_nielsen_theorem
import Theorems.hex_0a.hex_63.Thm_DHRUniq_lemma_15

open Matrix Kronecker
open scoped ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT.EntManip (entEntropy tensorPowVec)
open DHRUniq

private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]

private lemma pureState_isDensityOperator {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    WildeQIT.IsDensityOperator (pureState v) := by
  refine ⟨?_, ?_⟩
  · have h : pureState v = (Matrix.of (fun (_ : Unit) (x : ι) => star (v x)))ᴴ *
        Matrix.of (fun (_ : Unit) (x : ι) => star (v x)) := by
      ext x y; simp [pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : ∀ x : ι, v x * star (v x) = star (v x) * v x := fun x => mul_comm _ _
    simp_rw [h1]
    exact isUnitVec_sum_star_mul hv

private lemma isUnitVec_tensorPowVec {a b : Type} [Fintype a] [Fintype b]
    {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) (n : ℕ) : IsUnitVec (tensorPowVec ψ n) := by
  unfold IsUnitVec tensorPowVec
  have hnorm : ∀ z : (Fin n → a) × (Fin n → b),
      ‖∏ i : Fin n, ψ (z.1 i, z.2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (z.1 i, z.2 i)‖ ^ 2 := by
    intro z
    rw [norm_prod, Finset.prod_pow]
  simp_rw [hnorm]
  let eqv : (Fin n → a × b) ≃ (Fin n → a) × (Fin n → b) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eqv.sum_comp]
  have hsimp : ∀ f : Fin n → a × b,
      ∏ i : Fin n, ‖ψ ((eqv f).1 i, (eqv f).2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (f i)‖ ^ 2 := by
    intro f; rfl
  simp_rw [hsimp]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (z : a × b) => ‖ψ z‖ ^ 2)]
  simp only [show ∑ z : a × b, ‖ψ z‖ ^ 2 = 1 from hψ, Finset.prod_const_one]

private lemma schmidtDecomp_sum_weights {ι a b : Type} [Fintype ι] [DecidableEq ι]
    [Fintype a] [Fintype b] {ψ : a × b → ℂ} {p : ι → ℝ} {e : ι → a → ℂ} {f : ι → b → ℂ}
    (hψ : IsUnitVec ψ) (hS : IsSchmidtDecomp ψ p e f) : ∑ i : ι, p i = 1 := by
  rcases hS with ⟨hp_nn, he, hf, hψ_eq⟩
  have hsum : ∑ z : a × b, star (ψ z) * ψ z = ∑ i : ι, (p i : ℂ) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y, star (ψ (x, y)) * ψ (x, y) =
        ∑ i : ι, ∑ j : ι,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (star (e i x) * e j x) * (star (f i y) * f j y) := by
      intro x y
      rw [hψ_eq x y, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hterm]
    trans ∑ i : ι, ∑ j : ι,
        ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
          (∑ x : a, star (e i x) * e j x) * (∑ y : b, star (f i y) * f j y)
    · trans ∑ x : a, ∑ i : ι, ∑ j : ι, ∑ y : b,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (star (e i x) * e j x) * (star (f i y) * f j y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp_rw [he _ _, hf _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ j : ι,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (if i = j then (1 : ℂ) else 0) * (if i = j then (1 : ℂ) else 0) =
          if j = i then (p i : ℂ) else 0 := by
        intro j
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte, mul_one]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn j)]
        · have hne : i ≠ j := Ne.symm hij
          simp [hij, hne]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [isUnitVec_sum_star_mul hψ, ← Complex.ofReal_sum] at hsum
  exact_mod_cast hsum.symm

private lemma lqccFamily_comp_aux {a b x y : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {n₁ : ℕ} {ι₁ : Type} [Fintype ι₁]
    {K₁ : ι₁ → Matrix (x × y) (a × b) ℂ}
    (hK₁ : LQCCFamily a b n₁ x y ι₁ K₁)
    {n₂ : ℕ} {a' b' ι₂ : Type} [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    {K₂ : ι₂ → Matrix (a' × b') (x × y) ℂ}
    (hK₂ : LQCCFamily x y n₂ a' b' ι₂ K₂) :
    ∃ (ι' : Type) (_ : Fintype ι') (K' : ι' → Matrix (a' × b') (a × b) ℂ) (π : ι' → ι₂),
      LQCCFamily a b (n₁ + n₂) a' b' ι' K' ∧
      ∀ (j : ι₂) (σ : Matrix (a × b) (a × b) ℂ),
        K₂ j * (∑ i, K₁ i * σ * (K₁ i)ᴴ) * (K₂ j)ᴴ =
          open Classical in ∑ t ∈ Finset.univ.filter (fun t => π t = j), K' t * σ * (K' t)ᴴ := by
  induction hK₂ with
  | start =>
    refine ⟨ι₁, inferInstance, K₁, fun _ => (), hK₁, ?_⟩
    intro j σ
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    have hj : j = () := rfl
    subst hj
    simp
  | @round n x₀ y₀ ι₀ x' y' _ _ _ _ _ _ _ _ K₀ hK₀ KA KB V W hV hW ih =>
    rcases ih with ⟨ι', hFin', K', π, hFam', hFiber⟩
    let : Fintype ι' := hFin'
    let V' : ι' → Fin KA → Matrix x' x₀ ℂ := fun t i => V (π t) i
    let W' : ι' × Fin KA → Fin KB → Matrix y' y₀ ℂ := fun p j => W (π p.1, p.2) j
    have hV' : ∀ t : ι', ∑ i : Fin KA, (V' t i)ᴴ * V' t i = 1 := fun t => hV (π t)
    have hW' : ∀ p : ι' × Fin KA, ∑ j : Fin KB, (W' p j)ᴴ * W' p j = 1 := fun p => hW (π p.1, p.2)
    let K'' : (ι' × Fin KA) × Fin KB → Matrix (x' × y') (a × b) ℂ :=
      fun t => ((1 : Matrix x' x' ℂ) ⊗ₖ W' t.1 t.2) *
        ((V' t.1.1 t.1.2 ⊗ₖ (1 : Matrix y₀ y₀ ℂ)) * K' t.1.1)
    have hFam'' : LQCCFamily a b (n₁ + (n + 1)) x' y' ((ι' × Fin KA) × Fin KB) K'' :=
      LQCCFamily.round hFam' KA KB V' W' hV' hW'
    let π' : (ι' × Fin KA) × Fin KB → (ι₀ × Fin KA) × Fin KB :=
      fun t => ((π t.1.1, t.1.2), t.2)
    refine ⟨(ι' × Fin KA) × Fin KB, inferInstance, K'', π', hFam'', ?_⟩
    intro ⟨⟨h₀, i₀⟩, j₀⟩ σ
    classical
    let A : Matrix (x' × y') (x₀ × y₀) ℂ :=
      ((1 : Matrix x' x' ℂ) ⊗ₖ W (h₀, i₀) j₀) * (V h₀ i₀ ⊗ₖ (1 : Matrix y₀ y₀ ℂ))
    have hLHS : (((1 : Matrix x' x' ℂ) ⊗ₖ W (h₀, i₀) j₀) *
        ((V h₀ i₀ ⊗ₖ (1 : Matrix y₀ y₀ ℂ)) * K₀ h₀)) *
        (∑ i, K₁ i * σ * (K₁ i)ᴴ) *
        (((1 : Matrix x' x' ℂ) ⊗ₖ W (h₀, i₀) j₀) *
          ((V h₀ i₀ ⊗ₖ (1 : Matrix y₀ y₀ ℂ)) * K₀ h₀))ᴴ =
        A * (K₀ h₀ * (∑ i, K₁ i * σ * (K₁ i)ᴴ) * (K₀ h₀)ᴴ) * Aᴴ := by
      simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hLHS, hFiber h₀ σ, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcollapse : ∀ t : ι',
        ∑ i : Fin KA, ∑ j : Fin KB,
          (if π' ((t, i), j) = ((h₀, i₀), j₀) then K'' ((t, i), j) * σ * (K'' ((t, i), j))ᴴ else 0) =
        if π t = h₀ then A * (K' t * σ * (K' t)ᴴ) * Aᴴ else 0 := by
      intro t
      have hcond : ∀ (i : Fin KA) (j : Fin KB),
          (π' ((t, i), j) = ((h₀, i₀), j₀)) ↔ (π t = h₀ ∧ i = i₀ ∧ j = j₀) := by
        intro i j; simp [π', Prod.ext_iff, and_assoc]
      by_cases ht : π t = h₀
      · simp only [ht, ↓reduceIte]
        have hstep1 : ∀ i : Fin KA,
            ∑ j : Fin KB, (if π' ((t, i), j) = ((h₀, i₀), j₀) then
                K'' ((t, i), j) * σ * (K'' ((t, i), j))ᴴ else 0) =
              if i = i₀ then K'' ((t, i₀), j₀) * σ * (K'' ((t, i₀), j₀))ᴴ else 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            have : ∀ j : Fin KB, (if π' ((t, i), j) = ((h₀, i), j₀) then
                K'' ((t, i), j) * σ * (K'' ((t, i), j))ᴴ else 0) =
                if j = j₀ then K'' ((t, i), j₀) * σ * (K'' ((t, i), j₀))ᴴ else 0 := by
              intro j
              by_cases hj : j = j₀
              · subst hj; simp [π', ht]
              · simp [π', ht, hj]
            simp_rw [this]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            have : π' ((t, i), j) ≠ ((h₀, i₀), j₀) := by simp [π', hi]
            simp [this]
        simp_rw [hstep1]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hK''_eq : K'' ((t, i₀), j₀) = A * K' t := by
          simp only [K'', V', W', A, ht, Matrix.mul_assoc]
        rw [hK''_eq]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · simp only [ht, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have : π' ((t, i), j) ≠ ((h₀, i₀), j₀) := by simp [π', ht]
        simp [this]
    exact Finset.sum_congr rfl fun t _ => by convert (hcollapse t).symm

private lemma isLQCC_comp {a b x y a' b' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    {Λ₁ : Matrix (a × b) (a × b) ℂ → Matrix (x × y) (x × y) ℂ}
    {Λ₂ : Matrix (x × y) (x × y) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h₁ : IsLQCC Λ₁) (h₂ : IsLQCC Λ₂) : IsLQCC (fun σ => Λ₂ (Λ₁ σ)) := by
  rcases h₁ with ⟨n₁, ι₁, hF₁, K₁, hn₁, hFam₁, hEq₁⟩
  rcases h₂ with ⟨n₂, ι₂, hF₂, K₂, hn₂, hFam₂, hEq₂⟩
  let : Fintype ι₁ := hF₁
  let : Fintype ι₂ := hF₂
  rcases lqccFamily_comp_aux hFam₁ hFam₂ with ⟨ι', hF', K', π, hFam', hFiber⟩
  let : Fintype ι' := hF'
  refine ⟨n₁ + n₂, ι', hF', K', Nat.add_pos_left hn₁ n₂, hFam', ?_⟩
  intro σ
  dsimp only
  rw [hEq₂ (Λ₁ σ), hEq₁ σ]
  classical
  simp_rw [hFiber _ σ]
  exact Finset.sum_fiberwise Finset.univ π (fun t => K' t * σ * (K' t)ᴴ)

private lemma exists_LQCC_embed_subspace {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {M : ℕ} (u : Fin M → A → ℂ) (v : Fin M → B → ℂ)
    (hu : IsOrthonormalFamily u) (hv : IsOrthonormalFamily v) :
    ∃ Λ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ → Matrix (A × B) (A × B) ℂ,
      IsLQCC Λ ∧ ∀ c : Fin M → ℂ,
        Λ (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then c p.1 else 0)) =
          pureState (fun z : A × B => ∑ k : Fin M, c k * u k z.1 * v k z.2) := by
  let V : Unit → Fin 1 → Matrix A (Fin M) ℂ := fun _ _ => Matrix.of (fun x i => u i x)
  let W : Unit × Fin 1 → Fin 1 → Matrix B (Fin M) ℂ := fun _ _ => Matrix.of (fun y j => v j y)
  have hV : ∀ h : Unit, ∑ i : Fin 1, (V h i)ᴴ * V h i = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu i j
  have hW : ∀ h : Unit × Fin 1, ∑ j : Fin 1, (W h j)ᴴ * W h j = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hv i j
  let K : (Unit × Fin 1) × Fin 1 → Matrix (A × B) (Fin M × Fin M) ℂ :=
    fun t => ((1 : Matrix A A ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) *
        (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ))
  have hFam : LQCCFamily (Fin M) (Fin M) 1 A B ((Unit × Fin 1) × Fin 1) K :=
    LQCCFamily.round LQCCFamily.start 1 1 V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin 1) × Fin 1, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  intro c
  let ψM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then c p.1 else 0
  have hK_vec : K (((), 0), 0) *ᵥ ψM = fun z : A × B => ∑ k : Fin M, c k * u k z.1 * v k z.2 := by
    ext ⟨x, y⟩
    have hK_e : ∀ p : Fin M × Fin M, K (((), 0), 0) (x, y) p = u p.1 x * v p.2 y := by
      intro p
      simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V, W, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    simp only [Matrix.mulVec, dotProduct, hK_e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ψM, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.default_eq_zero]
  ext z₁ z₂
  have hmul : (K (((), 0), 0) * pureState ψM * (K (((), 0), 0))ᴴ) z₁ z₂ =
      (K (((), 0), 0) *ᵥ ψM) z₁ * star ((K (((), 0), 0) *ᵥ ψM) z₂) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mulVec, dotProduct]
    calc ∑ j, (∑ j₁, K (((), 0), 0) z₁ j₁ * (ψM j₁ * star (ψM j))) *
            star (K (((), 0), 0) z₂ j)
      _ = ∑ j, ∑ j₁, (K (((), 0), 0) z₁ j₁ * ψM j₁) *
            star (K (((), 0), 0) z₂ j * ψM j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
      _ = ∑ j₁, ∑ j, (K (((), 0), 0) z₁ j₁ * ψM j₁) *
            star (K (((), 0), 0) z₂ j * ψM j) := Finset.sum_comm
      _ = (∑ j₁, K (((), 0), 0) z₁ j₁ * ψM j₁) *
            star (∑ j, K (((), 0), 0) z₂ j * ψM j) := by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
  rw [hmul, hK_vec]
  rfl

private lemma exists_LQCC_proj_subspace {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {M : ℕ} (hM : 0 < M)
    (u : Fin M → A → ℂ) (v : Fin M → B → ℂ)
    (hu : IsOrthonormalFamily u) (hv : IsOrthonormalFamily v) :
    ∃ Λ : Matrix (A × B) (A × B) ℂ → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ,
      IsLQCC Λ ∧ ∀ c : Fin M → ℂ,
        Λ (pureState (fun z : A × B => ∑ k : Fin M, c k * u k z.1 * v k z.2)) =
          pureState (fun p : Fin M × Fin M => if p.1 = p.2 then c p.1 else 0) := by
  let Pe : Matrix A A ℂ := Matrix.of (fun x₁ x₂ => ∑ i : Fin M, u i x₁ * star (u i x₂))
  let Qe : Matrix A A ℂ := 1 - Pe
  let Pf : Matrix B B ℂ := Matrix.of (fun y₁ y₂ => ∑ i : Fin M, v i y₁ * star (v i y₂))
  let Qf : Matrix B B ℂ := 1 - Pf
  have hPe_herm : Peᴴ = Pe := by
    ext x₁ x₂; simp [Pe, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPe_idem : Pe * Pe = Pe := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Pe, Matrix.of_apply]
    have h1 : ∀ x : A, (∑ i : Fin M, u i x₁ * star (u i x)) * (∑ j : Fin M, u j x * star (u j x₂)) =
        ∑ i : Fin M, ∑ j : Fin M, u i x₁ * star (u j x₂) * (star (u i x) * u j x) := by
      intro x; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin M, ∑ x : A, u i x₁ * star (u j x₂) * (star (u i x) * u j x) =
        u i x₁ * star (u j x₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, hu i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQe_sq : Qeᴴ * Qe = Qe := by
    have hQh : Qeᴴ = Qe := by simp [Qe, hPe_herm]
    rw [hQh]
    simp only [Qe, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPe_idem, sub_self, sub_zero]
  have hQe_ann : ∀ (x₀ : A) (j : Fin M), ∑ x : A, Qe x₀ x * u j x = 0 := by
    intro x₀ j
    simp only [Qe, Matrix.sub_apply, Matrix.one_apply, Pe, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ x : A, (∑ i : Fin M, u i x₀ * star (u i x)) * u j x =
        ∑ i : Fin M, u i x₀ * (star (u i x) * u j x) := by
      intro x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin M, ∑ x : A, u i x₀ * (star (u i x) * u j x) =
        u i x₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, hu i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  have hPf_herm : Pfᴴ = Pf := by
    ext y₁ y₂; simp [Pf, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPf_idem : Pf * Pf = Pf := by
    ext y₁ y₂
    simp only [Matrix.mul_apply, Pf, Matrix.of_apply]
    have h1 : ∀ y : B, (∑ i : Fin M, v i y₁ * star (v i y)) * (∑ j : Fin M, v j y * star (v j y₂)) =
        ∑ i : Fin M, ∑ j : Fin M, v i y₁ * star (v j y₂) * (star (v i y) * v j y) := by
      intro y; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin M, ∑ y : B, v i y₁ * star (v j y₂) * (star (v i y) * v j y) =
        v i y₁ * star (v j y₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, hv i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQf_sq : Qfᴴ * Qf = Qf := by
    have hQh : Qfᴴ = Qf := by simp [Qf, hPf_herm]
    rw [hQh]
    simp only [Qf, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPf_idem, sub_self, sub_zero]
  have hQf_ann : ∀ (y₀ : B) (j : Fin M), ∑ y : B, Qf y₀ y * v j y = 0 := by
    intro y₀ j
    simp only [Qf, Matrix.sub_apply, Matrix.one_apply, Pf, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ y : B, (∑ i : Fin M, v i y₀ * star (v i y)) * v j y =
        ∑ i : Fin M, v i y₀ * (star (v i y) * v j y) := by
      intro y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin M, ∑ y : B, v i y₀ * (star (v i y) * v j y) =
        v i y₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, hv i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  let i0 : Fin M := ⟨0, hM⟩
  let KA := Fintype.card (Option A)
  let KB := Fintype.card (Option B)
  let eqA : Fin KA ≃ Option A := (Fintype.equivFin (Option A)).symm
  let eqB : Fin KB ≃ Option B := (Fintype.equivFin (Option B)).symm
  let Vopt : Option A → Matrix (Fin M) A ℂ
    | none => Matrix.of (fun i x => star (u i x))
    | some x₀ => Matrix.of (fun i x => if i = i0 then Qe x₀ x else 0)
  let Wopt : Option B → Matrix (Fin M) B ℂ
    | none => Matrix.of (fun j y => star (v j y))
    | some y₀ => Matrix.of (fun j y => if j = i0 then Qf y₀ y else 0)
  let V : Unit → Fin KA → Matrix (Fin M) A ℂ := fun _ k => Vopt (eqA k)
  let W : Unit × Fin KA → Fin KB → Matrix (Fin M) B ℂ := fun _ l => Wopt (eqB l)
  have hV : ∀ h : Unit, ∑ k : Fin KA, (V h k)ᴴ * V h k = 1 := by
    intro _
    simp only [V]
    rw [eqA.sum_comp (fun o => (Vopt o)ᴴ * Vopt o), Fintype.sum_option]
    ext x₁ x₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Vopt, Matrix.of_apply, star_star]
    have hcomp : ∑ x₀ : A, ∑ i : Fin M,
        star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
        (Qeᴴ * Qe) x₁ x₂ := by
      have hterm : ∀ x₀ : A, ∑ i : Fin M,
          star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
          star (Qe x₀ x₁) * Qe x₀ x₂ := by
        intro x₀
        have : ∀ i : Fin M,
            star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
              if i = i0 then star (Qe x₀ x₁) * Qe x₀ x₂ else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]; rfl
    rw [hcomp, hQe_sq]
    change Pe x₁ x₂ + (1 - Pe) x₁ x₂ = (1 : Matrix A A ℂ) x₁ x₂
    simp
  have hW : ∀ h : Unit × Fin KA, ∑ l : Fin KB, (W h l)ᴴ * W h l = 1 := by
    intro _
    simp only [W]
    rw [eqB.sum_comp (fun o => (Wopt o)ᴴ * Wopt o), Fintype.sum_option]
    ext y₁ y₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Wopt, Matrix.of_apply, star_star]
    have hcomp : ∑ y₀ : B, ∑ j : Fin M,
        star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
        (Qfᴴ * Qf) y₁ y₂ := by
      have hterm : ∀ y₀ : B, ∑ j : Fin M,
          star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
          star (Qf y₀ y₁) * Qf y₀ y₂ := by
        intro y₀
        have : ∀ j : Fin M,
            star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
              if j = i0 then star (Qf y₀ y₁) * Qf y₀ y₂ else 0 := by
          intro j; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]; rfl
    rw [hcomp, hQf_sq]
    change Pf y₁ y₂ + (1 - Pf) y₁ y₂ = (1 : Matrix B B ℂ) y₁ y₂
    simp
  let K : (Unit × Fin KA) × Fin KB → Matrix (Fin M × Fin M) (A × B) ℂ :=
    fun t => ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix B B ℂ)) * (1 : Matrix (A × B) (A × B) ℂ))
  have hFam : LQCCFamily A B 1 (Fin M) (Fin M) ((Unit × Fin KA) × Fin KB) K :=
    LQCCFamily.round LQCCFamily.start KA KB V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  intro c
  let ψ : A × B → ℂ := fun z => ∑ k : Fin M, c k * u k z.1 * v k z.2
  let ψM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then c p.1 else 0
  have hK_vec : ∀ (k : Fin KA) (l : Fin KB),
      K (((), k), l) *ᵥ ψ = if eqA k = none ∧ eqB l = none then ψM else 0 := by
    intro k l
    have hK_e : ∀ (p : Fin M × Fin M) (z : A × B),
        K (((), k), l) p z = Vopt (eqA k) p.1 z.1 * Wopt (eqB l) p.2 z.2 := by
      intro p z
      simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V, W]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, hK_e]
    rw [Fintype.sum_prod_type]
    have hfact : ∑ x : A, ∑ y : B, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
        ∑ m : Fin M, c m *
          (∑ x : A, Vopt (eqA k) i x * u m x) * (∑ y : B, Wopt (eqB l) j y * v m y) := by
      have h1 : ∀ x y, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
          ∑ m : Fin M, c m * (Vopt (eqA k) i x * u m x) * (Wopt (eqB l) j y * v m y) := by
        intro x y; simp only [ψ, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [h1]
      trans ∑ x : A, ∑ m : Fin M, ∑ y : B,
          c m * (Vopt (eqA k) i x * u m x) * (Wopt (eqB l) j y * v m y)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfact]
    cases hA : eqA k with
    | some x₀ =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, Pi.zero_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ∑ x : A, Vopt (some x₀) i x * u m x = 0 := by
        simp only [Vopt, Matrix.of_apply]
        by_cases hi : i = i0
        · simp [hi, hQe_ann x₀ m]
        · simp [hi]
      rw [h0, mul_zero, zero_mul]
    | none =>
      cases hB : eqB l with
      | some y₀ =>
        simp only [reduceCtorEq, and_false, ↓reduceIte, Pi.zero_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        have h0 : ∑ y : B, Wopt (some y₀) j y * v m y = 0 := by
          simp only [Wopt, Matrix.of_apply]
          by_cases hj : j = i0
          · simp [hj, hQf_ann y₀ m]
          · simp [hj]
        rw [h0, mul_zero]
      | none =>
        simp only [and_self, ↓reduceIte]
        have hA' : ∀ m : Fin M, ∑ x : A, Vopt none i x * u m x = if i = m then 1 else 0 :=
          fun m => by simpa [Vopt] using hu i m
        have hB' : ∀ m : Fin M, ∑ y : B, Wopt none j y * v m y = if j = m then 1 else 0 :=
          fun m => by simpa [Wopt] using hv j m
        simp_rw [hA', hB']
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ψM]
        by_cases hij : i = j <;> simp [hij]
  have hK_pure : ∀ (k : Fin KA) (l : Fin KB),
      K (((), k), l) * pureState ψ * (K (((), k), l))ᴴ =
        if eqA k = none ∧ eqB l = none then pureState ψM else 0 := by
    intro k l
    ext p₁ p₂
    have hmul : (K (((), k), l) * pureState ψ * (K (((), k), l))ᴴ) p₁ p₂ =
        (K (((), k), l) *ᵥ ψ) p₁ * star ((K (((), k), l) *ᵥ ψ) p₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct]
      calc ∑ j, (∑ j₁, K (((), k), l) p₁ j₁ * (ψ j₁ * star (ψ j))) *
              star (K (((), k), l) p₂ j)
        _ = ∑ j, ∑ j₁, (K (((), k), l) p₁ j₁ * ψ j₁) *
              star (K (((), k), l) p₂ j * ψ j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
        _ = ∑ j₁, ∑ j, (K (((), k), l) p₁ j₁ * ψ j₁) *
              star (K (((), k), l) p₂ j * ψ j) := Finset.sum_comm
        _ = (∑ j₁, K (((), k), l) p₁ j₁ * ψ j₁) *
              star (∑ j, K (((), k), l) p₂ j * ψ j) := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hK_vec k l]
    split_ifs <;> simp [pureState, Matrix.vecMulVec_apply]
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  change ∑ k : Fin KA, ∑ l : Fin KB, K (((), k), l) * pureState ψ * (K (((), k), l))ᴴ = pureState ψM
  simp_rw [hK_pure]
  have hinner : ∀ k : Fin KA,
      ∑ l : Fin KB, (if eqA k = none ∧ eqB l = none then pureState ψM else 0) =
        if eqA k = none then pureState ψM else 0 := by
    intro k
    rw [eqB.sum_comp (fun o => if eqA k = none ∧ o = none then pureState ψM else 0),
      Fintype.sum_option]
    by_cases hk : eqA k = none <;> simp [hk]
  simp_rw [hinner]
  rw [eqA.sum_comp (fun o => if o = none then pureState ψM else 0), Fintype.sum_option]
  simp

private lemma list_ofFn_take_sum {M : ℕ} (f : Fin M → ℝ) (k : ℕ) (hk : k ≤ M) :
    ((List.ofFn f).take k).sum = ∑ i : Fin k, f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  have htake : (List.ofFn f).take k = List.ofFn (fun i : Fin k => f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i h1 h2
      simp
  rw [htake, List.sum_ofFn]

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) (ε : ℝ) (hε : 0 < ε)
    (hεS : ε < min (entEntropy ψ / 2) (1 / 2)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
      (e : ι → (Fin n → a) → ℂ) (f : ι → (Fin n → b) → ℂ) (TYP : Finset ι),
      IsSchmidtDecomp (tensorPowVec ψ n) p e f →
      (∀ i ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (entEntropy ψ + ε))) ≤ p i ∧
        p i ≤ (2 : ℝ) ^ (-((n : ℝ) * (entEntropy ψ - ε)))) →
      1 - ε ≤ ∑ i ∈ TYP, p i →
      (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (entEntropy ψ + ε)) →
      ∃ (da db : ℕ) (Pa Pb : (Fin n → a) × (Fin n → b) → ℂ)
        (Λ Λ' : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
          Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ),
        IsMaxEntRep da Pa ∧ IsMaxEntRep db Pb ∧ IsLQCC Λ ∧ IsLQCC Λ' ∧
        Λ (pureState (truncatedState TYP p e f)) = pureState Pa ∧
        |Real.logb 2 da / n - entEntropy ψ| < ε + 2 / n ∧
        Λ' (pureState Pb) = pureState (truncatedState TYP p e f) ∧
        |Real.logb 2 db / n - entEntropy ψ| < ε + 1 / n := by
  set S := entEntropy ψ
  have hε_half : ε < 1 / 2 := (lt_min_iff.mp hεS).2
  have hε_S2 : ε < S / 2 := (lt_min_iff.mp hεS).1
  have hS_sub_pos : 0 < S - ε := by linarith
  refine ⟨max 1 (Nat.ceil (2 / (S - ε))), ?_⟩
  intro n hn ι _ _ p e f TYP hSchmidt hTYP_bounds hTYP_sum hTYP_card
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge_ceil : 2 / (S - ε) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnSe : 2 ≤ (n : ℝ) * (S - ε) := by
    have := (div_le_iff₀ hS_sub_pos).mp hn_ge_ceil
    linarith
  set p_tot : ℝ := ∑ i ∈ TYP, p i
  have hp_tot_gt_half : 1 / 2 < p_tot := by linarith
  have hp_tot_pos : 0 < p_tot := by linarith
  have hp_sum_all : ∑ i : ι, p i = 1 :=
    schmidtDecomp_sum_weights (isUnitVec_tensorPowVec hψ n) hSchmidt
  have hp_tot_le_one : p_tot ≤ 1 := by
    calc p_tot = ∑ i ∈ TYP, p i := rfl
      _ ≤ ∑ i : ι, p i := Finset.sum_le_univ_sum_of_nonneg hSchmidt.1
      _ = 1 := hp_sum_all
  have hM_lower : p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) ≤ (TYP.card : ℝ) := by
    have hsum_le : p_tot ≤ (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) := by
      calc p_tot = ∑ i ∈ TYP, p i := rfl
        _ ≤ ∑ _i ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) :=
            Finset.sum_le_sum fun i hi => (hTYP_bounds i hi).2
        _ = (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := Real.rpow_pos_of_pos two_pos _
    have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hpow_pos)
    rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hx_gt_two : 2 < p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hnSe
    nlinarith
  let M : ℕ := TYP.card
  have hM_pos : 0 < M := by
    have : (2 : ℝ) < (M : ℝ) := lt_of_lt_of_le hx_gt_two hM_lower
    exact_mod_cast (show (0 : ℝ) < (M : ℝ) by linarith)
  let da : ℕ := Nat.floor (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)))
  let db : ℕ := M
  have hda_ge_two : 2 ≤ da := Nat.le_floor (le_of_lt hx_gt_two)
  have hda_pos : 0 < da := by omega
  have hda_le_M : da ≤ M := by
    have h1 : (da : ℝ) ≤ p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
      Nat.floor_le (by linarith)
    exact_mod_cast le_trans h1 hM_lower
  -- Sort TYP by decreasing weights q_i = p_i / p_tot
  let enum : Fin M ≃ { i : ι // i ∈ TYP } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe TYP)).symm
  let q0 : Fin M → ℝ := fun k => p (enum k).1 / p_tot
  let perm : Equiv.Perm (Fin M) := Tuple.sort (fun k => OrderDual.toDual (q0 k))
  let q : Fin M → ℝ := fun k => q0 (perm k)
  let u : Fin M → (Fin n → a) → ℂ := fun k => e (enum (perm k)).1
  let v : Fin M → (Fin n → b) → ℂ := fun k => f (enum (perm k)).1
  have hq_anti : Antitone q := fun i j hij =>
    OrderDual.ofDual_le_ofDual.mp (Tuple.monotone_sort (fun k => OrderDual.toDual (q0 k)) hij)
  have hq_nn : ∀ k : Fin M, 0 ≤ q k := fun k => div_nonneg (hSchmidt.1 _) (le_of_lt hp_tot_pos)
  have hq_sum : ∑ k : Fin M, q k = 1 := by
    simp only [q]
    rw [Equiv.sum_comp perm q0]
    simp only [q0, ← Finset.sum_div]
    rw [enum.sum_comp (fun x : { i : ι // i ∈ TYP } => p x.1), Finset.sum_coe_sort TYP p]
    exact div_self (ne_of_gt hp_tot_pos)
  have hq_le_inv_da : ∀ k : Fin M, q k ≤ 1 / (da : ℝ) := by
    intro k
    have hpi : p (enum (perm k)).1 ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) :=
      (hTYP_bounds _ (enum (perm k)).2).2
    have hda_le : (da : ℝ) ≤ p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
      Nat.floor_le (by linarith)
    have hda_posR : (0 : ℝ) < da := Nat.cast_pos.mpr hda_pos
    calc q k = p (enum (perm k)).1 / p_tot := rfl
      _ ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) / p_tot :=
          div_le_div_of_nonneg_right hpi (le_of_lt hp_tot_pos)
      _ = (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)))⁻¹ := by
          rw [Real.rpow_neg two_pos.le, div_eq_mul_inv, mul_inv, mul_comm]
      _ ≤ (da : ℝ)⁻¹ :=
          inv_anti₀ hda_posR hda_le
      _ = 1 / (da : ℝ) := (one_div _).symm
  have hu_orth : IsOrthonormalFamily u := by
    intro i j
    have := hSchmidt.2.1 (enum (perm i)).1 (enum (perm j)).1
    have hiff : ((enum (perm i)).1 = (enum (perm j)).1) ↔ i = j := by
      constructor
      · intro h; exact perm.injective (enum.injective (Subtype.ext h))
      · intro h; subst h; rfl
    simpa [u, hiff] using this
  have hv_orth : IsOrthonormalFamily v := by
    intro i j
    have := hSchmidt.2.2.1 (enum (perm i)).1 (enum (perm j)).1
    have hiff : ((enum (perm i)).1 = (enum (perm j)).1) ↔ i = j := by
      constructor
      · intro h; exact perm.injective (enum.injective (Subtype.ext h))
      · intro h; subst h; rfl
    simpa [v, hiff] using this
  -- Express truncatedState TYP p e f in terms of u, v, q
  have htrunc_eq : truncatedState TYP p e f =
      fun z => ∑ k : Fin M, (Real.sqrt (q k) : ℂ) * u k z.1 * v k z.2 := by
    ext ⟨x, y⟩
    simp only [truncatedState]
    rw [Finset.mul_sum]
    change ∑ i ∈ TYP, (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (p i) : ℂ) * e i x * f i y) = _
    rw [← Finset.sum_coe_sort TYP (fun i =>
      (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (p i) : ℂ) * e i x * f i y))]
    rw [← enum.sum_comp, ← Equiv.sum_comp perm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsqrt : (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * (Real.sqrt (p (enum (perm k)).1) : ℂ) =
        (Real.sqrt (q k) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_div (hSchmidt.1 _), div_eq_inv_mul]
    calc (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (p (enum (perm k)).1) : ℂ) * u k x * v k y)
      _ = ((((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * (Real.sqrt (p (enum (perm k)).1) : ℂ)) * u k x * v k y := by
            ring
      _ = (Real.sqrt (q k) : ℂ) * u k x * v k y := by rw [hsqrt]
  -- Define Pa and Pb
  let Pa : (Fin n → a) × (Fin n → b) → ℂ := fun z =>
    ∑ k : Fin da, (Real.sqrt (1 / (da : ℝ)) : ℂ) *
      u ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩ z.1 *
      v ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩ z.2
  let Pb : (Fin n → a) × (Fin n → b) → ℂ := fun z =>
    ∑ k : Fin db, (Real.sqrt (1 / (db : ℝ)) : ℂ) * u k z.1 * v k z.2
  have hPa_rep : IsMaxEntRep da Pa := by
    refine ⟨hda_pos, fun k => u ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩,
      fun k => v ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩, fun _ => by positivity, ?_, ?_, ?_⟩
    · intro i j
      have := hu_orth ⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩
      have hiff : (⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ : Fin M) =
          ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      simpa [hiff] using this
    · intro i j
      have := hv_orth ⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩
      have hiff : (⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ : Fin M) =
          ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      simpa [hiff] using this
    · intro x y; rfl
  have hPb_rep : IsMaxEntRep db Pb :=
    ⟨hM_pos, u, v, fun _ => by positivity, hu_orth, hv_orth, fun _ _ => rfl⟩
  -- Build Λ_in and Λ_out between (Fin n → a) × (Fin n → b) and Fin M × Fin M
  rcases exists_LQCC_proj_subspace hM_pos u v hu_orth hv_orth with ⟨Λ_in, hΛ_in, hΛ_in_eq⟩
  rcases exists_LQCC_embed_subspace u v hu_orth hv_orth with ⟨Λ_out, hΛ_out, hΛ_out_eq⟩
  -- Build Λ_mid on Fin M × Fin M via Nielsen's theorem
  let r : Fin M → ℝ := fun k => if k.val < da then 1 / (da : ℝ) else 0
  let ΨM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (q p.1) : ℂ) else 0
  let ΦM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (r p.1) : ℂ) else 0
  let std : Fin M → Fin M → ℂ := fun i x => if x = i then 1 else 0
  have hstd : IsOrthonormalFamily std := by
    intro i j
    simp only [std]
    have : ∀ x : Fin M, star (if x = i then (1 : ℂ) else 0) * (if x = j then 1 else 0) =
        if x = i then (if i = j then 1 else 0) else 0 := by
      intro x; by_cases hx : x = i
      · rw [hx]; by_cases hij : i = j <;> simp [hij]
      · simp [hx]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hΨM_unit : IsUnitVec ΨM := by
    unfold IsUnitVec
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin M, ∑ j : Fin M, ‖ΨM (i, j)‖ ^ 2 = q i := by
      intro i
      have h2 : ∀ j : Fin M, ‖ΨM (i, j)‖ ^ 2 = if i = j then q i else 0 := by
        intro j; simp only [ΨM]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (hq_nn j)]
        · simp [hij]
      simp_rw [h2]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [h1]
    exact hq_sum
  have hr_nn : ∀ k : Fin M, 0 ≤ r k := fun k => by
    simp only [r]; split_ifs <;> positivity
  have hr_sum : ∑ k : Fin M, r k = 1 := by
    have hsplit : ∑ k : Fin M, r k = ∑ _k : Fin da, (1 / (da : ℝ)) := by
      have : ∑ k : Fin M, (if k.val < da then (1 / (da : ℝ)) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < da), (1 / (da : ℝ)) := by
        rw [Finset.sum_filter]
      rw [this, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hcard : (Finset.univ.filter (fun k : Fin M => k.val < da)).card = da := by
        let f_emb : Fin da ↪ Fin M :=
          ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩, fun a b h => Fin.ext (by simpa using h)⟩
        have hEq : Finset.univ.filter (fun k : Fin M => k.val < da) = Finset.univ.map f_emb := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
          constructor
          · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hcard
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hda_pos))]
  have hΦM_unit : IsUnitVec ΦM := by
    unfold IsUnitVec
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin M, ∑ j : Fin M, ‖ΦM (i, j)‖ ^ 2 = r i := by
      intro i
      have h2 : ∀ j : Fin M, ‖ΦM (i, j)‖ ^ 2 = if i = j then r i else 0 := by
        intro j; simp only [ΦM]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (hr_nn j)]
        · simp [hij]
      simp_rw [h2]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [h1]
    exact hr_sum
  have hΨM_S : IsSchmidtDecomp ΨM q std std := by
    refine ⟨hq_nn, hstd, hstd, fun x y => ?_⟩
    simp only [ΨM, std, mul_ite, mul_one, mul_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hΦM_S : IsSchmidtDecomp ΦM r std std := by
    refine ⟨hr_nn, hstd, hstd, fun x y => ?_⟩
    simp only [ΦM, std, mul_ite, mul_one, mul_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hr_anti : Antitone r := by
    intro i j hij
    simp only [r]
    by_cases hj : j.val < da
    · have hi : i.val < da := lt_of_le_of_lt hij hj
      simp [hi, hj]
    · by_cases hi : i.val < da
      · simp only [hi, hj, ↓reduceIte]; positivity
      · simp [hi, hj]
  have hMaj : Majorizes (List.ofFn r) (List.ofFn q) := by
    intro k hk
    simp only [List.length_ofFn, min_self] at hk
    rw [list_ofFn_take_sum q k hk, list_ofFn_take_sum r k hk]
    by_cases hkda : k ≤ da
    · have hr_part : ∑ i : Fin k, r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
          ∑ _i : Fin k, (1 / (da : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [r, lt_of_lt_of_le i.isLt hkda]
      rw [hr_part]
      exact Finset.sum_le_sum fun i _ => hq_le_inv_da _
    · push Not at hkda
      have hr_ge_one : 1 ≤ ∑ i : Fin k, r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
        let g_emb : Fin da ↪ Fin k :=
          ⟨fun j => ⟨j.val, lt_trans j.isLt hkda⟩, fun a b h => Fin.ext (by simpa using h)⟩
        have h1 : ∑ j : Fin da, r ⟨(g_emb j).val, lt_of_lt_of_le (g_emb j).isLt hk⟩ ≤
            ∑ i : Fin k, r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
          rw [← Finset.sum_map Finset.univ g_emb (fun i : Fin k => r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)]
          exact Finset.sum_le_univ_sum_of_nonneg fun i => hr_nn _
        have h2 : ∑ j : Fin da, r ⟨(g_emb j).val, lt_of_lt_of_le (g_emb j).isLt hk⟩ = 1 := by
          have : ∀ j : Fin da, r ⟨(g_emb j).val, lt_of_lt_of_le (g_emb j).isLt hk⟩ = 1 / (da : ℝ) := by
            intro j
            have hlt : (g_emb j).val < da := j.isLt
            simp [r, hlt]
          simp_rw [this]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hda_pos))]
        linarith
      have hq_le_one : ∑ i : Fin k, q ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ≤ 1 := by
        let g_emb : Fin k ↪ Fin M :=
          ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun a b h => Fin.ext (by simpa using h)⟩
        calc ∑ i : Fin k, q ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          _ = ∑ i ∈ Finset.univ.map g_emb, q i := (Finset.sum_map Finset.univ g_emb q).symm
          _ ≤ ∑ i : Fin M, q i := Finset.sum_le_univ_sum_of_nonneg hq_nn
          _ = 1 := hq_sum
      linarith
  rcases (DHRUniq.nielsen_theorem M (Fintype.card_fin M) (Fintype.card_fin M)
      std std q r ΨM ΦM hΨM_unit hΦM_unit hΨM_S hΦM_S hq_anti hr_anti).mpr hMaj
    with ⟨Λ_mid, hΛ_mid, hΛ_mid_eq⟩
  -- Build Λ'_mid on Fin M × Fin M via lemma_15
  have hPbM_rep : IsMaxEntRep M (fun p : Fin M × Fin M => if p.1 = p.2 then ((Real.sqrt (1 / (M : ℝ)) : ℝ) : ℂ) else 0) := by
    refine ⟨hM_pos, std, std, fun _ => by positivity, hstd, hstd, fun x y => ?_⟩
    simp only [std, mul_ite, mul_one, mul_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  let e0 : Fin M → ℂ := fun i => if i = ⟨0, hM_pos⟩ then 1 else 0
  have he0 : IsUnitVec e0 := by
    unfold IsUnitVec e0
    have : ∀ i : Fin M, ‖if i = (⟨0, hM_pos⟩ : Fin M) then (1 : ℂ) else 0‖ ^ 2 =
        if i = ⟨0, hM_pos⟩ then (1 : ℝ) else 0 := by intro i; split_ifs <;> simp
    simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases DHRUniq.lemma_15 M (Fintype.card_fin M) (pureState ΨM)
      (pureState_isDensityOperator hΨM_unit) e0 e0 he0 he0 _ hPbM_rep
    with ⟨_, Λ'_mid, _, hΛ'_mid, _, hΛ'_mid_eq⟩
  -- Compose Λ and Λ'
  let Λ : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
      Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
    fun σ => Λ_out (Λ_mid (Λ_in σ))
  let Λ' : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
      Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
    fun σ => Λ_out (Λ'_mid (Λ_in σ))
  have hΛ_lqcc : IsLQCC Λ := isLQCC_comp (isLQCC_comp hΛ_in hΛ_mid) hΛ_out
  have hΛ'_lqcc : IsLQCC Λ' := isLQCC_comp (isLQCC_comp hΛ_in hΛ'_mid) hΛ_out
  have hPa_eq_out : (fun z : (Fin n → a) × (Fin n → b) =>
      ∑ k : Fin M, (Real.sqrt (r k) : ℂ) * u k z.1 * v k z.2) = Pa := by
    ext ⟨x, y⟩
    simp only [Pa, r]
    let f_emb : Fin da ↪ Fin M :=
      ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hsplit : ∑ k : Fin M, (Real.sqrt (if k.val < da then 1 / (da : ℝ) else 0) : ℂ) * u k x * v k y =
        ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < da),
          (Real.sqrt (1 / (da : ℝ)) : ℂ) * u k x * v k y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    have hEq : Finset.univ.filter (fun k : Fin M => k.val < da) = Finset.univ.map f_emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      constructor
      · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hEq, Finset.sum_map]
    rfl
  have hΛ_act : Λ (pureState (truncatedState TYP p e f)) = pureState Pa := by
    simp only [Λ]
    rw [htrunc_eq, hΛ_in_eq (fun k => (Real.sqrt (q k) : ℂ))]
    change Λ_out (Λ_mid (pureState ΨM)) = pureState Pa
    rw [hΛ_mid_eq]
    change Λ_out (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then (Real.sqrt (r p.1) : ℂ) else 0)) = pureState Pa
    rw [hΛ_out_eq (fun k => (Real.sqrt (r k) : ℂ)), hPa_eq_out]
  have hΛ'_act : Λ' (pureState Pb) = pureState (truncatedState TYP p e f) := by
    simp only [Λ']
    rw [hΛ_in_eq (fun _ => (Real.sqrt (1 / (db : ℝ)) : ℂ))]
    change Λ_out (Λ'_mid (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then ((Real.sqrt (1 / (M : ℝ)) : ℝ) : ℂ) else 0))) = _
    rw [hΛ'_mid_eq]
    change Λ_out (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then (Real.sqrt (q p.1) : ℂ) else 0)) = _
    rw [hΛ_out_eq (fun k => (Real.sqrt (q k) : ℂ)), ← htrunc_eq]
  -- Logarithm bounds for da and db
  have hda_bound : |Real.logb 2 (da : ℝ) / (n : ℝ) - S| < ε + 2 / (n : ℝ) := by
    have hda_posR : (0 : ℝ) < da := Nat.cast_pos.mpr hda_pos
    have hda_le : (da : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
      calc (da : ℝ) ≤ p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := Nat.floor_le (by linarith)
        _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
            mul_le_mul_of_nonneg_right hp_tot_le_one (Real.rpow_pos_of_pos two_pos _).le
        _ = (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := one_mul _
    have hlog_upper : Real.logb 2 (da : ℝ) ≤ (n : ℝ) * (S - ε) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two hda_posR hda_le
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    have hda_gt : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 2) < (da : ℝ) := by
      have hfl : p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) - 1 < (da : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε))) / 2 <
          p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) - 1 := by linarith
      have hpow : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 2) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
        rw [Real.rpow_sub two_pos]; norm_num; ring
      rw [hpow]
      have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) <
          (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε))) / 2 := by
        have hpos := Real.rpow_pos_of_pos two_pos ((n : ℝ) * (S - ε))
        nlinarith
      linarith
    have hlog_lower : (n : ℝ) * (S - ε) - 2 < Real.logb 2 (da : ℝ) := by
      have h1 := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos two_pos _) hda_gt
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    rw [abs_lt]
    constructor
    · have := (lt_div_iff₀ hn_pos).mpr (show ((S - ε - 2 / (n : ℝ)) * (n : ℝ)) < Real.logb 2 (da : ℝ) by
        have : (S - ε - 2 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (S - ε) - 2 := by
          field_simp [ne_of_gt hn_pos]
        linarith)
      linarith
    · have hdiv : Real.logb 2 (da : ℝ) / (n : ℝ) ≤ S - ε :=
        (div_le_iff₀ hn_pos).mpr (by linarith)
      have h2n : 0 < 2 / (n : ℝ) := div_pos two_pos hn_pos
      linarith
  have hdb_bound : |Real.logb 2 (db : ℝ) / (n : ℝ) - S| < ε + 1 / (n : ℝ) := by
    have hdb_posR : (0 : ℝ) < db := Nat.cast_pos.mpr hM_pos
    have hlog_upper : Real.logb 2 (db : ℝ) ≤ (n : ℝ) * (S + ε) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two hdb_posR hTYP_card
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    have hdb_gt : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 1) < (db : ℝ) := by
      have hpow : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 1) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
        rw [Real.rpow_sub two_pos]; norm_num; ring
      rw [hpow]
      have hpos := Real.rpow_pos_of_pos two_pos ((n : ℝ) * (S - ε))
      have hlt : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) <
          p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by nlinarith
      exact lt_of_lt_of_le hlt hM_lower
    have hlog_lower : (n : ℝ) * (S - ε) - 1 < Real.logb 2 (db : ℝ) := by
      have h1 := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos two_pos _) hdb_gt
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    rw [abs_lt]
    constructor
    · have := (lt_div_iff₀ hn_pos).mpr (show ((S - ε - 1 / (n : ℝ)) * (n : ℝ)) < Real.logb 2 (db : ℝ) by
        have : (S - ε - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (S - ε) - 1 := by
          field_simp [ne_of_gt hn_pos]
        linarith)
      linarith
    · have hdiv : Real.logb 2 (db : ℝ) / (n : ℝ) ≤ S + ε :=
        (div_le_iff₀ hn_pos).mpr (by linarith)
      have h1n : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
      linarith
  exact ⟨da, db, Pa, Pb, Λ, Λ', hPa_rep, hPb_rep, hΛ_lqcc, hΛ'_lqcc,
    hΛ_act, hda_bound, hΛ'_act, hdb_bound⟩
