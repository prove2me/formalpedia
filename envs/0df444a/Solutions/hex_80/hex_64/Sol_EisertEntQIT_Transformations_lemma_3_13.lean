-- Prove2me | solution 1 for EisertEntQIT.Transformations.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:34:05.46604+00:00
-- url     : https://prove2.me/submissions/018086a4-a59f-48ad-9fdb-0ac0f151e4db

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker
open EisertEntQIT.Transformations
open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

namespace H12

/-- product function -/
def pw {a b : Type} (u : a → ℂ) (v : b → ℂ) : a × b → ℂ := fun p => u p.1 * v p.2

def SepM {a b : Type} (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (u : K → a → ℂ) (v : K → b → ℂ),
    ρ = ∑ k, Matrix.vecMulVec (pw (u k) (v k)) (star (pw (u k) (v k)))

lemma sepM_zero {a b : Type} : SepM (0 : Matrix (a × b) (a × b) ℂ) :=
  ⟨Empty, inferInstance, fun k => k.elim, fun k => k.elim, by simp⟩

lemma sepM_add {a b : Type} {ρ σ : Matrix (a × b) (a × b) ℂ} (h1 : SepM ρ) (h2 : SepM σ) :
    SepM (ρ + σ) := by
  obtain ⟨K, _, u, v, rfl⟩ := h1
  obtain ⟨K', _, u', v', rfl⟩ := h2
  exact ⟨K ⊕ K', inferInstance, Sum.elim u u', Sum.elim v v', by simp [Fintype.sum_sum_type]⟩

lemma sepM_sum {a b : Type} {I : Type} (s : Finset I) (f : I → Matrix (a × b) (a × b) ℂ)
    (h : ∀ i ∈ s, SepM (f i)) : SepM (∑ i ∈ s, f i) :=
  Finset.sum_induction f SepM (fun _ _ => sepM_add) sepM_zero h

lemma kron_mulVec_pw {a b a' b' : Type} [Fintype a] [Fintype b]
    (F : Matrix a' a ℂ) (G : Matrix b' b ℂ) (u : a → ℂ) (v : b → ℂ) :
    (F ⊗ₖ G) *ᵥ pw u v = pw (F *ᵥ u) (G *ᵥ v) := by
  funext p
  simp only [pw, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma conj_vecMulVec {m n : Type} [Fintype n] (M : Matrix m n ℂ) (w : n → ℂ) :
    M * Matrix.vecMulVec w (star w) * Mᴴ = Matrix.vecMulVec (M *ᵥ w) (star (M *ᵥ w)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma sepM_conj {a b a' b' : Type} [Fintype a] [Fintype b]
    (F : Matrix a' a ℂ) (G : Matrix b' b ℂ) {ρ : Matrix (a × b) (a × b) ℂ} (h : SepM ρ) :
    SepM ((F ⊗ₖ G) * ρ * (F ⊗ₖ G)ᴴ) := by
  obtain ⟨K, _, u, v, rfl⟩ := h
  refine ⟨K, inferInstance, fun k => F *ᵥ u k, fun k => G *ᵥ v k, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conj_vecMulVec, kron_mulVec_pw]

lemma sepM_locc {a b a' b' : Type}
    {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : WildeQIT.EntManip.IsLOCC Λ) : ∀ ρ, SepM ρ → SepM (Λ ρ) := by
  induction h with
  | oneWayAB h =>
    intro ρ hρ
    obtain ⟨X, _, κ, _, F, G, -, hΛ⟩ := h
    rw [hΛ]
    exact sepM_sum _ _ fun x _ => sepM_sum _ _ fun k _ => sepM_sum _ _ fun l _ =>
      sepM_conj _ _ hρ
  | oneWayBA h =>
    intro ρ hρ
    obtain ⟨X, _, κ, _, F, G, -, hΛ⟩ := h
    rw [hΛ]
    exact sepM_sum _ _ fun x _ => sepM_sum _ _ fun k _ => sepM_sum _ _ fun l _ =>
      sepM_conj _ _ hρ
  | comp h₁ h₂ ih₁ ih₂ =>
    intro ρ hρ
    exact ih₂ _ (ih₁ _ hρ)


lemma T_apply {a b : Type} [Fintype a] (φ : EuclideanSpace ℂ (a × b)) (j j' : b) :
    traceLeft (pureDensity φ) j j' = ∑ i, φ (i, j) * conj (φ (i, j')) := rfl

lemma T_herm {a b : Type} [Fintype a] (φ : EuclideanSpace ℂ (a × b)) :
    (traceLeft (pureDensity φ)).IsHermitian := by
  ext j j'
  simp [T_apply, Matrix.conjTranspose_apply, mul_comm]

/-- the contraction of φ with v on the second factor -/
noncomputable def ctr {a b : Type} [Fintype b] (φ : EuclideanSpace ℂ (a × b)) (v : b → ℂ) : a → ℂ :=
  fun i => ∑ j, conj (v j) * φ (i, j)

lemma ctr_sq {a b : Type} [Fintype a] [Fintype b] (φ : EuclideanSpace ℂ (a × b)) (v : b → ℂ) :
    ∑ i, Complex.normSq (ctr φ v i) = (star v ⬝ᵥ (traceLeft (pureDensity φ)) *ᵥ v).re := by
  have : star v ⬝ᵥ (traceLeft (pureDensity φ)) *ᵥ v = ∑ i, ctr φ v i * conj (ctr φ v i) := by
    simp only [dotProduct, Matrix.mulVec, T_apply, ctr, map_sum, map_mul, Finset.sum_mul_sum,
      Finset.mul_sum, Finset.sum_mul, Pi.star_apply, Complex.conj_conj, RCLike.star_def]
    refine ((Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans
      Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [this, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj]; simp

lemma inner_pw {a b : Type} [Fintype a] [Fintype b] (φ : EuclideanSpace ℂ (a × b))
    (u : a → ℂ) (v : b → ℂ) :
    ∑ p, conj (pw u v p) * φ p = ∑ i, conj (u i) * ctr φ v i := by
  simp only [pw, ctr, Fintype.sum_prod_type, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma cs {a : Type} [Fintype a] (u w : a → ℂ) :
    Complex.normSq (∑ i, conj (u i) * w i) ≤
      (∑ i, Complex.normSq (u i)) * (∑ i, Complex.normSq (w i)) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ a) (WithLp.toLp 2 w)
  have h1 : inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ a) (WithLp.toLp 2 w) =
      ∑ i, conj (u i) * w i := by
    simp [PiLp.inner_apply, mul_comm]
  have hn : ∀ z : a → ℂ, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ a)‖ ^ 2 =
      ∑ i, Complex.normSq (z i) := by
    intro z
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Complex.normSq_eq_norm_sq]
  rw [h1] at h
  rw [Complex.normSq_eq_norm_sq, ← hn, ← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma rayleigh {n : Type} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ} (hT : T.IsHermitian)
    (β : ℝ) (hβ : ∀ i, hT.eigenvalues i ≤ β) (v : n → ℂ) :
    (star v ⬝ᵥ T *ᵥ v).re ≤ β * ∑ j, Complex.normSq (v j) := by
  have hM : ((β : ℂ) • (1 : Matrix n n ℂ) - T).PosSemidef := by
    have : (β : ℂ) • (1 : Matrix n n ℂ) - T =
        Unitary.conjStarAlgAut ℂ _ hT.eigenvectorUnitary
          (Matrix.diagonal (fun i => ((β - hT.eigenvalues i : ℝ) : ℂ))) := by
      conv_lhs => rw [hT.spectral_theorem]
      rw [← map_one (Unitary.conjStarAlgAut ℂ _ hT.eigenvectorUnitary), ← map_smul, ← map_sub]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [Matrix.diagonal, h, Matrix.one_apply]
    rw [this]
    simp only [Unitary.conjStarAlgAut_apply]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have := hβ i
    exact_mod_cast sub_nonneg.mpr this
  have h := hM.re_dotProduct_nonneg v
  have e : star v ⬝ᵥ ((β : ℂ) • (1 : Matrix n n ℂ) - T) *ᵥ v =
      (β : ℂ) * (∑ j, (Complex.normSq (v j) : ℂ)) - star v ⬝ᵥ T *ᵥ v := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    congr 1
    simp only [dotProduct, smul_eq_mul, Pi.star_apply, RCLike.star_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj]
  rw [e] at h
  have e2 : ((β : ℂ) * (∑ j, (Complex.normSq (v j) : ℂ))).re = β * ∑ j, Complex.normSq (v j) := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [map_sub, RCLike.re_to_complex, Complex.sub_re] at h
  linarith

lemma key {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (φ : EuclideanSpace ℂ (a × b))
    (β : ℝ) (hβ : ∀ i, (T_herm φ).eigenvalues i ≤ β) (u : a → ℂ) (v : b → ℂ) :
    Complex.normSq (∑ p, conj (pw u v p) * φ p) ≤
      β * ((∑ i, Complex.normSq (u i)) * (∑ j, Complex.normSq (v j))) := by
  rw [inner_pw]
  refine (cs _ _).trans ?_
  rw [ctr_sq]
  have := rayleigh (T_herm φ) β hβ v
  have hu : 0 ≤ ∑ i, Complex.normSq (u i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left this hu]

lemma fid_vmv {ι : Type} [Fintype ι] (z : ι → ℂ) (φ : EuclideanSpace ℂ ι) :
    fidPure (Matrix.vecMulVec z (star z)) φ = Complex.normSq (∑ p, conj (z p) * φ p) := by
  unfold fidPure
  have : ∑ i, ∑ j, conj (φ i) * Matrix.vecMulVec z (star z) i j * φ j =
      conj (∑ p, conj (z p) * φ p) * (∑ p, conj (z p) * φ p) := by
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_comm, Complex.mul_conj]; simp

lemma fid_sum {ι K : Type} [Fintype ι] [Fintype K] (f : K → Matrix ι ι ℂ)
    (φ : EuclideanSpace ℂ ι) : fidPure (∑ k, f k) φ = ∑ k, fidPure (f k) φ := by
  unfold fidPure
  rw [← Complex.re_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

lemma tr_vmv {a b : Type} [Fintype a] [Fintype b] (u : a → ℂ) (v : b → ℂ) :
    (Matrix.vecMulVec (pw u v) (star (pw u v))).trace =
      (((∑ i, Complex.normSq (u i)) * (∑ j, Complex.normSq (v j)) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.star_def, Complex.mul_conj, Fintype.sum_prod_type, pw, Complex.normSq_mul]
  push_cast
  rw [Finset.sum_mul_sum]

lemma sep_fid_le {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (φ : EuclideanSpace ℂ (a × b))
    (β : ℝ) (hβ : ∀ i, (T_herm φ).eigenvalues i ≤ β) {ρ : Matrix (a × b) (a × b) ℂ}
    (h : SepM ρ) : fidPure ρ φ ≤ β * ρ.trace.re := by
  obtain ⟨K, _, u, v, rfl⟩ := h
  rw [fid_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [fid_vmv, tr_vmv, Complex.ofReal_re]
  exact key φ β hβ _ _


lemma pd_eq {ι : Type} (ψ : EuclideanSpace ℂ ι) :
    pureDensity ψ = Matrix.vecMulVec (⇑ψ) (star ⇑ψ) := by
  ext i j; rfl

lemma nsq {ι : Type} [Fintype ι] (z : EuclideanSpace ℂ ι) (hz : ‖z‖ = 1) :
    ∑ i, Complex.normSq (z i) = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h
  rw [← h]
  simp [Complex.normSq_eq_norm_sq]

lemma exists_unit {a : Type} [Fintype a] (x : a → ℂ) (hx : ∑ i, Complex.normSq (x i) = 1)
    (w : a → ℂ) : ∃ u : a → ℂ, ∑ i, Complex.normSq (u i) = 1 ∧
      Complex.normSq (∑ i, conj (u i) * w i) = ∑ i, Complex.normSq (w i) := by
  by_cases hS : ∑ i, Complex.normSq (w i) = 0
  · refine ⟨x, hx, ?_⟩
    have h0 : ∀ i, w i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (w i))).mp hS i
        (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp this
    simp [h0]
  · set S := ∑ i, Complex.normSq (w i) with hSdef
    have hSpos : 0 < S := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Ne.symm hS)
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hSpos.le
    have hsq0 : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
    refine ⟨fun i => w i / (Real.sqrt S : ℂ), ?_, ?_⟩
    · simp only [Complex.normSq_div, Complex.normSq_ofReal]
      rw [← Finset.sum_div, ← hSdef, ← pow_two, hsq, div_self hS]
    · have : ∑ i, conj (w i / (Real.sqrt S : ℂ)) * w i = ((Real.sqrt S : ℝ) : ℂ) := by
        have h1 : ∀ i, conj (w i / (Real.sqrt S : ℂ)) * w i =
            (Complex.normSq (w i) : ℂ) / (Real.sqrt S : ℂ) := by
          intro i
          rw [map_div₀, Complex.conj_ofReal, Complex.normSq_eq_conj_mul_self]
          ring
        simp only [h1]
        rw [← Finset.sum_div, ← Complex.ofReal_sum, ← hSdef, ← Complex.ofReal_div]
        congr 1
        field_simp
        linarith [hsq]
      rw [this, Complex.normSq_ofReal, ← pow_two, hsq]

lemma single_mulVec {m n : Type} [Fintype n] [DecidableEq n] (u : m → ℂ) (k : n) (z : n → ℂ) :
    Matrix.vecMulVec u (Pi.single k 1) *ᵥ z = fun i => z k * u i := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]

lemma single_complete {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (u : m → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    ∑ k : n, (Matrix.vecMulVec u (Pi.single k (1 : ℂ)))ᴴ * Matrix.vecMulVec u (Pi.single k 1) =
      1 := by
  have hc : ∑ i, conj (u i) * u i = 1 := by
    have : ∀ i, conj (u i) * u i = (Complex.normSq (u i) : ℂ) := fun i =>
      (Complex.normSq_eq_conj_mul_self).symm
    simp only [this]
    rw [← Complex.ofReal_sum, hu]; simp
  ext j j'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
  by_cases h : j = j'
  · subst h
    simp [← Finset.sum_mul, hc, Finset.sum_ite_eq]
  · have : ∀ k : n, ∀ i : m, star (u i * if j = k then (1:ℂ) else 0) *
        (u i * if j' = k then (1:ℂ) else 0) = 0 := by
      intro k i
      by_cases h1 : j = k
      · have : ¬ j' = k := fun h2 => h (h1.trans h2.symm)
        simp [this]
      · simp [h1]
    simp [this, h]

lemma reach {N : ℕ} (x y u v : Fin N → ℂ) (hx : ∑ i, Complex.normSq (x i) = 1)
    (hy : ∑ i, Complex.normSq (y i) = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    LOCCReach (Matrix.vecMulVec (pw x y) (star (pw x y)))
      (Matrix.vecMulVec (pw u v) (star (pw u v))) := by
  let G : WildeQIT.QChannel (Fin N) (Fin N) :=
    { ι := Fin N
      K := fun l => Matrix.vecMulVec v (Pi.single l 1)
      complete := single_complete v hv }
  let F : Unit → Fin N → Matrix (Fin N) (Fin N) ℂ := fun _ k => Matrix.vecMulVec u (Pi.single k 1)
  refine ⟨fun ρ => ∑ _x : Unit, ∑ k : Fin N, ∑ l : G.ι,
      (F () k ⊗ₖ G.K l) * ρ * (F () k ⊗ₖ G.K l)ᴴ, ?_, ?_⟩
  · refine WildeQIT.EntManip.IsLOCC.oneWayAB ⟨Unit, inferInstance, Fin N, inferInstance, F,
      fun _ => G, ?_, fun ρ => rfl⟩
    simpa [F] using single_complete (n := Fin N) u hu
  · have hxc : ∑ k, x k * conj (x k) = 1 := by
      simp only [Complex.mul_conj]; rw [← Complex.ofReal_sum, hx]; simp
    have hyc : ∑ k, y k * conj (y k) = 1 := by
      simp only [Complex.mul_conj]; rw [← Complex.ofReal_sum, hy]; simp
    simp only [Finset.univ_unique, Finset.sum_singleton, conj_vecMulVec, kron_mulVec_pw, F, G,
      single_mulVec]
    ext p q
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, pw, Pi.star_apply, RCLike.star_def,
      map_mul]
    have : ∀ k l : Fin N, x k * u p.1 * (y l * v p.2) *
        (conj (x k) * conj (u q.1) * (conj (y l) * conj (v q.2))) =
        (x k * conj (x k)) * ((y l * conj (y l)) *
          (u p.1 * v p.2 * (conj (u q.1) * conj (v q.2)))) := fun k l => by ring
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, hxc, hyc, one_mul]

end H12

open H12 in
theorem solution {N : ℕ} (φ : EuclideanSpace ℂ (Fin N × Fin N)) (hφ : ‖φ‖ = 1)
    (x y : EuclideanSpace ℂ (Fin N)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    FLOCC (pureDensity (kronVec x y)) φ = ⨆ i, eigDesc (traceLeft (pureDensity φ)) i := by
  have hT := T_herm φ
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : x = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hx
      exact absurd hx (by norm_num)
    · exact h
  haveI : Nonempty (Fin (Fintype.card (Fin N))) := ⟨⟨0, by simpa using hN⟩⟩
  have he : eigDesc (traceLeft (pureDensity φ)) = hT.eigenvalues₀ := dif_pos hT
  set β := ⨆ i, eigDesc (traceLeft (pureDensity φ)) i with hβdef
  have hβ : ∀ i, hT.eigenvalues i ≤ β := by
    intro i
    have : hT.eigenvalues i = eigDesc (traceLeft (pureDensity φ))
        ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) := by rw [he]; rfl
    rw [this]
    exact le_ciSup (Finite.bddAbove_range _) _
  have hkv : ∀ a b : EuclideanSpace ℂ (Fin N),
      pureDensity (kronVec a b) = Matrix.vecMulVec (pw a b) (star (pw a b)) := fun a b => by
    rw [pd_eq]; rfl
  have hxs := nsq x hx
  have hys := nsq y hy
  -- upper bound
  have hup : ∀ ρ, IsDensityMatrix ρ → LOCCReach (pureDensity (kronVec x y)) ρ →
      fidPure ρ φ ≤ β := by
    rintro ρ hρ ⟨E, hE, rfl⟩
    have hs : SepM (pureDensity (kronVec x y)) :=
      ⟨Unit, inferInstance, fun _ => x, fun _ => y, by simp [hkv]⟩
    have := sep_fid_le φ β hβ (sepM_locc hE _ hs)
    rw [hρ.2] at this
    simpa using this
  -- lower bound
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite (f := eigDesc (traceLeft (pureDensity φ)))
  set j0 := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) i0 with hj0
  have hj : hT.eigenvalues j0 = β := by
    rw [hβdef, ← hi0, he]
    show hT.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j0) = _
    rw [hj0, Equiv.symm_apply_apply]
  set v : EuclideanSpace ℂ (Fin N) := hT.eigenvectorBasis j0 with hv
  have hvn : ‖v‖ = 1 := hT.eigenvectorBasis.orthonormal.1 j0
  have hvs := nsq v hvn
  have hS : ∑ i, Complex.normSq (ctr φ v i) = β := by
    rw [ctr_sq, ← hj]
    exact (hT.eigenvalues_eq j0).symm
  obtain ⟨u, hus, hu⟩ := exists_unit x hxs (ctr φ v)
  have hmem : β ∈ {t : ℝ | ∃ ρ, IsDensityMatrix ρ ∧ LOCCReach (pureDensity (kronVec x y)) ρ ∧
      t = fidPure ρ φ} := by
    refine ⟨Matrix.vecMulVec (pw u v) (star (pw u v)), ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Matrix.posSemidef_vecMulVec_self_star _
    · rw [tr_vmv, hus, hvs]; simp
    · rw [hkv]
      exact reach x y u v hxs hys hus hvs
    · rw [fid_vmv, inner_pw, hu, hS]
  unfold FLOCC
  apply le_antisymm
  · refine csSup_le ⟨β, hmem⟩ ?_
    rintro t ⟨ρ, hρ, hr, rfl⟩
    exact hup ρ hρ hr
  · refine le_csSup ⟨β, ?_⟩ hmem
    rintro t ⟨ρ, hρ, hr, rfl⟩
    exact hup ρ hρ hr
