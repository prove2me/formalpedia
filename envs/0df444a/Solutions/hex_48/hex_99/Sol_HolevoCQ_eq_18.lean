-- Prove2me | solution 1 for HolevoCQ.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:49:35.959627+00:00
-- url     : https://prove2.me/submissions/f0eeb109-747b-405b-8300-7805accb7d3b

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_9b.hex_50.Def_HolevoCQ_avgState
import Definitions.hex_e0.hex_f0.Def_HolevoCQ_randomCodeError
import Theorems.hex_17.hex_43.Thm_HolevoCQ_eq_7
import Theorems.hex_4f.hex_09.Thm_HolevoCQ_eq_10
import Theorems.hex_b9.hex_97.Thm_HolevoCQ_eq_17
import Theorems.hex_61.hex_9d.Thm_HolevoCQ_sec6_bounds

open QAlgorithms HolevoCQ
open scoped Matrix Kronecker ComplexOrder

private lemma cfc_isHermitian_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    cfc f ρ = (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (f (hρ.eigenvalues i) : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hρ.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]

private lemma posSemidef_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).PosSemidef := by
  induction n with
  | zero =>
    have h1 : wordState S 0 u = 1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp [wordState]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → D) ≃ D × (Fin n → D) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    have hkron : (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).PosSemidef :=
      (hS (u 0)).kronecker (ih (fun i => u i.succ))
    have hEq : wordState S (n + 1) u =
        (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).submatrix e e := by
      ext a b
      simp [wordState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e, Fin.prod_univ_succ]
    rw [hEq]
    exact hkron.submatrix e

private lemma trace_wordState {A D : Type} [Fintype D]
    (S : A → Matrix D D ℂ) (hTr : ∀ i, (S i).trace = 1) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, wordState, Matrix.of_apply]
  rw [(Fintype.prod_sum (fun (l : Fin n) (d : D) => S (u l) d d)).symm]
  exact Finset.prod_eq_one fun l _ => hTr (u l)

private lemma posSemidef_avgState {A D : Type} [Fintype A] [Fintype D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef)
    (π : A → ℝ) (hπ : ∀ i, 0 ≤ π i) :
    (avgState S π).PosSemidef := by
  classical
  unfold avgState
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have h0 : (0 : ℂ) ≤ ((π a : ℝ) : ℂ) := by exact_mod_cast hπ a
    exact ((hS a).smul h0).add ih

private lemma windowProj_props {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (lo hi : ℝ) :
    windowProj M lo hi * windowProj M lo hi = windowProj M lo hi ∧
      (windowProj M lo hi).IsHermitian ∧
      windowProj M lo hi * M = M * windowProj M lo hi ∧
      (windowProj M lo hi).PosSemidef := by
  set ind : ℝ → ℝ := Set.indicator (Set.Ioo lo hi) (fun _ => (1 : ℝ))
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  set eig : ι → ℝ := hM.eigenvalues
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hPspec : windowProj M lo hi =
      U * Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * Uᴴ :=
    cfc_isHermitian_eq hM ind
  have hMspec : M = U * Matrix.diagonal (fun i => (eig i : ℂ)) * Uᴴ := by
    simpa [U, eig, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hM.spectral_theorem
  have hind_sq : ∀ x, ind x * ind x = ind x := fun x => by
    by_cases hx : x ∈ Set.Ioo lo hi <;> simp [ind, hx]
  have hind_nn : ∀ x, 0 ≤ ind x := fun x => by
    by_cases hx : x ∈ Set.Ioo lo hi <;> simp [ind, hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPspec]
    calc U * Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (ind (eig i) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ind (eig i) * ind (eig i) : ℝ) : ℂ)) * Uᴴ := by
          rw [hUhU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          simp
      _ = U * Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * Uᴴ := by
          simp_rw [hind_sq]
  · show (windowProj M lo hi)ᴴ = windowProj M lo hi
    rw [hPspec]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Pi.star_def, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_assoc]
  · rw [hPspec, hMspec]
    calc U * Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (eig i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (eig i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (ind (eig i) : ℂ) * (eig i : ℂ)) * Uᴴ := by
          rw [hUhU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal (fun i => (eig i : ℂ) * (ind (eig i) : ℂ)) * Uᴴ := by
          congr 3; ext i; ring
      _ = U * (Matrix.diagonal (fun i => (eig i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (ind (eig i) : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal (fun i => (eig i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (ind (eig i) : ℂ)) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
  · rw [hPspec]
    have hdiag : (Matrix.diagonal (fun i => (ind (eig i) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast hind_nn (eig i)
    exact hdiag.mul_mul_conjTranspose_same U

private lemma posSemidef_diag_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i : ι) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp)] at h
  rw [Finsupp.sum_single_index (by simp)] at h
  simpa using (Complex.le_def.mp h).1

private lemma posSemidef_trace_mul_re_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have hAh := hA.isHermitian
  set U : Matrix ι ι ℂ := (hAh.eigenvectorUnitary : Matrix ι ι ℂ)
  set lam : ι → ℝ := hAh.eigenvalues
  have hAspec : A = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hAh.spectral_theorem
  have htr : (A * B).trace = ∑ i, (lam i : ℂ) * (Uᴴ * B * U) i i := by
    rw [hAspec]
    have hcyc : (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B).trace =
        (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * B * U)).trace := by
      rw [show U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B =
          U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * B)) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hB' : (Uᴴ * B * U).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hB.mul_mul_conjTranspose_same Uᴴ
  exact mul_nonneg (hA.eigenvalues_nonneg i) (posSemidef_diag_re_nonneg hB' i)

private lemma posSemidef_weighted_sum {α ι : Type} [Fintype α] [Fintype ι]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (M : α → Matrix ι ι ℂ) (hM : ∀ a, (M a).PosSemidef) :
    (∑ a, ((w a : ℝ) : ℂ) • M a).PosSemidef := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have h0 : (0 : ℂ) ≤ ((w a : ℝ) : ℂ) := by exact_mod_cast hw a
    exact ((hM a).smul h0).add ih

private lemma marginal_one {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (N : ℕ) (k : Fin N) (h : Ω → ℝ) :
    ∑ c : Fin N → Ω, (∏ m, p (c m)) * h (c k) = ∑ ω, p ω * h ω := by
  trans ∑ c : Fin N → Ω, ∏ m : Fin N, (if m = k then p (c m) * h (c m) else p (c m))
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_ite, Finset.filter_eq' _ k, if_pos (Finset.mem_univ k), Finset.prod_singleton]
    have hrest : ∏ m ∈ Finset.univ.filter (· ≠ k), p (c m) =
        ∏ m ∈ Finset.univ.erase k, p (c m) := by
      congr 1; ext m; simp [Finset.mem_erase]
    rw [hrest]
    have hprod := Finset.mul_prod_erase Finset.univ (fun m => p (c m)) (Finset.mem_univ k)
    rw [← hprod]
    ring
  · rw [(Fintype.prod_sum (fun (m : Fin N) (ω : Ω) =>
      if m = k then p ω * h ω else p ω)).symm]
    have hite : ∀ m : Fin N,
        (∑ ω : Ω, if m = k then p ω * h ω else p ω) =
          if m = k then ∑ ω : Ω, p ω * h ω else 1 := fun m => by
      by_cases hmk : m = k <;> simp [hmk, hp1]
    simp_rw [hite]
    simp

private lemma marginal_pair {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (N : ℕ) (k k' : Fin N) (hkk' : k ≠ k')
    (F : Ω → Ω → ℝ) :
    ∑ c : Fin N → Ω, (∏ m, p (c m)) * F (c k) (c k') =
      ∑ u : Ω, ∑ v : Ω, p u * p v * F u v := by
  let Rest := {m : Fin N // m ≠ k ∧ m ≠ k'}
  let e : (Fin N → Ω) ≃ Ω × Ω × (Rest → Ω) :=
    { toFun := fun c => (c k, c k', fun m => c m.1)
      invFun := fun t m =>
        if h1 : m = k then t.1
        else if h2 : m = k' then t.2.1
        else t.2.2 ⟨m, h1, h2⟩
      left_inv := fun c => by
        ext m
        by_cases h1 : m = k
        · subst h1; simp
        · by_cases h2 : m = k'
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨u, v, r⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [hkk'.symm]) ?_)
        ext ⟨m, hm1, hm2⟩
        simp [hm1, hm2] }
  rw [← Equiv.sum_comp e.symm]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  have hterm : ∀ r : Rest → Ω,
      (∏ m : Fin N, p (e.symm (u, v, r) m)) * F (e.symm (u, v, r) k) (e.symm (u, v, r) k') =
        (∏ m : Rest, p (r m)) * (p u * p v * F u v) := fun r => by
    have hk_val : e.symm (u, v, r) k = u := by simp [e]
    have hk'_val : e.symm (u, v, r) k' = v := by simp [e, hkk'.symm]
    rw [hk_val, hk'_val]
    have h1 : ∏ m : Fin N, p (e.symm (u, v, r) m) =
        p u * ∏ m ∈ Finset.univ.erase k, p (e.symm (u, v, r) m) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun m => p (e.symm (u, v, r) m)) (Finset.mem_univ k),
        hk_val]
    have hk'_mem : k' ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkk'.symm, Finset.mem_univ k'⟩
    have h2 : ∏ m ∈ Finset.univ.erase k, p (e.symm (u, v, r) m) =
        p v * ∏ m ∈ (Finset.univ.erase k).erase k', p (e.symm (u, v, r) m) := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun m => p (e.symm (u, v, r) m)) hk'_mem,
        hk'_val]
    have h3 : ∏ m ∈ (Finset.univ.erase k).erase k', p (e.symm (u, v, r) m) =
        ∏ m : Rest, p (r m) := by
      rw [Finset.prod_subtype (p := fun m => m ≠ k ∧ m ≠ k') ((Finset.univ.erase k).erase k')
        (by intro m; simp [Finset.mem_erase, and_comm]) (fun m => p (e.symm (u, v, r) m))]
      refine Finset.prod_congr rfl fun m _ => ?_
      simp [e, m.2.1, m.2.2]
    rw [h1, h2, h3]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hsum_r : ∑ r : Rest → Ω, ∏ m : Rest, p (r m) = 1 := by
    rw [(Fintype.prod_sum (fun (_ : Rest) (ω : Ω) => p ω)).symm]
    exact Finset.prod_eq_one fun _ _ => hp1
  rw [hsum_r, one_mul]

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (π : A → ℝ)
    (hπ : π ∈ stdSimplex ℝ A) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, 1 ≤ N →
      randomCodeError S π n N δ ≤ 4 * ε + ((N : ℝ) - 1) *
        (2 : ℝ) ^ (-((n : ℝ) *
          (vnEntropy (avgState S π) - ∑ i, π i * vnEntropy (S i) - 2 * δ))) := by
  obtain ⟨n₁, hn₁⟩ := HolevoCQ.eq_7 S hS π hπ ε δ hε hδ
  obtain ⟨n₂, hn₂⟩ := HolevoCQ.eq_10 S hS π hπ ε δ hε hδ
  refine ⟨max n₁ n₂, fun n hn N hN => ?_⟩
  have hge1 : n ≥ n₁ := le_trans (le_max_left _ _) hn
  have hge2 : n ≥ n₂ := le_trans (le_max_right _ _) hn
  have heq7 := hn₁ n hge1
  have heq10 := hn₂ n hge2
  have hsec6 := HolevoCQ.sec6_bounds S hS π hπ δ hδ n
  set P : Matrix (Fin n → D) (Fin n → D) ℂ := typProj S π n δ
  set Q : (Fin n → A) → Matrix (Fin n → D) (Fin n → D) ℂ := condTypProj S π n δ
  set T : (Fin n → A) → Matrix (Fin n → D) (Fin n → D) ℂ := wordState S n
  have hTu_dm : ∀ u, IsDensityMatrix (T u) := fun u =>
    ⟨posSemidef_wordState S (fun i => (hS i).1) n u,
      trace_wordState S (fun i => (hS i).2) n u⟩
  have havg_psd : (avgState S π).PosSemidef :=
    posSemidef_avgState S (fun i => (hS i).1) π hπ.1
  have hSbar_n_psd : (tensorPowMat (avgState S π) n).PosSemidef := by
    have : tensorPowMat (avgState S π) n = wordState (fun _ : Unit => avgState S π) n (fun _ => ()) := rfl
    rw [this]
    exact posSemidef_wordState (fun _ : Unit => avgState S π) (fun _ => havg_psd) n _
  have hP_props := windowProj_props hSbar_n_psd.isHermitian
    ((2 : ℝ) ^ (-((n : ℝ) * (vnEntropy (avgState S π) + δ))))
    ((2 : ℝ) ^ (-((n : ℝ) * (vnEntropy (avgState S π) - δ))))
  have hQ_props : ∀ u, Q u * Q u = Q u ∧ (Q u).IsHermitian ∧ Q u * T u = T u * Q u ∧ (Q u).PosSemidef :=
    fun u => windowProj_props (hTu_dm u).1.isHermitian
      ((2 : ℝ) ^ (-((n : ℝ) * (∑ i, π i * vnEntropy (S i) + δ))))
      ((2 : ℝ) ^ (-((n : ℝ) * (∑ i, π i * vnEntropy (S i) - δ))))
  have hwp0 : ∀ u, 0 ≤ wordProb π n u := fun u =>
    Finset.prod_nonneg fun l _ => hπ.1 (u l)
  have hwp1 : ∑ u : Fin n → A, wordProb π n u = 1 := by
    simp only [wordProb]
    rw [(Fintype.prod_sum (fun (_ : Fin n) (i : A) => π i)).symm]
    exact Finset.prod_eq_one fun _ _ => hπ.2
  -- Apply eq_17 to every codebook c and take the expectation
  have hstep1 : randomCodeError S π n N δ ≤
      (1 / (N : ℝ)) * ∑ k : Fin N,
        (3 * (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - P)).trace.re) +
         ∑ k' ∈ Finset.univ.filter (· ≠ k),
           (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re) +
         (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - Q (c k))).trace.re)) := by
    unfold randomCodeError
    have hpt : ∀ c : Fin N → Fin n → A,
        (∏ m, wordProb π n (c m)) *
          avgError (fun k => T (c k)) (sqrtMeas fun k => P * Q (c k) * P) ≤
        (∏ m, wordProb π n (c m)) *
          ((1 / (N : ℝ)) * ∑ k : Fin N,
            (3 * (T (c k) * (1 - P)).trace.re +
             ∑ k' ∈ Finset.univ.filter (· ≠ k), (P * T (c k) * P * Q (c k')).trace.re +
             (T (c k) * (1 - Q (c k))).trace.re)) := fun c => by
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun m _ => hwp0 (c m))
      exact HolevoCQ.eq_17 hN (fun k => T (c k)) (fun k => hTu_dm (c k))
        P hP_props.1 hP_props.2.1
        (fun k => Q (c k)) (fun k => (hQ_props (c k)).1) (fun k => (hQ_props (c k)).2.1)
        (fun k => (hQ_props (c k)).2.2.1)
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun c _ => hpt c
    have hrearr :
        (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) *
          ((1 / (N : ℝ)) * ∑ k : Fin N,
            (3 * (T (c k) * (1 - P)).trace.re +
             ∑ k' ∈ Finset.univ.filter (· ≠ k), (P * T (c k) * P * Q (c k')).trace.re +
             (T (c k) * (1 - Q (c k))).trace.re))) =
        (1 / (N : ℝ)) * ∑ k : Fin N,
          (3 * (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - P)).trace.re) +
           ∑ k' ∈ Finset.univ.filter (· ≠ k),
             (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re) +
           (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - Q (c k))).trace.re)) := by
      have hfactor : ∀ c : Fin N → Fin n → A,
          (∏ m, wordProb π n (c m)) *
            ((1 / (N : ℝ)) * ∑ k : Fin N,
              (3 * (T (c k) * (1 - P)).trace.re +
               ∑ k' ∈ Finset.univ.filter (· ≠ k), (P * T (c k) * P * Q (c k')).trace.re +
               (T (c k) * (1 - Q (c k))).trace.re)) =
          (1 / (N : ℝ)) * ∑ k : Fin N,
            (3 * ((∏ m, wordProb π n (c m)) * (T (c k) * (1 - P)).trace.re) +
             ∑ k' ∈ Finset.univ.filter (· ≠ k),
               ((∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re) +
             ((∏ m, wordProb π n (c m)) * (T (c k) * (1 - Q (c k))).trace.re)) := fun c => by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_add, mul_add, Finset.mul_sum]
        congr 1
        congr 1
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.sum_add_distrib]
      congr 1
      congr 1
      · rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    exact hsum_le.trans_eq hrearr
  -- Bound each of the three expectation terms for any k : Fin N
  have hterm1 : ∀ k : Fin N,
      (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - P)).trace.re) ≤ ε := fun k => by
    rw [marginal_one (wordProb π n) hwp1 N k (fun u => (T u * (1 - P)).trace.re)]
    have heq : (∑ u : Fin n → A, wordProb π n u * (T u * (1 - P)).trace.re) =
        (tensorPowMat (avgState S π) n * (1 - P)).trace.re := by
      rw [← hsec6.1, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [heq]
    exact heq7
  have hterm3 : ∀ k : Fin N,
      (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - Q (c k))).trace.re) ≤ ε := fun k => by
    rw [marginal_one (wordProb π n) hwp1 N k (fun u => (T u * (1 - Q u)).trace.re)]
    exact heq10
  set R_exp : ℝ := (2 : ℝ) ^ (-((n : ℝ) *
    (vnEntropy (avgState S π) - ∑ i, π i * vnEntropy (S i) - 2 * δ)))
  have hterm2 : ∀ k k' : Fin N, k' ≠ k →
      (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re) ≤
        R_exp := fun k k' hne => by
    rw [marginal_pair (wordProb π n) hwp1 N k k' hne.symm (fun u v => (P * T u * P * Q v).trace.re)]
    set Qbar : Matrix (Fin n → D) (Fin n → D) ℂ :=
      ∑ v : Fin n → A, ((wordProb π n v : ℝ) : ℂ) • Q v
    have hQbar_psd : Qbar.PosSemidef :=
      posSemidef_weighted_sum (wordProb π n) hwp0 Q (fun v => (hQ_props v).2.2.2)
    have hsum_eq : (∑ u : Fin n → A, ∑ v : Fin n → A,
          wordProb π n u * wordProb π n v * (P * T u * P * Q v).trace.re) =
        ((P * tensorPowMat (avgState S π) n * P) * Qbar).trace.re := by
      have hLHS : ((P * tensorPowMat (avgState S π) n * P) * Qbar).trace =
          ∑ u : Fin n → A, ∑ v : Fin n → A,
            (((wordProb π n u * wordProb π n v : ℝ) : ℂ) * (P * T u * P * Q v).trace) := by
        rw [← hsec6.1]
        simp only [Qbar, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hLHS, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsum_eq]
    set c₁ : ℝ := (2 : ℝ) ^ (-((n : ℝ) * (vnEntropy (avgState S π) - δ)))
    set c₂ : ℝ := (2 : ℝ) ^ ((n : ℝ) * (∑ i, π i * vnEntropy (S i) + δ))
    have hc₁_nn : 0 ≤ c₁ := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have hdiff_nn : 0 ≤ ((((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin n → D) (Fin n → D) ℂ) -
        P * tensorPowMat (avgState S π) n * P) * Qbar).trace.re :=
      posSemidef_trace_mul_re_nonneg hsec6.2.1 hQbar_psd
    have htr_le : ((P * tensorPowMat (avgState S π) n * P) * Qbar).trace.re ≤ c₁ * Qbar.trace.re := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hdiff_nn
      linarith
    have hQbar_tr : Qbar.trace.re ≤ c₂ := by
      have htr_eq : Qbar.trace.re = ∑ v : Fin n → A, wordProb π n v * (Q v).trace.re := by
        simp only [Qbar, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun v _ => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [htr_eq]
      calc ∑ v : Fin n → A, wordProb π n v * (Q v).trace.re
          ≤ ∑ v : Fin n → A, wordProb π n v * c₂ := by
            refine Finset.sum_le_sum fun v _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hwp0 v)
            have hbv := hsec6.2.2 v
            have htr1 : (T v).trace.re = 1 := by rw [(hTu_dm v).2, Complex.one_re]
            simpa [Q, T, c₂, htr1] using hbv
        _ = (∑ v : Fin n → A, wordProb π n v) * c₂ := by rw [← Finset.sum_mul]
        _ = c₂ := by rw [hwp1, one_mul]
    have hc_prod : c₁ * c₂ = R_exp := by
      simp only [c₁, c₂, R_exp]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    calc ((P * tensorPowMat (avgState S π) n * P) * Qbar).trace.re
        ≤ c₁ * Qbar.trace.re := htr_le
      _ ≤ c₁ * c₂ := mul_le_mul_of_nonneg_left hQbar_tr hc₁_nn
      _ = R_exp := hc_prod
  -- Combine per-k bounds and average over k : Fin N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hper_k : ∀ k : Fin N,
      3 * (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - P)).trace.re) +
      ∑ k' ∈ Finset.univ.filter (· ≠ k),
        (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re) +
      (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - Q (c k))).trace.re) ≤
      4 * ε + ((N : ℝ) - 1) * R_exp := fun k => by
    have h1 := hterm1 k
    have h3 := hterm3 k
    have h2 : ∑ k' ∈ Finset.univ.filter (· ≠ k),
        (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re) ≤
        ((N : ℝ) - 1) * R_exp := by
      have hcard : ((Finset.univ.filter (· ≠ k)).card : ℝ) = (N : ℝ) - 1 := by
        have hfil : Finset.univ.filter (· ≠ k) = Finset.univ.erase k := by
          ext k'; simp [Finset.mem_erase]
        rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hN, Nat.cast_one]
      calc ∑ k' ∈ Finset.univ.filter (· ≠ k),
              (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re)
          ≤ ∑ _k' ∈ Finset.univ.filter (· ≠ k), R_exp :=
            Finset.sum_le_sum fun k' hk' => hterm2 k k' (Finset.mem_filter.mp hk').2
        _ = ((Finset.univ.filter (· ≠ k)).card : ℝ) * R_exp := by simp [Finset.sum_const]
        _ = ((N : ℝ) - 1) * R_exp := by rw [hcard]
    linarith
  have havg_le :
      (1 / (N : ℝ)) * ∑ k : Fin N,
        (3 * (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - P)).trace.re) +
         ∑ k' ∈ Finset.univ.filter (· ≠ k),
           (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (P * T (c k) * P * Q (c k')).trace.re) +
         (∑ c : Fin N → Fin n → A, (∏ m, wordProb π n (c m)) * (T (c k) * (1 - Q (c k))).trace.re)) ≤
      4 * ε + ((N : ℝ) - 1) * R_exp := by
    calc (1 / (N : ℝ)) * ∑ k : Fin N, _
        ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, (4 * ε + ((N : ℝ) - 1) * R_exp) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hper_k k) (by positivity)
      _ = (1 / (N : ℝ)) * ((N : ℝ) * (4 * ε + ((N : ℝ) - 1) * R_exp)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 4 * ε + ((N : ℝ) - 1) * R_exp := by rw [one_div, inv_mul_cancel_left₀ hN_pos.ne']
  exact hstep1.trans havg_le
