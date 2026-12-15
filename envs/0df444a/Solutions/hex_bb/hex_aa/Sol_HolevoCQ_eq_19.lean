-- Prove2me | solution 1 for HolevoCQ.eq_19
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:05:37.261474+00:00
-- url     : https://prove2.me/submissions/629fc2d4-c9bc-401d-99a3-90084063cda9

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_3e.hex_2c.Def_HolevoCQ_holevoChi
import Definitions.hex_e7.hex_66.Def_HolevoCQ_minError
import Theorems.hex_48.hex_99.Thm_HolevoCQ_eq_18
import Theorems.hex_c0.hex_ec.Thm_HolevoCQ_decoder_subPOVM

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

private lemma windowProj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (lo hi : ℝ) :
    (windowProj M lo hi).PosSemidef := by
  set ind : ℝ → ℝ := Set.indicator (Set.Ioo lo hi) (fun _ => (1 : ℝ))
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [windowProj, cfc_isHermitian_eq hM ind]
  have hdiag : (Matrix.diagonal (fun i => (ind (hM.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hi : 0 ≤ ind (hM.eigenvalues i) := by
      by_cases h : hM.eigenvalues i ∈ Set.Ioo lo hi <;> simp [ind, h]
    exact_mod_cast hi
  exact hdiag.mul_mul_conjTranspose_same U

private lemma trace_mul_re_nonneg_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M ρ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (M * ρ).trace.re := by
  have hMh : M.IsHermitian := hM.isHermitian
  set U : Matrix ι ι ℂ := (hMh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hMspec : M = U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hMh.spectral_theorem
  have htrace_eq : (M * ρ).trace =
      (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
    calc (M * ρ).trace
        = ((U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ) * ρ).trace :=
          congrArg (fun X => (X * ρ).trace) hMspec
      _ = (U * (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
          simp only [Matrix.mul_assoc]
  rw [htrace_eq]
  have htr : (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace =
      ∑ i, (hMh.eigenvalues i : ℂ) * (Uᴴ * ρ * U) i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have heig : 0 ≤ hMh.eigenvalues i := hM.eigenvalues_nonneg i
  have hconj : (Uᴴ * ρ * U).PosSemidef := hρ.conjTranspose_mul_mul_same U
  have hdiag : (0 : ℂ) ≤ (Uᴴ * ρ * U) i i := hconj.diag_nonneg
  have hdiag_re : 0 ≤ ((Uᴴ * ρ * U) i i).re := (Complex.le_def.mp hdiag).1
  simpa [Complex.mul_re] using mul_nonneg heig hdiag_re

private lemma posSemidef_sum {ι α : Type} [Fintype ι] [DecidableEq α]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma avgError_nonneg_of_isSubPOVM {A D : Type} [Fintype D] [DecidableEq D] {n N : ℕ}
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i))
    (c : Fin N → Fin n → A) (X : Fin N → Matrix (Fin n → D) (Fin n → D) ℂ)
    (hX : IsSubPOVM X) :
    0 ≤ avgError (fun k => wordState S n (c k)) X := by
  unfold avgError
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  have hsub : (1 - X k).PosSemidef := by
    have hEq : (1 : Matrix (Fin n → D) (Fin n → D) ℂ) - X k =
        (1 - ∑ j : Fin N, X j) + ∑ j ∈ Finset.univ.erase k, X j := by
      have hsum : ∑ j : Fin N, X j = X k + ∑ j ∈ Finset.univ.erase k, X j :=
        (Finset.add_sum_erase Finset.univ X (Finset.mem_univ k)).symm
      rw [hsum]
      abel
    rw [hEq]
    exact hX.2.add (posSemidef_sum _ X fun j _ => hX.1 j)
  have hws : (wordState S n (c k)).PosSemidef :=
    posSemidef_wordState S (fun i => (hS i).1) n (c k)
  have htr1 : (wordState S n (c k)).trace = 1 :=
    trace_wordState S (fun i => (hS i).2) n (c k)
  have hnn : 0 ≤ ((1 - X k) * wordState S n (c k)).trace.re :=
    trace_mul_re_nonneg_of_posSemidef hsub hws
  have hdiff : ((1 - X k) * wordState S n (c k)).trace.re =
      1 - effectProb (X k) (wordState S n (c k)) := by
    simp [effectProb, sub_mul, Matrix.trace_sub, htr1]
  linarith

private lemma sum_wordProb {A : Type} [Fintype A] (π : A → ℝ) (hπ : π ∈ stdSimplex ℝ A) (n : ℕ) :
    ∑ u : Fin n → A, wordProb π n u = 1 := by
  unfold wordProb
  rw [(Fintype.prod_sum (fun (_ : Fin n) (a : A) => π a)).symm]
  exact Finset.prod_eq_one fun _ _ => hπ.2

private lemma wordProb_nonneg {A : Type} (π : A → ℝ) (hπ : ∀ i, 0 ≤ π i) (n : ℕ) (u : Fin n → A) :
    0 ≤ wordProb π n u :=
  Finset.prod_nonneg fun l _ => hπ (u l)

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (π : A → ℝ)
    (hπ : π ∈ stdSimplex ℝ A) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, 1 ≤ N →
      minError S n N ≤ 4 * ε + ((N : ℝ) - 1) *
        (2 : ℝ) ^ (-((n : ℝ) * (holevoChi S π - 2 * δ))) := by
  obtain ⟨n₀, hn₀⟩ := HolevoCQ.eq_18 S hS π hπ ε δ hε hδ
  refine ⟨n₀, fun n hn N hN => ?_⟩
  have h18 := hn₀ n hn N hN
  refine le_trans ?_ (by simpa [holevoChi] using h18)
  -- Show minError S n N ≤ randomCodeError S π n N δ
  have hbdd : BddBelow {e : ℝ | ∃ c : Fin N → Fin n → A,
      ∃ X : Fin N → Matrix (Fin n → D) (Fin n → D) ℂ,
      IsSubPOVM X ∧ e = avgError (fun k => wordState S n (c k)) X} := by
    refine ⟨0, ?_⟩
    rintro e ⟨c, X, hX, rfl⟩
    exact avgError_nonneg_of_isSubPOVM S hS c X hX
  have hP_psd : (typProj S π n δ).PosSemidef := by
    have havg : (avgState S π).PosSemidef := posSemidef_avgState S (fun i => (hS i).1) π hπ.1
    have htpow : (tensorPowMat (avgState S π) n).PosSemidef :=
      posSemidef_wordState (fun _ : Unit => avgState S π) (fun _ => havg) n (fun _ => ())
    exact windowProj_posSemidef htpow.isHermitian _ _
  have hP_herm : (typProj S π n δ).IsHermitian := hP_psd.isHermitian
  have hcode : ∀ c : Fin N → Fin n → A,
      minError S n N ≤ avgError (fun k => wordState S n (c k))
        (sqrtMeas fun k => typProj S π n δ * condTypProj S π n δ (c k) * typProj S π n δ) := by
    intro c
    have hB_psd : ∀ k : Fin N,
        (typProj S π n δ * condTypProj S π n δ (c k) * typProj S π n δ).PosSemidef := by
      intro k
      have hws : (wordState S n (c k)).PosSemidef :=
        posSemidef_wordState S (fun i => (hS i).1) n (c k)
      have hQ : (condTypProj S π n δ (c k)).PosSemidef :=
        windowProj_posSemidef hws.isHermitian _ _
      have hEq : typProj S π n δ * condTypProj S π n δ (c k) * typProj S π n δ =
          typProj S π n δ * condTypProj S π n δ (c k) * (typProj S π n δ)ᴴ := by
        rw [hP_herm.eq]
      rw [hEq]
      exact hQ.mul_mul_conjTranspose_same (typProj S π n δ)
    have hsub : IsSubPOVM (sqrtMeas fun k =>
        typProj S π n δ * condTypProj S π n δ (c k) * typProj S π n δ) :=
      HolevoCQ.decoder_subPOVM _ hB_psd
    exact csInf_le hbdd ⟨c, _, hsub, rfl⟩
  have hW_nn : ∀ c : Fin N → Fin n → A, 0 ≤ ∏ k, wordProb π n (c k) := fun c =>
    Finset.prod_nonneg fun k _ => wordProb_nonneg π hπ.1 n (c k)
  have hW_sum : ∑ c : Fin N → Fin n → A, ∏ k, wordProb π n (c k) = 1 := by
    rw [(Fintype.prod_sum (fun (_ : Fin N) (u : Fin n → A) => wordProb π n u)).symm]
    exact Finset.prod_eq_one fun _ _ => sum_wordProb π hπ n
  calc minError S n N
      = (∑ c : Fin N → Fin n → A, ∏ k, wordProb π n (c k)) * minError S n N := by
        rw [hW_sum, one_mul]
    _ = ∑ c : Fin N → Fin n → A, (∏ k, wordProb π n (c k)) * minError S n N := by
        rw [Finset.sum_mul]
    _ ≤ ∑ c : Fin N → Fin n → A, (∏ k, wordProb π n (c k)) *
          avgError (fun k => wordState S n (c k))
            (sqrtMeas fun k => typProj S π n δ * condTypProj S π n δ (c k) * typProj S π n δ) := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcode c) (hW_nn c)
    _ = randomCodeError S π n N δ := rfl
