-- Prove2me | solution 1 for CloningCopy.theorem_S1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:59:28.119909+00:00
-- url     : https://prove2.me/submissions/31d377e7-2f71-4c48-a17c-6d58123f5df3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_22.hex_e6.Def_CloningCopy_Cloning
import Theorems.hex_a6.hex_04.Thm_CloningCopy_lemma_S5
import Theorems.hex_a3.hex_20.Thm_CloningCopy_eq_S50

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace S1Aux

open Matrix MixedCloning.Optimal
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

lemma trace_cfc (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hU : star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

lemma sum_eig_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) =
      (Multiset.map (fun z : ℂ => ((f z.re : ℝ) : ℂ)) A.charpoly.roots).sum := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rw [← Finset.sum_map_val]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma trace_cfc_eq_of_charpoly (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) (f : ℝ → ℝ) : (cfc f A).trace = (cfc f B).trace := by
  rw [trace_cfc A hA, trace_cfc B hB, sum_eig_eq A hA, sum_eig_eq B hB, h]

lemma sqrt_herm (A : Matrix n n ℂ) : (cfc Real.sqrt A).IsHermitian :=
  (IsSelfAdjoint.cfc (f := Real.sqrt) (a := A))

lemma sqrt_mul_sqrt (A : Matrix n n ℂ) (hA : A.PosSemidef) : cfc Real.sqrt A * cfc Real.sqrt A = A := by
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  have hspec : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
    intro x hx
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hA.eigenvalues_nonneg i
  rw [cfc_congr (g := fun x => x) (fun x hx => Real.mul_self_sqrt (hspec x hx))]
  exact cfc_id' ℝ A hA.1.isSelfAdjoint

lemma rootFid_comm (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    QAlgorithms.rootFidelity A B = QAlgorithms.rootFidelity B A := by
  unfold QAlgorithms.rootFidelity
  set s1 := cfc Real.sqrt A with hs1
  set s2 := cfc Real.sqrt B with hs2
  have h1 : s1 * B * s1 = (s1 * s2) * (s2 * s1) := by
    rw [hs2, ← Matrix.mul_assoc, Matrix.mul_assoc s1 (cfc Real.sqrt B), sqrt_mul_sqrt B hB]
  have h2 : s2 * A * s2 = (s2 * s1) * (s1 * s2) := by
    rw [hs1, ← Matrix.mul_assoc, Matrix.mul_assoc s2 (cfc Real.sqrt A), sqrt_mul_sqrt A hA]
  have hh1 : (s1 * B * s1).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (sqrt_herm A).eq, hB.1.eq, Matrix.mul_assoc]
  have hh2 : (s2 * A * s2).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (sqrt_herm B).eq, hA.1.eq, Matrix.mul_assoc]
  have hcp : (s1 * B * s1).charpoly = (s2 * A * s2).charpoly := by
    rw [h1, h2, Matrix.charpoly_mul_comm]
  rw [trace_cfc_eq_of_charpoly _ _ hh1 hh2 hcp]

lemma fid_comm (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    fidelity A B = fidelity B A := by
  unfold fidelity
  rw [rootFid_comm A B hA hB]

/-! ### Positivity facts -/

lemma tensorPower_gram {a : Type} [Fintype a] (k : ℕ) (B : Op a) :
    tensorPower k (Bᴴ * B) = (tensorPower k B)ᴴ * tensorPower k B := by
  ext i j
  simp only [tensorPower, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro κ _
  rw [star_prod, ← Finset.prod_mul_distrib]

lemma tensorPower_psd {a : Type} [Fintype a] [DecidableEq a] (k : ℕ) (ρ : Op a) (hρ : ρ.PosSemidef) :
    (tensorPower k ρ).PosSemidef := by
  have h : ρ = (cfc Real.sqrt ρ)ᴴ * cfc Real.sqrt ρ := by
    rw [(sqrt_herm ρ).eq, sqrt_mul_sqrt ρ hρ]
  rw [h, tensorPower_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma channel_psd {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (Φ : QAlgorithms.Superop ι κ)
    (hΦ : QAlgorithms.IsChannel Φ) (X : Matrix ι ι ℂ) (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  obtain ⟨m, E, _, hE⟩ := hΦ
  rw [hE X]
  unfold QAlgorithms.krausApply
  exact Matrix.posSemidef_sum _ (fun j _ => hX.mul_mul_conjTranspose_same (E j))

lemma flat_eq (d l : ℕ) : CloningCopy.flatState d l =
    Matrix.diagonal (fun i : Fin d => if i.val < l then ((l : ℂ))⁻¹ else 0) := by
  unfold CloningCopy.flatState CloningCopy.firstProjector
  rw [← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma flat_state (d l : ℕ) (hl : 1 ≤ l) (hld : l ≤ d) : IsState (CloningCopy.flatState d l) := by
  rw [flat_eq]
  constructor
  · rw [Matrix.posSemidef_diagonal_iff]
    intro i
    split_ifs
    · have : (0 : ℝ) ≤ ((l : ℝ))⁻¹ := by positivity
      have h2 : ((l : ℂ))⁻¹ = (((l : ℝ))⁻¹ : ℝ) := by push_cast; rfl
      rw [h2]
      exact_mod_cast this
    · exact le_rfl
  · rw [Matrix.trace_diagonal]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin d => i.val < l)).card = l := by
      rw [Fin.card_filter_val_lt]
      omega
    rw [hcard]
    have : (l : ℂ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    field_simp

lemma flat_rank (d l : ℕ) (hl : 1 ≤ l) : (CloningCopy.flatState d l).rank ≤ l := by
  classical
  rw [flat_eq, Matrix.rank_diagonal]
  have : Fintype.card {i : Fin d // (if i.val < l then ((l : ℂ))⁻¹ else 0) ≠ 0} ≤
      Fintype.card {i : Fin d // i.val < l} := by
    apply Fintype.card_le_of_injective (fun x => ⟨x.1, by
      by_contra h; exact x.2 (by simp [h])⟩)
    intro x y h
    have := congrArg Subtype.val h
    exact Subtype.ext this
  refine this.trans ?_
  rw [Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

/-! ### The arithmetic of the lower bound -/

lemma arith (M d r l N ε : ℝ) (hM : 1 ≤ M) (hd : 2 ≤ d) (hr1 : 1 ≤ r) (hrd : r ≤ d) (hl1 : 1 ≤ l)
    (hl2 : r ≤ 2 * l) (hl3 : 2 * l ≤ r + 1) (hε : 0 < ε) (hε' : ε < 1 / 30) (hN : 0 ≤ N)
    (h : M * (d - l) ≤ ε * (N / l + 2 * Real.sqrt N + d + 2 * M - 2 + M * (d - l))) :
    M * r * d / (60 * ε) ≤ N := by
  by_contra hcon
  push Not at hcon
  have hl0 : 0 < l := by linarith
  set s := Real.sqrt N with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg N
  have hs2 : s ^ 2 = N := Real.sq_sqrt hN
  have hεN : ε * N < M * r * d / 60 := by
    rw [lt_div_iff₀ (by positivity)] at hcon
    nlinarith
  have hdM : 0 < d * M := by positivity
  -- the three pieces of the right-hand side
  have h1 : ε * (N / l) ≤ M * d / 30 := by
    rw [mul_div_assoc', div_le_iff₀ hl0]
    nlinarith
  have h3 : ε ^ 2 * N ≤ M * d ^ 2 / 1800 := by
    have : ε ^ 2 * N = ε * (ε * N) := by ring
    rw [this]
    have hεN' : ε * N ≤ M * r * d / 60 := hεN.le
    have : ε * (ε * N) ≤ (1 / 30) * (M * r * d / 60) := by
      apply mul_le_mul hε'.le hεN' (by positivity) (by norm_num)
    nlinarith
  have h2 : 2 * ε * s ≤ (1764 * (ε ^ 2 * N) + d ^ 2 * M ^ 2) / (42 * d * M) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (42 * ε * s - d * M)]
  have h2' : 2 * ε * s ≤ 2 * d * M / 42 := by
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1764 * (ε ^ 2 * N) ≤ d ^ 2 * M ^ 2 := by
      have hM2 : M ≤ M ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h4 : ε * (d + 2 * M - 2) ≤ d * M / 15 := by
    have : d + 2 * M - 2 ≤ 2 * d * M := by nlinarith
    have : ε * (d + 2 * M - 2) ≤ (1 / 30) * (2 * d * M) := by
      apply mul_le_mul hε'.le this (by nlinarith) (by norm_num)
    linarith
  have hdl : d / 4 ≤ d - l := by linarith
  have hexp : ε * (N / l + 2 * s + d + 2 * M - 2 + M * (d - l)) =
      ε * (N / l) + 2 * ε * s + ε * (d + 2 * M - 2) + ε * (M * (d - l)) := by ring
  rw [hexp] at h
  have hεM : ε * (M * (d - l)) ≤ (1 / 30) * (M * (d - l)) :=
    mul_le_mul_of_nonneg_right hε'.le (by nlinarith)
  nlinarith

end S1Aux

open S1Aux CloningCopy MixedCloning.Optimal in
theorem solution (d r M N : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 30)
    (T : Cloner d N (N + M)) (hT : Clones d r N M ε T) :
    (M : ℝ) * r * d / (60 * ε) ≤ N := by
  obtain ⟨hCh, hfid⟩ := hT
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    simp only [Nat.cast_zero, zero_mul, zero_div]
    exact Nat.cast_nonneg N
  -- fidelity in the order of Lemma S5 / Eq. (S50)
  have hsym : ∀ ρ : Op (Fin d), IsState ρ → ρ.rank ≤ r →
      1 - ε ≤ fidelity (tensorPower (N + M) ρ) (T (tensorPower N ρ)) := by
    intro ρ hρ hrk
    rw [fid_comm _ _ (tensorPower_psd (N + M) ρ hρ.1)
      (channel_psd T hCh _ (tensorPower_psd N ρ hρ.1))]
    exact hfid ρ hρ hrk
  obtain ⟨T', hT'ch, hcov, hperm, htrans⟩ := lemma_S5 d N M T hCh
  have hT' := htrans r (1 - ε) hsym
  set l := (r + 1) / 2 with hldef
  have hl1 : 1 ≤ l := by omega
  have hlr : l ≤ r := by omega
  have hld : l ≤ d := by omega
  have h50 := eq_S50 d N M l hl1 hld hMpos T' hT'ch hcov hperm
  have hflat := hT' (flatState d l) (flat_state d l hl1 hld) ((flat_rank d l hl1).trans hlr)
  have hle := hflat.trans h50
  -- extract the inequality on the denominator
  set Den := (N : ℝ) / l + 2 * Real.sqrt N + d + 2 * M - 2 + M * ((d : ℝ) - l) with hDen
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hldr : (l : ℝ) ≤ d := by exact_mod_cast hld
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : 0 < Den := by
    have h1 : 0 ≤ (N : ℝ) / l := by positivity
    have h2 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have h3 : 0 ≤ (M : ℝ) * ((d : ℝ) - l) := mul_nonneg (by positivity) (by linarith)
    rw [hDen]; linarith
  have hfrac : (M : ℝ) * ((d : ℝ) - l) / Den ≤ ε := by linarith
  rw [div_le_iff₀ hDpos] at hfrac
  have hl2 : (r : ℝ) ≤ 2 * l := by
    have : r ≤ 2 * l := by omega
    exact_mod_cast this
  have hl3 : 2 * (l : ℝ) ≤ r + 1 := by
    have : 2 * l ≤ r + 1 := by omega
    exact_mod_cast this
  exact arith M d r l N ε hMr hd2 (by exact_mod_cast hr) (by exact_mod_cast hrd) hl1r hl2 hl3 hε hε'
    (Nat.cast_nonneg N) hfrac
