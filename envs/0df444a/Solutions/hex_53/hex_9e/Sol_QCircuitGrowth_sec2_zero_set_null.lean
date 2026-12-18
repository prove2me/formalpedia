-- Prove2me | solution 1 for QCircuitGrowth.sec2_zero_set_null
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:53:41.378036+00:00
-- url     : https://prove2.me/submissions/90a408c7-385b-49d7-9d07-fe89dd92231c

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Theorems.hex_2f.hex_41.Thm_HKOT23_FiniteSampler_two_level_special_unitary_generation
import Theorems.hex_86.hex_71.Thm_MeasureTheory_volume_setOf_mvPolynomial_eval_eq_zero

open MeasureTheory

open QCircuitGrowth

namespace ZSN

/-! ### Rational functions of `u ∈ ℝ³` with denominator a power of `1 + |u|²` -/

/-- The common denominator `1 + |u|²`. -/
noncomputable def den (u : Fin 3 → ℝ) : ℝ := 1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

lemma den_pos (u : Fin 3 → ℝ) : 0 < den u := by
  unfold den; positivity

/-- `den` as a polynomial. -/
noncomputable def denP : MvPolynomial (Fin 3) ℝ :=
  1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

lemma eval_denP (u : Fin 3 → ℝ) : MvPolynomial.eval u denP = den u := by
  simp [denP, den]

/-- `f` is a polynomial divided by a power of `den`. -/
def IsRP (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ (R : MvPolynomial (Fin 3) ℝ) (N : ℕ), ∀ u, f u * den u ^ N = MvPolynomial.eval u R

lemma IsRP.const (c : ℝ) : IsRP (fun _ => c) := ⟨MvPolynomial.C c, 0, fun u => by simp⟩

lemma IsRP.add {f g : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) (hg : IsRP g) :
    IsRP (fun u => f u + g u) := by
  obtain ⟨R, N, hR⟩ := hf
  obtain ⟨S, M, hS⟩ := hg
  refine ⟨R * denP ^ M + S * denP ^ N, N + M, fun u => ?_⟩
  simp only [map_add, map_mul, map_pow, eval_denP, ← hR u, ← hS u]
  ring

lemma IsRP.mul {f g : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) (hg : IsRP g) :
    IsRP (fun u => f u * g u) := by
  obtain ⟨R, N, hR⟩ := hf
  obtain ⟨S, M, hS⟩ := hg
  refine ⟨R * S, N + M, fun u => ?_⟩
  simp only [map_mul, ← hR u, ← hS u]
  ring

lemma IsRP.neg {f : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) : IsRP (fun u => -f u) := by
  have := (IsRP.const (-1)).mul hf
  simpa using this

lemma IsRP.sub {f g : (Fin 3 → ℝ) → ℝ} (hf : IsRP f) (hg : IsRP g) :
    IsRP (fun u => f u - g u) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsRP.div_den (R : MvPolynomial (Fin 3) ℝ) :
    IsRP (fun u => MvPolynomial.eval u R / den u) :=
  ⟨R, 1, fun u => by rw [pow_one, div_mul_cancel₀ _ (den_pos u).ne']⟩

lemma IsRP.sum {ι : Type} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ) (hf : ∀ i, IsRP (f i)) :
    IsRP (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRP.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

lemma IsRP.eval {σ : Type} (g : σ → (Fin 3 → ℝ) → ℝ) (hg : ∀ c, IsRP (g c))
    (p : MvPolynomial σ ℝ) : IsRP (fun u => MvPolynomial.eval (fun c => g c u) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using IsRP.const a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hg c)

/-- Complex-valued version: real and imaginary parts are in `IsRP`. -/
def IsRPC (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  IsRP (fun u => (f u).re) ∧ IsRP (fun u => (f u).im)

lemma IsRPC.const (c : ℂ) : IsRPC (fun _ => c) := ⟨IsRP.const _, IsRP.const _⟩

lemma IsRPC.add {f g : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) (hg : IsRPC g) :
    IsRPC (fun u => f u + g u) :=
  ⟨by simpa using hf.1.add hg.1, by simpa using hf.2.add hg.2⟩

lemma IsRPC.mul {f g : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) (hg : IsRPC g) :
    IsRPC (fun u => f u * g u) :=
  ⟨by simpa [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2),
   by simpa [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

lemma IsRPC.neg {f : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) : IsRPC (fun u => -f u) :=
  ⟨by simpa using hf.1.neg, by simpa using hf.2.neg⟩

lemma IsRPC.star {f : (Fin 3 → ℝ) → ℂ} (hf : IsRPC f) : IsRPC (fun u => star (f u)) :=
  ⟨by simpa using hf.1, by simpa using hf.2.neg⟩

lemma IsRPC.sum {ι : Type} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℂ) (hf : ∀ i, IsRPC (f i)) :
    IsRPC (fun u => ∑ i ∈ s, f i u) :=
  ⟨by simpa [Complex.re_sum] using IsRP.sum s (fun i u => (f i u).re) (fun i => (hf i).1),
   by simpa [Complex.im_sum] using IsRP.sum s (fun i u => (f i u).im) (fun i => (hf i).2)⟩

/-! ### A rational parametrization of `SU(2)` (inverse stereographic projection) -/

/-- Real part of the `(0,0)` entry. -/
noncomputable def aRe (u : Fin 3 → ℝ) : ℝ := (1 - u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2) / den u

noncomputable def aIm (u : Fin 3 → ℝ) : ℝ := 2 * u 0 / den u

noncomputable def bRe (u : Fin 3 → ℝ) : ℝ := 2 * u 1 / den u

noncomputable def bIm (u : Fin 3 → ℝ) : ℝ := 2 * u 2 / den u

noncomputable def aC (u : Fin 3 → ℝ) : ℂ := (aRe u : ℂ) + (aIm u : ℂ) * Complex.I

noncomputable def bC (u : Fin 3 → ℝ) : ℂ := (bRe u : ℂ) + (bIm u : ℂ) * Complex.I

@[simp] lemma aC_re (u : Fin 3 → ℝ) : (aC u).re = aRe u := by simp [aC]
@[simp] lemma aC_im (u : Fin 3 → ℝ) : (aC u).im = aIm u := by simp [aC]
@[simp] lemma bC_re (u : Fin 3 → ℝ) : (bC u).re = bRe u := by simp [bC]
@[simp] lemma bC_im (u : Fin 3 → ℝ) : (bC u).im = bIm u := by simp [bC]

lemma isRPC_aC : IsRPC aC := by
  constructor
  · have := IsRP.div_den (1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2)
    simpa [aRe] using this
  · have := IsRP.div_den (2 * MvPolynomial.X 0)
    simpa [aIm] using this

lemma isRPC_bC : IsRPC bC := by
  constructor
  · have := IsRP.div_den (2 * MvPolynomial.X 1)
    simpa [bRe] using this
  · have := IsRP.div_den (2 * MvPolynomial.X 2)
    simpa [bIm] using this

lemma normSq_sum (u : Fin 3 → ℝ) : aRe u ^ 2 + aIm u ^ 2 + bRe u ^ 2 + bIm u ^ 2 = 1 := by
  have h := (den_pos u).ne'
  simp only [aRe, aIm, bRe, bIm, div_pow]
  field_simp
  unfold den
  ring

/-- The matrix `[[a, -b̄], [b, ā]]`. -/
noncomputable def S2mat (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![aC u, -star (bC u); bC u, star (aC u)]

lemma S2mat_mem (u : Fin 3 → ℝ) : S2mat u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h := normSq_sum u
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S2mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;>
      constructor <;> nlinarith [h]
  · simp [S2mat, Matrix.det_fin_two, Complex.ext_iff]
    constructor <;> nlinarith [h]

/-! ### Structure of `SU(2)` and surjectivity of the parametrization (up to `-1`) -/

lemma su2_struct (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    W 1 1 = star (W 0 0) ∧ W 0 1 = -star (W 1 0) ∧
      (W 0 0).re ^ 2 + (W 0 0).im ^ 2 + (W 1 0).re ^ 2 + (W 1 0).im ^ 2 = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hW
  obtain ⟨hU, hdet⟩ := hW
  have h1 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hinv : W⁻¹ = star W := Matrix.inv_eq_left_inv h1
  have hadj : W⁻¹ = W.adjugate := by
    rw [Matrix.inv_def, hdet]; simp
  have hstar : star W = W.adjugate := hinv.symm.trans hadj
  rw [Matrix.adjugate_fin_two] at hstar
  have e00 := congrFun (congrFun hstar 0) 0
  have e01 := congrFun (congrFun hstar 0) 1
  simp [Matrix.star_apply] at e00 e01
  have h00 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] at h00
  have e01' : star (W 1 0) = -W 0 1 := e01
  refine ⟨e00.symm, ?_, ?_⟩
  · rw [e01', neg_neg]
  · nlinarith [h00.1]

/-- The point `e₁ = (1,0,0)`. -/
def e1 : Fin 3 → ℝ := ![1, 0, 0]

lemma S2mat_e1_sq : S2mat e1 * S2mat e1 = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [S2mat, aC, bC, aRe, aIm, bRe, bIm, den, e1, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] <;> norm_num

lemma eq_S2mat_e1_sq (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hre : (W 0 0).re = -1) : W = S2mat e1 * S2mat e1 := by
  obtain ⟨h11, h01, hn⟩ := su2_struct W hW
  rw [hre] at hn
  have hi : (W 0 0).im = 0 := by nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im]
  have hp : (W 1 0).re = 0 := by nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im]
  have hq : (W 1 0).im = 0 := by nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im]
  have h00 : W 0 0 = -1 := Complex.ext (by simp [hre]) (by simp [hi])
  have h10 : W 1 0 = 0 := Complex.ext (by simp [hp]) (by simp [hq])
  rw [S2mat_e1_sq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h00, h10, h11, h01]

lemma S2_inverse (r i p q : ℝ) (hn : r ^ 2 + i ^ 2 + p ^ 2 + q ^ 2 = 1) (hpos : 0 < 1 + r) :
    aRe ![i / (1 + r), p / (1 + r), q / (1 + r)] = r ∧
    aIm ![i / (1 + r), p / (1 + r), q / (1 + r)] = i ∧
    bRe ![i / (1 + r), p / (1 + r), q / (1 + r)] = p ∧
    bIm ![i / (1 + r), p / (1 + r), q / (1 + r)] = q := by
  set v : Fin 3 → ℝ := ![i / (1 + r), p / (1 + r), q / (1 + r)] with hv
  have hv0 : v 0 = i / (1 + r) := rfl
  have hv1 : v 1 = p / (1 + r) := rfl
  have hv2 : v 2 = q / (1 + r) := rfl
  have hd0 : (1 + r) ≠ 0 := hpos.ne'
  have hden : den v = 2 / (1 + r) := by
    rw [den, hv0, hv1, hv2]
    field_simp
    nlinarith [hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aRe, hden, hv0, hv1, hv2]
    field_simp
    nlinarith [hn]
  · rw [aIm, hden, hv0]
    field_simp
  · rw [bRe, hden, hv1]
    field_simp
  · rw [bIm, hden, hv2]
    field_simp

lemma exists_S2mat (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hre : (W 0 0).re ≠ -1) : ∃ v, S2mat v = W := by
  obtain ⟨h11, h01, hn⟩ := su2_struct W hW
  have hr1 : -1 ≤ (W 0 0).re := by
    nlinarith [sq_nonneg (W 0 0).im, sq_nonneg (W 1 0).re, sq_nonneg (W 1 0).im,
      sq_nonneg ((W 0 0).re + 1)]
  have hpos : 0 < 1 + (W 0 0).re := by
    rcases lt_or_eq_of_le hr1 with h | h
    · linarith
    · exact absurd h.symm hre
  obtain ⟨h1, h2, h3, h4⟩ := S2_inverse _ _ _ _ hn hpos
  have ha : aC ![(W 0 0).im / (1 + (W 0 0).re), (W 1 0).re / (1 + (W 0 0).re),
      (W 1 0).im / (1 + (W 0 0).re)] = W 0 0 := Complex.ext (by simp [h1]) (by simp [h2])
  have hb : bC ![(W 0 0).im / (1 + (W 0 0).re), (W 1 0).re / (1 + (W 0 0).re),
      (W 1 0).im / (1 + (W 0 0).re)] = W 1 0 := Complex.ext (by simp [h3]) (by simp [h4])
  refine ⟨![(W 0 0).im / (1 + (W 0 0).re), (W 1 0).re / (1 + (W 0 0).re),
      (W 1 0).im / (1 + (W 0 0).re)], ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [S2mat, ha, hb, h11, h01]

/-! ### Two-level embedding into `SU(4)` and the families of group elements -/

/-- `W ↦ reindex e e (fromBlocks W 0 0 1)`: `W` acting on the two levels picked by `e`. -/
noncomputable def emb (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex e e (Matrix.fromBlocks W 0 0 1)

lemma emb_mul (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (W₁ W₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    emb e (W₁ * W₂) = emb e W₁ * emb e W₂ := by
  simp only [emb, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma emb_one (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) : emb e 1 = 1 := by
  simp [emb, Matrix.fromBlocks_one]

lemma emb_star (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    emb e (star W) = star (emb e W) := by
  simp only [emb, Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
  simp

lemma emb_mem (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    emb e W ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hW ⊢
  obtain ⟨hU, hdet⟩ := hW
  constructor
  · rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    rw [← emb_star, ← emb_mul, hU, emb_one]
  · simp only [emb, Matrix.det_reindex_self]
    rw [Matrix.det_fromBlocks_zero₂₁, hdet]
    simp

/-- The element of `SU(4)` given by the parameter `u` at the levels `e`. -/
noncomputable def g4 (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (u : Fin 3 → ℝ) : SU4 :=
  ⟨emb e (S2mat u), emb_mem e (S2mat_mem u)⟩

/-- Indices of the families: a choice of two levels and a coordinate of `SU(4)^m`. -/
abbrev Idx (m : ℕ) := (Fin 2 ⊕ Fin 2 ≃ Fin 4) × Fin m

/-- The family `u ↦ (1, …, g4 e u, …, 1)` (the non-trivial entry at coordinate `i`). -/
noncomputable def fam (m : ℕ) (j : Idx m) (u : Fin 3 → ℝ) : Config m :=
  Pi.mulSingle j.2 (g4 j.1 u)

lemma S2mat_zero : S2mat 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [S2mat, aC, bC, aRe, aIm, bRe, bIm, den]

lemma S2mat_neg (u : Fin 3 → ℝ) : S2mat (-u) = star (S2mat u) := by
  have hd : den (-u) = den u := by simp [den]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [S2mat, aC, bC, aRe, aIm, bRe, bIm, hd, Complex.ext_iff, Matrix.star_apply] <;>
    (try constructor) <;> ring

lemma fam_zero (m : ℕ) (j : Idx m) : fam m j 0 = 1 := by
  have : g4 j.1 0 = 1 := Subtype.ext (by simp [g4, S2mat_zero, emb_one])
  simp [fam, this]

lemma fam_neg (m : ℕ) (j : Idx m) (u : Fin 3 → ℝ) : fam m j (-u) = (fam m j u)⁻¹ := by
  have : g4 j.1 (-u) = (g4 j.1 u)⁻¹ := Subtype.ext (by
    show emb j.1 (S2mat (-u)) = star (emb j.1 (S2mat u))
    rw [S2mat_neg, emb_star])
  simp [fam, this, Pi.mulSingle_inv]

/-- The union of the ranges of all families. -/
def G0 (m : ℕ) : Set (Config m) := ⋃ j : Idx m, Set.range (fam m j)

lemma closure_G0 (m : ℕ) : Subgroup.closure (G0 m) = ⊤ := by
  set H := Subgroup.closure (G0 m) with hH
  have hmem : ∀ (j : Idx m) (u : Fin 3 → ℝ), fam m j u ∈ H := fun j u =>
    Subgroup.subset_closure (Set.mem_iUnion.2 ⟨j, u, rfl⟩)
  have hsingle : ∀ (i : Fin m) (g : SU4), Pi.mulSingle i g ∈ H := by
    intro i
    let Hi : Subgroup (Matrix.specialUnitaryGroup (Fin (2 + 2)) ℂ) :=
      H.comap (MonoidHom.mulSingle (fun _ : Fin m => SU4) i)
    have hHi : Hi = ⊤ := by
      apply HKOT23.FiniteSampler.two_level_special_unitary_generation 2 Hi
      intro e W U hU
      show Pi.mulSingle i U ∈ H
      by_cases hre : (W.val 0 0).re = -1
      · have hW1 := eq_S2mat_e1_sq W.val W.prop hre
        have hU' : U = g4 e e1 * g4 e e1 := Subtype.ext (by
          show U.val = emb e (S2mat e1) * emb e (S2mat e1)
          rw [← emb_mul, ← hW1]
          exact hU)
        rw [hU', Pi.mulSingle_mul]
        exact H.mul_mem (hmem (e, i) e1) (hmem (e, i) e1)
      · obtain ⟨v, hv⟩ := exists_S2mat W.val W.prop hre
        have hU' : U = g4 e v := Subtype.ext (by
          show U.val = emb e (S2mat v)
          rw [hv]
          exact hU)
        rw [hU']
        exact hmem (e, i) v
    intro g
    have : g ∈ Hi := hHi ▸ Subgroup.mem_top g
    exact this
  rw [eq_top_iff]
  intro x _
  have key : ∀ s : Finset (Fin m), (fun t => if t ∈ s then x t else 1) ∈ H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun t : Fin m => if t ∈ (∅ : Finset (Fin m)) then x t else 1) = 1 := by
        funext t; simp
      rw [this]; exact H.one_mem
    | insert a s ha ih =>
      have : (fun t => if t ∈ insert a s then x t else 1) =
          (fun t => if t ∈ s then x t else 1) * Pi.mulSingle a (x a) := by
        funext t
        by_cases hta : t = a
        · subst hta; simp [ha]
        · simp [hta]
      rw [this]
      exact H.mul_mem ih (hsingle a (x a))
  have := key Finset.univ
  simpa using this

/-! ### The families are rational in the parameter -/

lemma isRPC_emb (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) (c d : Fin 4) :
    IsRPC (fun u => emb e (S2mat u) c d) := by
  simp only [emb, Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize e.symm c = x
  generalize e.symm d = y
  rcases x with a | a <;> rcases y with b | b
  · simp only [Matrix.fromBlocks_apply₁₁]
    fin_cases a <;> fin_cases b
    · simpa [S2mat] using isRPC_aC
    · simpa [S2mat] using isRPC_bC.star.neg
    · simpa [S2mat] using isRPC_bC
    · simpa [S2mat] using isRPC_aC.star
  · simpa using IsRPC.const 0
  · simpa using IsRPC.const 0
  · simpa using IsRPC.const _

lemma isRP_coord (m : ℕ) (j : Idx m) (h x : Config m) (c : Fin m × Fin 4 × Fin 4 × Bool) :
    IsRP (fun u => configCoord (h * fam m j u * x) c) := by
  obtain ⟨t, a, b, s⟩ := c
  have hent : (fun u => ((h * fam m j u * x) t : Matrix (Fin 4) (Fin 4) ℂ) a b) =
      fun u => ∑ d, (∑ c, (h t : Matrix (Fin 4) (Fin 4) ℂ) a c *
        ((fam m j u t : SU4) : Matrix (Fin 4) (Fin 4) ℂ) c d) * (x t : Matrix (Fin 4) (Fin 4) ℂ) d b := by
    funext u
    simp [Matrix.mul_apply]
  have hC : IsRPC (fun u => ((h * fam m j u * x) t : Matrix (Fin 4) (Fin 4) ℂ) a b) := by
    rw [hent]
    apply IsRPC.sum
    intro d
    apply IsRPC.mul _ (IsRPC.const _)
    apply IsRPC.sum
    intro c
    apply IsRPC.mul (IsRPC.const _)
    by_cases ht : t = j.2
    · subst ht
      simpa [fam, g4] using isRPC_emb j.1 c d
    · simpa [fam, Pi.mulSingle_eq_of_ne ht] using IsRPC.const _
  cases s
  · simpa [configCoord] using hC.1
  · simpa [configCoord] using hC.2

lemma null_of_ne {m : ℕ} (p : MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ) (j : Idx m)
    (h x : Config m)
    (hne : ∃ u, MvPolynomial.eval (configCoord (h * fam m j u * x)) p ≠ 0) :
    volume {u | MvPolynomial.eval (configCoord (h * fam m j u * x)) p = 0} = 0 := by
  obtain ⟨R, N, hR⟩ := IsRP.eval (fun c u => configCoord (h * fam m j u * x) c)
    (fun c => isRP_coord m j h x c) p
  obtain ⟨u₀, hu₀⟩ := hne
  have hR0 : R ≠ 0 := by
    intro hR0
    have := hR u₀
    rw [hR0, map_zero] at this
    exact hu₀ (by
      have hd : den u₀ ^ N ≠ 0 := pow_ne_zero _ (den_pos u₀).ne'
      exact (mul_eq_zero.mp this).resolve_right hd)
  apply measure_mono_null _ (MeasureTheory.volume_setOf_mvPolynomial_eval_eq_zero R hR0)
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu ⊢
  rw [← hR u]
  simp [hu]

/-! ### Continuity -/

lemma continuous_S2mat : Continuous S2mat := by
  have hd : ∀ u, den u ≠ 0 := fun u => (den_pos u).ne'
  have hden : Continuous den := by unfold den; fun_prop
  have h1 : Continuous aRe := by
    unfold aRe; exact Continuous.div (by fun_prop) hden hd
  have h2 : Continuous aIm := by
    unfold aIm; exact Continuous.div (by fun_prop) hden hd
  have h3 : Continuous bRe := by
    unfold bRe; exact Continuous.div (by fun_prop) hden hd
  have h4 : Continuous bIm := by
    unfold bIm; exact Continuous.div (by fun_prop) hden hd
  have ha : Continuous aC := by unfold aC; fun_prop
  have hb : Continuous bC := by unfold bC; fun_prop
  refine continuous_pi fun a => continuous_pi fun b => ?_
  fin_cases a <;> fin_cases b
  · show Continuous fun u => aC u
    exact ha
  · show Continuous fun u => -star (bC u)
    exact hb.star.neg
  · show Continuous fun u => bC u
    exact hb
  · show Continuous fun u => star (aC u)
    exact ha.star

lemma continuous_emb (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) :
    Continuous (fun W : Matrix (Fin 2) (Fin 2) ℂ => emb e W) := by
  refine continuous_pi fun c => continuous_pi fun d => ?_
  simp only [emb, Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize e.symm c = x
  generalize e.symm d = y
  rcases x with a | a <;> rcases y with b | b
  · simp only [Matrix.fromBlocks_apply₁₁]
    exact (continuous_apply b).comp (continuous_apply a)
  · simp only [Matrix.fromBlocks_apply₁₂]
    exact continuous_const
  · simp only [Matrix.fromBlocks_apply₂₁]
    exact continuous_const
  · simp only [Matrix.fromBlocks_apply₂₂]
    exact continuous_const

lemma continuous_fam (m : ℕ) (j : Idx m) : Continuous (fam m j) := by
  have hg : Continuous (g4 j.1) :=
    Continuous.subtype_mk ((continuous_emb j.1).comp continuous_S2mat) _
  exact (continuous_mulSingle j.2).comp hg

lemma continuous_configCoord (m : ℕ) : Continuous (fun x : Config m => configCoord x) := by
  refine continuous_pi fun c => ?_
  obtain ⟨t, a, b, s⟩ := c
  have h1 : Continuous (fun x : Config m => ((x t : SU4) : Matrix (Fin 4) (Fin 4) ℂ)) :=
    continuous_subtype_val.comp (continuous_apply t)
  have h : Continuous (fun x : Config m => ((x t : SU4) : Matrix (Fin 4) (Fin 4) ℂ) a b) :=
    (continuous_apply_apply a b).comp h1
  cases s
  · have e : (fun x : Config m => configCoord x (t, a, b, false)) =
        fun x => (((x t : SU4) : Matrix (Fin 4) (Fin 4) ℂ) a b).re := by
      funext x; simp [configCoord]
    rw [e]; exact Complex.continuous_re.comp h
  · have e : (fun x : Config m => configCoord x (t, a, b, true)) =
        fun x => (((x t : SU4) : Matrix (Fin 4) (Fin 4) ℂ) a b).im := by
      funext x; simp [configCoord]
    rw [e]; exact Complex.continuous_im.comp h

/-! ### Averaging over a family -/

/-- The uniform probability measure on the unit cube of `ℝ³`. -/
noncomputable def ν3 : Measure (Fin 3 → ℝ) := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure ν3 := by
  constructor
  simp [ν3, Real.volume_Icc_pi]

instance haarProd_prob (m : ℕ) : IsProbabilityMeasure (haarProd m) := by
  unfold haarProd; infer_instance

instance haarProd_inv (m : ℕ) : (haarProd m).IsMulLeftInvariant := by
  unfold haarProd; infer_instance

lemma avg {m : ℕ} (Φ : (Fin 3 → ℝ) → Config m) (hΦ : Continuous Φ) (Y : Set (Config m))
    (hY : IsClosed Y) :
    haarProd m Y = ∫⁻ x, ν3 {u | Φ u * x ∈ Y} ∂(haarProd m) := by
  have hcont : Continuous (fun p : (Fin 3 → ℝ) × Config m => Φ p.1 * p.2) :=
    (hΦ.comp continuous_fst).mul continuous_snd
  have hE : MeasurableSet {p : (Fin 3 → ℝ) × Config m | Φ p.1 * p.2 ∈ Y} :=
    (hY.preimage hcont).measurableSet
  have h1 := Measure.prod_apply (μ := ν3) (ν := haarProd m) hE
  have h2 := Measure.prod_apply_symm (μ := ν3) (ν := haarProd m) hE
  have h3 : ∀ u, haarProd m (Prod.mk u ⁻¹' {p : (Fin 3 → ℝ) × Config m | Φ p.1 * p.2 ∈ Y}) =
      haarProd m Y := fun u => measure_preimage_mul (haarProd m) (Φ u) Y
  simp only [h3, lintegral_const, measure_univ, mul_one] at h1
  rw [← h1, h2]
  rfl

/-- `Y(S) = {x | q(h x) = 0 for all h ∈ S}`. -/
def Ys {m : ℕ} (q : Config m → ℝ) (S : Set (Config m)) : Set (Config m) :=
  {x | ∀ h ∈ S, q (h * x) = 0}

lemma Ys_closed {m : ℕ} {q : Config m → ℝ} (hq : Continuous q) (S : Set (Config m)) :
    IsClosed (Ys q S) := by
  have : Ys q S = ⋂ h ∈ S, (fun x => q (h * x)) ⁻¹' {0} := by
    ext x; simp [Ys]
  rw [this]
  exact isClosed_biInter fun h _ =>
    isClosed_singleton.preimage (hq.comp (continuous_const.mul continuous_id))

open scoped Pointwise in
lemma step {m : ℕ} (q : Config m → ℝ) (hq : Continuous q) (Φ : (Fin 3 → ℝ) → Config m)
    (hΦ : Continuous Φ)
    (hnull : ∀ h x, (∃ u, q (h * Φ u * x) ≠ 0) → volume {u | q (h * Φ u * x) = 0} = 0)
    (S : Set (Config m)) :
    haarProd m (Ys q S) ≤ haarProd m (Ys q (S * Set.range Φ)) := by
  rw [avg Φ hΦ _ (Ys_closed hq S)]
  calc ∫⁻ x, ν3 {u | Φ u * x ∈ Ys q S} ∂haarProd m
      ≤ ∫⁻ x, (Ys q (S * Set.range Φ)).indicator 1 x ∂haarProd m := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Ys q (S * Set.range Φ)
        · rw [Set.indicator_of_mem hx]
          exact prob_le_one
        · rw [Set.indicator_of_notMem hx]
          simp only [Ys, Set.mem_ofPred_eq, not_forall] at hx
          obtain ⟨g, hg, hgx⟩ := hx
          obtain ⟨h, hh, _, ⟨u₀, rfl⟩, rfl⟩ := hg
          have hv := hnull h x ⟨u₀, by simpa [mul_assoc] using hgx⟩
          apply le_of_eq
          show ν3 {u | Φ u * x ∈ Ys q S} = 0
          have hv' : ν3 {u | q (h * Φ u * x) = 0} = 0 :=
            le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq hv)) bot_le
          apply measure_mono_null _ hv'
          intro u hu
          simp only [Ys, Set.mem_ofPred_eq] at hu ⊢
          simpa [mul_assoc] using hu h hh
    _ = haarProd m (Ys q (S * Set.range Φ)) :=
        lintegral_indicator_one (Ys_closed hq _).measurableSet

/-! ### Iteration and conclusion -/

open scoped Pointwise

/-- The product set `range Φ_{j₁} ⋯ range Φ_{j_r}` along a list of families. -/
def P {m : ℕ} (ℓ : List (Idx m)) : Set (Config m) :=
  (ℓ.map fun j => Set.range (fam m j)).prod

lemma one_mem_P {m : ℕ} (ℓ : List (Idx m)) : (1 : Config m) ∈ P ℓ := by
  induction ℓ with
  | nil => simp [P]
  | cons j ℓ ih =>
    simp only [P, List.map_cons, List.prod_cons] at ih ⊢
    exact Set.mem_mul.2 ⟨1, ⟨0, fam_zero m j⟩, 1, ih, mul_one 1⟩

lemma range_subset_P {m : ℕ} (j : Idx m) (ℓ : List (Idx m)) (hj : j ∈ ℓ) :
    Set.range (fam m j) ⊆ P ℓ := by
  induction ℓ with
  | nil => simp at hj
  | cons k ℓ ih =>
    have h1 := one_mem_P ℓ
    simp only [P, List.map_cons, List.prod_cons] at h1 ih ⊢
    rcases List.mem_cons.1 hj with rfl | h
    · exact Set.subset_mul_left _ h1
    · exact (ih h).trans (Set.subset_mul_right _ ⟨0, fam_zero m k⟩)

lemma stepL {m : ℕ} (q : Config m → ℝ) (hq : Continuous q)
    (hnull : ∀ (j : Idx m) h x, (∃ u, q (h * fam m j u * x) ≠ 0) →
      volume {u | q (h * fam m j u * x) = 0} = 0)
    (ℓ : List (Idx m)) (S : Set (Config m)) :
    haarProd m (Ys q S) ≤ haarProd m (Ys q (S * P ℓ)) := by
  induction ℓ generalizing S with
  | nil => simp [P]
  | cons j ℓ ih =>
    have h1 := step q hq (fam m j) (continuous_fam m j) (hnull j) S
    have h2 := ih (S * Set.range (fam m j))
    simp only [P, List.map_cons, List.prod_cons] at h2 ⊢
    rw [← mul_assoc]
    exact h1.trans h2

theorem main (m : ℕ) (p : MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ)
    (hp : ∃ x : Config m, MvPolynomial.eval (configCoord x) p ≠ 0) :
    haarProd m {x | MvPolynomial.eval (configCoord x) p = 0} = 0 := by
  classical
  set q : Config m → ℝ := fun x => MvPolynomial.eval (configCoord x) p with hqdef
  have hq : Continuous q := (MvPolynomial.continuous_eval p).comp (continuous_configCoord m)
  have hnull : ∀ (j : Idx m) h x, (∃ u, q (h * fam m j u * x) ≠ 0) →
      volume {u | q (h * fam m j u * x) = 0} = 0 := fun j h x hne => null_of_ne p j h x hne
  set L : List (Idx m) := (Finset.univ : Finset (Idx m)).toList with hL
  set S1 : Set (Config m) := P L with hS1
  have h1S1 : (1 : Config m) ∈ S1 := one_mem_P L
  have hG0 : G0 m ⊆ S1 := by
    intro g hg
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hg
    exact range_subset_P j L (by simp [hL]) hj
  have hpow : ∀ N : ℕ, haarProd m (Ys q {1}) ≤ haarProd m (Ys q (S1 ^ N)) := by
    intro N
    induction N with
    | zero => rw [pow_zero, ← Set.singleton_one]
    | succ N ih =>
      rw [pow_succ]
      exact ih.trans (stepL q hq hnull L (S1 ^ N))
  have hmono : Monotone (fun N : ℕ => S1 ^ N) := by
    apply monotone_nat_of_le_succ
    intro N
    show S1 ^ N ⊆ S1 ^ (N + 1)
    rw [pow_succ]
    exact Set.subset_mul_left _ h1S1
  have hanti : Antitone (fun N : ℕ => Ys q (S1 ^ N)) := by
    intro a b hab x hx h hh
    exact hx h (hmono hab hh)
  have hall : ∀ g : Config m, ∃ N : ℕ, g ∈ S1 ^ N := by
    let Mon : Submonoid (Config m) :=
      { carrier := ⋃ N : ℕ, S1 ^ N
        mul_mem' := by
          intro a b ha hb
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
          obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hb
          exact Set.mem_iUnion.2 ⟨i + k, by rw [pow_add]; exact Set.mul_mem_mul hi hk⟩
        one_mem' := Set.mem_iUnion.2 ⟨0, by simp⟩ }
    have hsub : Submonoid.closure (G0 m) ≤ Mon := by
      rw [Submonoid.closure_le]
      intro g hg
      exact Set.mem_iUnion.2 ⟨1, by simpa using hG0 hg⟩
    have hsymm : (G0 m)⁻¹ ⊆ G0 m := by
      intro g hg
      obtain ⟨j, u, hu⟩ := Set.mem_iUnion.1 (Set.mem_inv.1 hg)
      refine Set.mem_iUnion.2 ⟨j, -u, ?_⟩
      rw [fam_neg, hu, inv_inv]
    intro g
    have hg : g ∈ (Subgroup.closure (G0 m)).toSubmonoid := by
      rw [closure_G0]; exact Subgroup.mem_top g
    rw [Subgroup.closure_toSubmonoid, Set.union_eq_left.2 hsymm] at hg
    exact Set.mem_iUnion.1 (hsub hg)
  have hinter : (⋂ N : ℕ, Ys q (S1 ^ N)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨x0, hx0⟩ := hp
    obtain ⟨N, hN⟩ := hall (x0 * x⁻¹)
    have := hx N (x0 * x⁻¹) hN
    simp only [inv_mul_cancel_right] at this
    exact hx0 this
  have hlim := hanti.measure_iInter (μ := haarProd m)
    (fun N => (Ys_closed hq _).measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have hZ : {x | MvPolynomial.eval (configCoord x) p = 0} = Ys q {1} := by
    ext x; simp [Ys, q]
  rw [hZ]
  apply le_antisymm _ bot_le
  calc haarProd m (Ys q {1}) ≤ ⨅ N, haarProd m (Ys q (S1 ^ N)) := le_iInf hpow
    _ = haarProd m (⋂ N, Ys q (S1 ^ N)) := hlim.symm
    _ = 0 := by rw [hinter, measure_empty]

end ZSN

open ZSN in
/-- Section II (arXiv:2205.05668v1, p. 1): the zero set of a real polynomial in the real coordinates
of `SU(4)^m` that is not identically zero on `SU(4)^m` has Haar measure zero. -/
theorem solution (m : ℕ) (p : MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ)
    (hp : ∃ x : Config m, MvPolynomial.eval (configCoord x) p ≠ 0) :
    haarProd m {x | MvPolynomial.eval (configCoord x) p = 0} = 0 :=
  ZSN.main m p hp
