-- Prove2me | solution 1 for CatalyticLorenzRE.corollary_23
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:30:30.539003+00:00
-- url     : https://prove2.me/submissions/497c9845-50cd-4613-85f3-77f6ed54509d

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE
namespace L22

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma conj_trace (U : Matrix ι ι ℂ) (hU : star U * U = 1) (X : Matrix ι ι ℂ) :
    (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma diag_trace (d : ι → ℂ) (Y : Matrix ι ι ℂ) :
    (Y * diagonal d).trace = ∑ i, Y i i * d i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]

lemma core {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {Λ : Matrix ι ι ℂ} (hΛ : Pair.IsEffect Λ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (Λ * M).trace.re = ∑ i, w i * hM.eigenvalues i := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) * star U := by
    have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Function.comp_def] using this
  set Λ' := star U * Λ * U with hΛ'
  have h1 : Λ'.PosSemidef := hΛ.1.conjTranspose_mul_mul_same U
  have h2 : (1 - Λ').PosSemidef := by
    have := hΛ.2.conjTranspose_mul_mul_same U
    have e : Uᴴ * (1 - Λ) * U = 1 - Λ' := by
      rw [hΛ', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      have : Uᴴ * U = 1 := hU
      rw [this]; rfl
    rwa [e] at this
  refine ⟨fun i => (Λ' i i).re, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := h1.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.1 this).1
  · have := h2.diag_nonneg (i := i)
    have := (Complex.nonneg_iff.1 this).1
    simp at this
    linarith
  · have : (Λ * M).trace = (Λ' * diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))).trace := by
      set D := diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))
      conv_lhs => rw [hspec]
      have e : Λ * (U * D * star U) = (Λ * U * D) * star U := by
        simp only [Matrix.mul_assoc]
      rw [e, Matrix.trace_mul_comm, hΛ']
      simp only [Matrix.mul_assoc]
    rw [this, diag_trace]
    simp [Complex.re_sum]

lemma hockey_eq {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (cfc (fun x : ℝ => max x 0) M).trace.re = ∑ i, max (hM.eigenvalues i) 0 := by
  rw [hM.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  rw [conj_trace _ (Unitary.coe_star_mul_self hM.eigenvectorUnitary)]
  simp [Matrix.trace, Complex.re_sum, Function.comp_def]

lemma attain {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∃ Λ : Matrix ι ι ℂ, Pair.IsEffect Λ ∧ (Λ * M).trace.re = ∑ i, max (hM.eigenvalues i) 0 := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) * star U := by
    have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Function.comp_def] using this
  set w : ι → ℝ := fun i => if 0 < hM.eigenvalues i then 1 else 0 with hw
  refine ⟨U * diagonal (fun i => (w i : ℂ)) * star U, ⟨?_, ?_⟩, ?_⟩
  · have : (diagonal (fun i => (w i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simp only [hw]; split_ifs <;> simp
    exact this.mul_mul_conjTranspose_same U
  · have e : 1 - U * diagonal (fun i => (w i : ℂ)) * star U
        = U * diagonal (fun i => ((1 - w i : ℝ) : ℂ)) * star U := by
      have : diagonal (fun i => ((1 - w i : ℝ) : ℂ)) = 1 - diagonal (fun i => (w i : ℂ)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU']
    rw [e]
    have : (diagonal (fun i => ((1 - w i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simp only [hw]; split_ifs <;> simp
    exact this.mul_mul_conjTranspose_same U
  · set D := diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))
    set W := diagonal (fun i => (w i : ℂ))
    have e : U * W * star U * M = U * (W * D) * star U := by
      conv_lhs => rw [hspec]
      calc U * W * star U * (U * D * star U) = U * W * (star U * U) * D * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [e, conj_trace _ hU]
    simp [W, D, Matrix.trace, Complex.re_sum, Matrix.diagonal_mul_diagonal, hw]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · simp [max_eq_left h.le]
    · simp [max_eq_right (not_lt.1 h)]

lemma herm_M (A : Pair) (hA : A.IsState) (γ : ℝ) :
    (A.ρ - (γ : ℂ) • A.σ).IsHermitian := by
  have h1 := hA.1.1.isHermitian
  have h2 := hA.2.1.isHermitian
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1, h2]
  simp

lemma wle (w d : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : w * d ≤ max d 0 := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd]; nlinarith
  · rw [max_eq_right hd]; nlinarith

lemma cfc_spec {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((f (hM.eigenvalues i) : ℝ) : ℂ)) * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hM.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  simp [Function.comp_def]

lemma spec_eq {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa [Function.comp_def] using this

lemma uu {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    star (hM.eigenvectorUnitary : Matrix ι ι ℂ) * (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_star_mul_self hM.eigenvectorUnitary

lemma uu' {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix ι ι ℂ) * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_mul_star_self hM.eigenvectorUnitary

lemma diag_psd (w : ι → ℝ) (h : ∀ i, 0 ≤ w i) (U : Matrix ι ι ℂ) :
    (U * diagonal (fun i => ((w i : ℝ) : ℂ)) * star U).PosSemidef := by
  have : (diagonal (fun i => ((w i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast h i
  exact this.mul_mul_conjTranspose_same U

lemma diag_one_sub (w : ι → ℝ) :
    (1 : Matrix ι ι ℂ) - diagonal (fun i => ((w i : ℝ) : ℂ)) = diagonal (fun i => ((1 - w i : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma eff_of_w {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) :
    Pair.IsEffect ((hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => ((w i : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) := by
  refine ⟨diag_psd w h0 _, ?_⟩
  have e : 1 - (hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => ((w i : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ)
      = (hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => ((1 - w i : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [← diag_one_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, uu' hM]
  rw [e]
  exact diag_psd _ (fun i => by linarith [h1 i]) _


lemma tr_eff {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : ι → ℝ) :
    (((hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => ((w i : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) * M).trace.re = ∑ i, w i * hM.eigenvalues i := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU : star U * U = 1 := uu hM
  have hspec := spec_eq hM
  set D := diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))
  set W := diagonal (fun i => ((w i : ℝ) : ℂ))
  have e : U * W * star U * M = U * (W * D) * star U := by
    conv_lhs => rw [hspec]
    calc U * W * star U * (U * D * star U) = U * W * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [e, conj_trace _ hU]
  simp [W, D, Matrix.trace, Complex.re_sum, Matrix.diagonal_mul_diagonal]

lemma posProj_eq {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    posProj M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (((if 0 < hM.eigenvalues i then (1 : ℝ) else 0) : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold posProj; rw [cfc_spec hM]

lemma posProj_eff {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : Pair.IsEffect (posProj M) := by
  rw [posProj_eq hM]
  apply eff_of_w hM <;> intro i <;> split_ifs <;> norm_num

lemma posProj_tr {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (posProj M * M).trace.re = (cfc (fun x : ℝ => max x 0) M).trace.re := by
  rw [posProj_eq hM, tr_eff hM, hockey_eq hM]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · simp [max_eq_left h.le]
  · simp [max_eq_right (not_lt.1 h)]

lemma var_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {Λ : Matrix ι ι ℂ} (hΛ : Pair.IsEffect Λ) :
    (Λ * M).trace.re ≤ (cfc (fun x : ℝ => max x 0) M).trace.re := by
  rw [hockey_eq hM]
  obtain ⟨w, hw, hv⟩ := core hM hΛ
  rw [hv]
  exact Finset.sum_le_sum (fun i _ => wle _ _ (hw i).1 (hw i).2)

/-- trace of product of PSD matrices is nonnegative -/
lemma tr_mul_nonneg {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  have hH := hY.isHermitian
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU : star U * U = 1 := uu hH
  have hspec := spec_eq hH
  set D := diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))
  have e : (X * Y).trace = (star U * X * U * D).trace := by
    conv_lhs => rw [hspec]
    calc (X * (U * D * star U)).trace = ((X * U * D) * star U).trace := by simp only [Matrix.mul_assoc]
      _ = (star U * (X * U * D)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e, diag_trace]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have h1 : (star U * X * U).PosSemidef := hX.conjTranspose_mul_mul_same U
  have h2 := (Complex.nonneg_iff.1 (h1.diag_nonneg (i := i))).1
  have h3 := hY.eigenvalues_nonneg i
  have : (((star U * X * U) i i) * ((hH.eigenvalues i : ℝ) : ℂ)).re =
      ((star U * X * U) i i).re * hH.eigenvalues i := by
    simp
  rw [this]
  exact mul_nonneg h2 h3


def Mg (ρ σ : Matrix ι ι ℂ) (γ : ℝ) : Matrix ι ι ℂ := ρ - (γ : ℂ) • σ
noncomputable def Gf (ρ σ : Matrix ι ι ℂ) (γ : ℝ) : ℝ := (σ * posProj (Mg ρ σ γ)).trace.re
noncomputable def Hf (ρ σ : Matrix ι ι ℂ) (γ : ℝ) : ℝ :=
  (cfc (fun x : ℝ => max x 0) (Mg ρ σ γ)).trace.re

lemma herm_Mg {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.IsHermitian) (γ : ℝ) :
    (Mg ρ σ γ).IsHermitian := by
  unfold Mg Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1, h2]
  simp

lemma Mg_add (ρ σ : Matrix ι ι ℂ) (γ ε : ℝ) : Mg ρ σ (γ + ε) = Mg ρ σ γ - (ε : ℂ) • σ := by
  unfold Mg; push_cast; module

lemma tr_P_Mg (ρ σ P : Matrix ι ι ℂ) (γ ε : ℝ) :
    (P * Mg ρ σ (γ + ε)).trace.re = (P * Mg ρ σ γ).trace.re - ε * (σ * P).trace.re := by
  rw [Mg_add, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm P σ]
  simp

lemma S1 {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.IsHermitian) (γ ε : ℝ) :
    Hf ρ σ γ - ε * Gf ρ σ γ ≤ Hf ρ σ (γ + ε) := by
  have hγ := herm_Mg h1 h2 γ
  have := var_le (herm_Mg h1 h2 (γ + ε)) (posProj_eff hγ)
  rw [tr_P_Mg, posProj_tr hγ] at this
  unfold Hf Gf; linarith

lemma S2 {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.IsHermitian) (γ ε : ℝ) :
    Hf ρ σ (γ + ε) + ε * Gf ρ σ (γ + ε) ≤ Hf ρ σ γ := by
  have hγ := herm_Mg h1 h2 (γ + ε)
  have := var_le (herm_Mg h1 h2 γ) (posProj_eff hγ)
  have e := tr_P_Mg ρ σ (posProj (Mg ρ σ (γ + ε))) γ ε
  rw [posProj_tr hγ] at e
  unfold Hf Gf; linarith

lemma Gf_nonneg {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.PosSemidef) (γ : ℝ) :
    0 ≤ Gf ρ σ γ := by
  have hM := herm_Mg h1 h2.isHermitian γ
  exact tr_mul_nonneg h2 ((posProj_eff hM).1)

lemma Gf_le_one {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.PosSemidef)
    (h3 : σ.trace.re = 1) (γ : ℝ) : Gf ρ σ γ ≤ 1 := by
  have hM := herm_Mg h1 h2.isHermitian γ
  have := tr_mul_nonneg h2 ((posProj_eff hM).2)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at this
  unfold Gf; simp at this; linarith

lemma Gf_anti {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.IsHermitian) (γ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : Gf ρ σ (γ + ε) ≤ Gf ρ σ γ := by
  have a := S1 h1 h2 γ ε
  have b := S2 h1 h2 γ ε
  have : ε * Gf ρ σ (γ + ε) ≤ ε * Gf ρ σ γ := by linarith
  exact le_of_mul_le_mul_left this hε

lemma Hf_nonneg {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.IsHermitian) (γ : ℝ) :
    0 ≤ Hf ρ σ γ := by
  have := var_le (herm_Mg h1 h2 γ) (Λ := 0) ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
  simpa [Hf] using this

lemma Hf_anti {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.PosSemidef) (γ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : Hf ρ σ (γ + ε) ≤ Hf ρ σ γ := by
  have b := S2 h1 h2.isHermitian γ ε
  have := Gf_nonneg h1 h2 (γ + ε)
  nlinarith

lemma Gf_tail {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.PosSemidef) {T : ℝ} (hT : 0 < T) :
    T * Gf ρ σ T ≤ Hf ρ σ 0 := by
  have b := S2 h1 h2.isHermitian 0 T
  have := Hf_nonneg h1 h2.isHermitian (0 + T)
  simp only [zero_add] at b this
  linarith


lemma exists_gap {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, 0 < hA.eigenvalues i → m ≤ hA.eigenvalues i := by
  set S : ℝ := ∑ i, (if 0 < hA.eigenvalues i then (hA.eigenvalues i)⁻¹ else 0) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => by
    split_ifs with h
    · exact inv_nonneg.2 h.le
    · exact le_rfl)
  refine ⟨(1 + S)⁻¹, by positivity, fun i hi => ?_⟩
  have h1 : (hA.eigenvalues i)⁻¹ ≤ S := by
    have := Finset.single_le_sum (f := fun j => (if 0 < hA.eigenvalues j then (hA.eigenvalues j)⁻¹ else 0))
      (fun j _ => by
        split_ifs with h
        · exact inv_nonneg.2 h.le
        · exact le_rfl) (Finset.mem_univ i)
    simpa [hi] using this
  rw [inv_le_comm₀ (by positivity) hi]
  linarith

noncomputable def gm (m : ℝ) (y : ℝ) : ℝ := max 0 (min 1 (2 * y / m - 1))

lemma gm_cont (m : ℝ) : Continuous (gm m) := by unfold gm; fun_prop

lemma gm_nonpos {m : ℝ} (hm : 0 < m) {y : ℝ} (hy : y ≤ 0) : gm m y = 0 := by
  unfold gm
  have : 2 * y / m - 1 ≤ 0 := by
    have : 2 * y / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
    linarith
  have : min 1 (2 * y / m - 1) ≤ 0 := le_trans (min_le_right _ _) this
  exact max_eq_left this

lemma gm_big {m : ℝ} (hm : 0 < m) {y : ℝ} (hy : m ≤ y) : gm m y = 1 := by
  unfold gm
  have : 1 ≤ 2 * y / m - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hm]; linarith
  rw [min_eq_left this]; simp

lemma gm_le_one (m y : ℝ) : gm m y ≤ 1 := by
  unfold gm
  exact max_le (by norm_num) (min_le_left _ _)

lemma gm_nonneg (m y : ℝ) : 0 ≤ gm m y := le_max_left _ _

lemma cfc_gm_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {m : ℝ} (hm : 0 < m)
    (hgap : ∀ i, 0 < hA.eigenvalues i → m ≤ hA.eigenvalues i) :
    cfc (gm m) A = posProj A := by
  rw [cfc_spec hA, posProj_eq hA]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h
    simp only [diagonal_apply_eq]
    congr 1
    split_ifs with h0
    · exact gm_big hm (hgap i h0)
    · exact gm_nonpos hm (not_lt.1 h0)
  · simp [h]

lemma cfc_gm_le {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (m : ℝ) (hm : 0 < m) :
    (posProj B - cfc (gm m) B).PosSemidef := by
  rw [cfc_spec hB, posProj_eq hB, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have : (diagonal (fun i => (((if 0 < hB.eigenvalues i then (1 : ℝ) else 0) : ℝ) : ℂ)) -
      diagonal (fun i => ((gm m (hB.eigenvalues i) : ℝ) : ℂ))) =
      diagonal (fun i => (((if 0 < hB.eigenvalues i then (1 : ℝ) else 0) - gm m (hB.eigenvalues i) : ℝ) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal_apply]
  rw [this]
  apply diag_psd
  intro i
  split_ifs with h
  · linarith [gm_le_one m (hB.eigenvalues i)]
  · rw [gm_nonpos hm (not_lt.1 h)]; simp


namespace Cont
open scoped Matrix.Norms.L2Operator
open Filter Topology

lemma cfc_trace_cont (ρ σ : Matrix ι ι ℂ) (h1 : ρ.IsHermitian) (h2 : σ.IsHermitian)
    (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
    Tendsto (fun t : ℝ => (σ * cfc g (Mg ρ σ t)).trace.re) (𝓝 x)
      (𝓝 ((σ * cfc g (Mg ρ σ x)).trace.re)) := by
  set K : ℝ := (‖ρ‖ + (|x| + 1) * ‖σ‖) * ‖(1 : Matrix ι ι ℂ)‖ with hK
  have hmem : ∀ t ∈ Set.Icc (x - 1) (x + 1),
      Mg ρ σ t ∈ {a : Matrix ι ι ℂ | a.IsHermitian ∧ spectrum ℝ a ⊆ Set.Icc (-K) K} := by
    intro t ht
    refine ⟨herm_Mg h1 h2 t, fun y hy => ?_⟩
    have hs := spectrum.subset_closedBall_norm_mul (𝕜 := ℝ) (Mg ρ σ t) hy
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hs
    have hn : ‖Mg ρ σ t‖ ≤ ‖ρ‖ + (|x| + 1) * ‖σ‖ := by
      have ht' : |t| ≤ |x| + 1 := abs_le.2 ⟨by linarith [ht.1, neg_abs_le x], by linarith [ht.2, le_abs_self x]⟩
      have e1 : ‖(t : ℂ) • σ‖ ≤ (|x| + 1) * ‖σ‖ := by
        refine (norm_smul_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
      have e2 : ‖ρ - (t : ℂ) • σ‖ ≤ ‖ρ‖ + ‖(t : ℂ) • σ‖ := norm_sub_le _ _
      unfold Mg
      linarith
    have : |y| ≤ K := by
      refine hs.trans ?_
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    exact abs_le.1 this
  have hc : ContinuousOn (cfc g : Matrix ι ι ℂ → Matrix ι ι ℂ)
      {a | a.IsHermitian ∧ spectrum ℝ a ⊆ Set.Icc (-K) K} :=
    continuousOn_cfc (Matrix ι ι ℂ) isCompact_Icc g hg.continuousOn
  have hM : Continuous (fun t : ℝ => Mg ρ σ t) := by unfold Mg; fun_prop
  have h3 : ContinuousOn (fun t : ℝ => cfc g (Mg ρ σ t)) (Set.Icc (x - 1) (x + 1)) :=
    hc.comp hM.continuousOn hmem
  have h4 : ContinuousOn (fun t : ℝ => (σ * cfc g (Mg ρ σ t)).trace.re) (Set.Icc (x - 1) (x + 1)) := by
    have : Continuous (fun X : Matrix ι ι ℂ => (σ * X).trace.re) := by fun_prop
    exact this.comp_continuousOn h3
  exact (h4.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).tendsto

end Cont
open Cont

lemma Gf_rc {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.PosSemidef) (x : ℝ) :
    Filter.Tendsto (Gf ρ σ) (nhdsWithin x (Set.Ioi x)) (nhds (Gf ρ σ x)) := by
  have hA := herm_Mg h1 h2.isHermitian x
  obtain ⟨m, hm, hgap⟩ := exists_gap hA
  have hcont := cfc_trace_cont ρ σ h1 h2.isHermitian (gm m) (gm_cont m) x
  rw [cfc_gm_eq hA hm hgap] at hcont
  have hcont' := hcont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcont' tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hB := herm_Mg h1 h2.isHermitian t
    have := tr_mul_nonneg h2 (cfc_gm_le hB m hm)
    rw [Matrix.mul_sub, Matrix.trace_sub] at this
    unfold Gf; simp at this ⊢; linarith
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have := Gf_anti h1 h2.isHermitian x (ε := t - x) (by simpa using ht)
    simpa using this


lemma suppProj_eq {σ : Matrix ι ι ℂ} (hH : σ.IsHermitian) :
    suppProj σ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (((if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  unfold suppProj; rw [cfc_spec hH]

lemma uconj_mul {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (D D' : Matrix ι ι ℂ) :
    ((hM.eigenvectorUnitary : Matrix ι ι ℂ) * D * star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) *
      ((hM.eigenvectorUnitary : Matrix ι ι ℂ) * D' * star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) =
    (hM.eigenvectorUnitary : Matrix ι ι ℂ) * (D * D') * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have hU := uu hM
  calc _ = (hM.eigenvectorUnitary : Matrix ι ι ℂ) * D * (star (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ)) * D' * star (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one]

lemma Pi_mul_sigma {σ : Matrix ι ι ℂ} (hH : σ.IsHermitian) : suppProj σ * σ = σ := by
  have e1 := spec_eq hH
  have e2 := suppProj_eq hH
  have : suppProj σ * σ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (diagonal (fun i => (((if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) *
       diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [← uconj_mul hH, ← e2, ← e1]
  rw [this, Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [e1]
  congr 3
  ext i
  by_cases h : hH.eigenvalues i = 0 <;> simp [h]

lemma Pi_idem {σ : Matrix ι ι ℂ} (hH : σ.IsHermitian) : suppProj σ * suppProj σ = suppProj σ := by
  have e2 := suppProj_eq hH
  have : suppProj σ * suppProj σ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (diagonal (fun i => (((if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) *
       diagonal (fun i => (((if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [← uconj_mul hH, ← e2]
  rw [this, Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [e2]
  congr 3
  ext i
  split_ifs with h <;> simp [h]

lemma Pi_eff {σ : Matrix ι ι ℂ} (hH : σ.IsHermitian) : Pair.IsEffect (suppProj σ) := by
  rw [suppProj_eq hH]
  apply eff_of_w hH <;> intro i <;> split_ifs <;> norm_num

lemma Pi_comp_eff {σ : Matrix ι ι ℂ} (hH : σ.IsHermitian) : Pair.IsEffect (1 - suppProj σ) :=
  ⟨(Pi_eff hH).2, by simpa using (Pi_eff hH).1⟩

lemma herm_uconj {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (w : ι → ℝ) :
    ((hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => ((w i : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix ι ι ℂ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have : (diagonal (fun i => ((w i : ℝ) : ℂ)))ᴴ = diagonal (fun i => ((w i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  have hs : (star (hM.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ = (hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  have hs2 : (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = star (hM.eigenvectorUnitary : Matrix ι ι ℂ) :=
    (Matrix.star_eq_conjTranspose _).symm
  rw [this, hs, hs2]
  simp [Matrix.mul_assoc]

lemma sigma_sub_Pi {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    ∃ s : ℝ, 0 < s ∧ (σ - (s : ℂ) • suppProj σ).PosSemidef := by
  have hH := hσ.isHermitian
  obtain ⟨m, hm, hgap⟩ := exists_gap hH
  refine ⟨m, hm, ?_⟩
  have e1 := spec_eq hH
  have e2 := suppProj_eq hH
  have : σ - (m : ℂ) • suppProj σ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hH.eigenvalues i - m * (if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    have h3 : diagonal (fun i => ((hH.eigenvalues i - m * (if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ))
        = diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) -
          (m : ℂ) • diagonal (fun i => (((if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h
        by_cases h0 : hH.eigenvalues i = 0 <;> simp [h0]
      · simp [h]
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← e2, ← e1]
  rw [this]
  apply diag_psd
  intro i
  have := hσ.eigenvalues_nonneg i
  by_cases h : hH.eigenvalues i = 0
  · simp [h]
  · have hp : 0 < hH.eigenvalues i := lt_of_le_of_ne this (Ne.symm h)
    have := hgap i hp
    simp [h]; linarith


lemma rho_le_one {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h3 : ρ.trace.re = 1) :
    (1 - ρ).PosSemidef := by
  have hH := hρ.isHermitian
  have hU' := uu' hH
  have e1 := spec_eq hH
  have : (1 : Matrix ι ι ℂ) - ρ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [← diag_one_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU', ← e1]
  rw [this]
  apply diag_psd
  intro i
  have htr : ρ.trace = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  have hs : ∑ i, hH.eigenvalues i = 1 := by
    have := congrArg Complex.re htr
    rw [h3] at this
    simpa [Complex.re_sum] using this.symm
  have := Finset.single_le_sum (f := fun j => hH.eigenvalues j) (fun j _ => hρ.eigenvalues_nonneg j)
    (Finset.mem_univ i)
  linarith

lemma op_ineq {ρ Pj : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hPj : Pj.IsHermitian) {r : ℝ} (hr : 0 < r) :
    (((1 + r ^ 2 : ℝ) : ℂ) • ((1 - Pj) * ρ * (1 - Pj)) + (((1 + (r⁻¹) ^ 2 : ℝ)) : ℂ) • (Pj * ρ * Pj) - ρ).PosSemidef := by
  set W : Matrix ι ι ℂ := (r : ℂ) • (1 - Pj) - ((r⁻¹ : ℝ) : ℂ) • Pj with hW
  have hWh : Wᴴ = W := by
    have h1 : (1 - Pj)ᴴ = 1 - Pj := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPj]
    rw [hW, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, h1, hPj]
    simp
  have hp := hρ.mul_mul_conjTranspose_same W
  rw [hWh] at hp
  have hrr : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    have : r ≠ 0 := hr.ne'
    push_cast; field_simp
  convert hp using 1
  rw [hW]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_one,
    Matrix.one_mul]
  push_cast
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  match_scalars <;> field_simp <;> ring


lemma tr_lin (Q X Y Z : Matrix ι ι ℂ) (a b : ℝ) :
    (Q * (((a : ℂ) • X + (b : ℂ) • Y) - Z)).trace.re =
      a * (Q * X).trace.re + b * (Q * Y).trace.re - (Q * Z).trace.re := by
  simp [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul]

lemma tr_sub_re (Q X Y : Matrix ι ι ℂ) :
    (Q * (X - Y)).trace.re = (Q * X).trace.re - (Q * Y).trace.re := by
  simp [Matrix.mul_sub]

noncomputable def cc (ρ σ : Matrix ι ι ℂ) : ℝ := (ρ * (1 - suppProj σ)).trace.re

lemma cc_le_Hf {ρ σ : Matrix ι ι ℂ} (h1 : ρ.IsHermitian) (h2 : σ.PosSemidef) (T : ℝ) :
    cc ρ σ ≤ Hf ρ σ T := by
  have hH := h2.isHermitian
  have := var_le (herm_Mg h1 hH T) (Pi_comp_eff hH)
  have e : (1 - suppProj σ) * σ = 0 := by
    rw [Matrix.sub_mul, Pi_mul_sigma hH]; simp
  unfold Mg at this
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, e] at this
  unfold cc Hf Mg
  rw [Matrix.trace_mul_comm ρ]
  simpa using this

lemma Hf_le_aux {ρ σ Q : Matrix ι ι ℂ} (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : ρ.trace.re = 1)
    {s : ℝ} (hs : 0 < s) (hsσ : (σ - (s : ℂ) • suppProj σ).PosSemidef) {r : ℝ} (hr : 0 < r) {T : ℝ}
    (hT : (1 + (r⁻¹) ^ 2) ≤ T * s) (hQe : Pair.IsEffect Q) {H : ℝ}
    (e0 : H = (Q * ρ).trace.re - T * (Q * σ).trace.re) : H ≤ (1 + r ^ 2) * cc ρ σ := by
  have hH := h2.isHermitian
  have hPh : (suppProj σ).IsHermitian := by
    rw [suppProj_eq hH]; exact herm_uconj hH _
  have hP2 := Pi_idem hH
  have i1 := tr_mul_nonneg hQe.1 (op_ineq h1 hPh hr)
  rw [tr_lin] at i1
  have hh : (1 - suppProj σ)ᴴ = 1 - suppProj σ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hX : ((1 - suppProj σ) * ρ * (1 - suppProj σ)).PosSemidef := by
    have := h1.mul_mul_conjTranspose_same (1 - suppProj σ)
    rwa [hh] at this
  have ii := tr_mul_nonneg hQe.2 hX
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul] at ii
  have hXtr : (((1 - suppProj σ) * ρ * (1 - suppProj σ))).trace.re = cc ρ σ := by
    have hq : (1 - suppProj σ) * (1 - suppProj σ) = 1 - suppProj σ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hP2]; simp
    unfold cc
    rw [Matrix.trace_mul_cycle, hq, Matrix.trace_mul_comm]
  have iii := tr_mul_nonneg hQe.1 (((rho_le_one h1 h3).mul_mul_conjTranspose_same (suppProj σ)))
  have e3 : suppProj σ * (1 - ρ) * (suppProj σ)ᴴ = suppProj σ - suppProj σ * ρ * suppProj σ := by
    rw [hPh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc _ ρ, hP2]
  rw [e3, tr_sub_re] at iii
  have iv := tr_mul_nonneg hQe.1 hsσ
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul] at iv
  simp only [Complex.sub_re, Complex.re_ofReal_mul, smul_eq_mul] at iv
  have v := tr_mul_nonneg hQe.1 (Pi_eff hH).1
  simp only [Complex.sub_re] at ii
  rw [hXtr] at ii
  have hr2 : 0 ≤ 1 + r ^ 2 := by positivity
  have hr3 : 0 ≤ 1 + (r⁻¹) ^ 2 := by positivity
  have hTpos : 0 < T := by
    by_contra hneg
    have : T * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hs.le
    have : 0 < 1 + (r⁻¹) ^ 2 := by positivity
    linarith
  have k1 := mul_nonneg (sub_nonneg.2 hT) v
  have k2 := mul_nonneg hr2 ii
  have k3 := mul_nonneg hr3 iii
  have k4 := mul_nonneg hTpos.le iv
  nlinarith [k1, k2, k3, k4]

lemma Hf_le {ρ σ : Matrix ι ι ℂ} (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : ρ.trace.re = 1)
    {s : ℝ} (hs : 0 < s) (hsσ : (σ - (s : ℂ) • suppProj σ).PosSemidef) {r : ℝ} (hr : 0 < r) {T : ℝ}
    (hT : (1 + (r⁻¹) ^ 2) ≤ T * s) : Hf ρ σ T ≤ (1 + r ^ 2) * cc ρ σ := by
  have hM := herm_Mg h1.isHermitian h2.isHermitian T
  refine Hf_le_aux h1 h2 h3 hs hsσ hr hT (posProj_eff hM) ?_
  have := posProj_tr hM
  unfold Hf; rw [← this]; unfold Mg
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul]; simp


lemma cc_nonneg {ρ σ : Matrix ι ι ℂ} (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) : 0 ≤ cc ρ σ := by
  unfold cc
  rw [Matrix.trace_mul_comm]
  exact tr_mul_nonneg (Pi_comp_eff h2.isHermitian).1 h1

lemma Hf_tendsto {ρ σ : Matrix ι ι ℂ} (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : ρ.trace.re = 1) :
    Filter.Tendsto (Hf ρ σ) Filter.atTop (nhds (cc ρ σ)) := by
  obtain ⟨s, hs, hsσ⟩ := sigma_sub_Pi h2
  have hc := cc_nonneg h1 h2
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact Filter.Eventually.of_forall (fun T => lt_of_lt_of_le ha (cc_le_Hf h1.isHermitian h2 T))
  · set ε := b - cc ρ σ with hε
    have hε0 : 0 < ε := by linarith
    set r : ℝ := Real.sqrt (ε / (2 * (cc ρ σ + 1))) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r ^ 2 = ε / (2 * (cc ρ σ + 1)) := Real.sq_sqrt (by positivity)
    filter_upwards [Filter.eventually_ge_atTop ((1 + (r⁻¹) ^ 2) / s)] with T hT
    have hT' : 1 + (r⁻¹) ^ 2 ≤ T * s := by rwa [div_le_iff₀ hs] at hT
    have := Hf_le h1 h2 h3 hs hsσ hr0 hT'
    have h5 : r ^ 2 * cc ρ σ ≤ ε / 2 := by
      rw [hr2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith


namespace Ana
open Filter Topology Set

variable {ρ σ : Matrix ι ι ℂ}

lemma G_anti (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) : Antitone (Gf ρ σ) := by
  intro x y hxy
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  · have := Gf_anti h1.isHermitian h2.isHermitian x (ε := y - x) (by linarith)
    simpa using this

lemma H_lip (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : σ.trace.re = 1) {x y : ℝ} (hxy : x < y) :
    0 ≤ Hf ρ σ x - Hf ρ σ y ∧ Hf ρ σ x - Hf ρ σ y ≤ y - x := by
  have a := S1 h1.isHermitian h2.isHermitian x (y - x)
  have b := S2 h1.isHermitian h2.isHermitian x (y - x)
  simp only [add_sub_cancel] at a b
  have g0 := Gf_nonneg h1.isHermitian h2 x
  have g1 := Gf_le_one h1.isHermitian h2 h3 x
  have g2 := Gf_nonneg h1.isHermitian h2 y
  have hp : 0 < y - x := by linarith
  constructor <;> nlinarith

lemma H_cont (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : σ.trace.re = 1) :
    Continuous (Hf ρ σ) := by
  have : LipschitzWith 1 (Hf ρ σ) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases lt_trichotomy x y with h | h | h
    · have := H_lip h1 h2 h3 h
      rw [abs_of_neg (sub_neg.2 h)]
      exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
    · simp [h]
    · have := H_lip h1 h2 h3 h
      rw [abs_of_pos (sub_pos.2 h)]
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  exact this.continuous

lemma H_deriv (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (x : ℝ) :
    HasDerivWithinAt (Hf ρ σ) (-Gf ρ σ x) (Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hG := Gf_rc h1.isHermitian h2 x
  have hs : ∀ t ∈ Ioi x, -Gf ρ σ x ≤ slope (Hf ρ σ) x t ∧ slope (Hf ρ σ) x t ≤ -Gf ρ σ t := by
    intro t ht
    have ht' : x < t := ht
    have a := S1 h1.isHermitian h2.isHermitian x (t - x)
    have b := S2 h1.isHermitian h2.isHermitian x (t - x)
    simp only [add_sub_cancel] at a b
    have hp : 0 < t - x := by linarith
    rw [slope_def_field]
    constructor
    · rw [le_div_iff₀ hp]; nlinarith
    · rw [div_le_iff₀ hp]; nlinarith
  have hup : Tendsto (fun t => -Gf ρ σ t) (𝓝[Ioi x] x) (𝓝 (-Gf ρ σ x)) := hG.neg
  have : Tendsto (slope (Hf ρ σ) x) (𝓝[Ioi x] x) (𝓝 (-Gf ρ σ x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hs t ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hs t ht).2
  rwa [diff_singleton_eq_self (by simp)]


lemma G_integral (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : σ.trace.re = 1) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, Gf ρ σ y = Hf ρ σ a - Hf ρ σ b := by
  have hint : IntervalIntegrable (fun x => -Gf ρ σ x) MeasureTheory.volume a b :=
    ((G_anti h1 h2).intervalIntegrable).neg
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (H_cont h1 h2 h3).continuousOn
    (fun x _ => H_deriv h1 h2 x) hint
  rw [intervalIntegral.integral_neg] at this
  linarith

lemma G_tendsto_zero (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) :
    Tendsto (Gf ρ σ) atTop (𝓝 0) := by
  have hb : Tendsto (fun T : ℝ => Hf ρ σ 0 / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall (fun T => Gf_nonneg h1.isHermitian h2 T)) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [le_div_iff₀ hT]
  have := Gf_tail h1.isHermitian h2 hT
  linarith

noncomputable def Fst (ρ σ : Matrix ι ι ℂ) (r : ℝ) : ℝ := if r < 0 then 0 else 1 - Gf ρ σ r

lemma exists_layer (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : σ.trace.re = 1) :
    ∃ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧
      ∀ r : ℝ, 0 < r → μ (Ioi r) = ENNReal.ofReal (Gf ρ σ r) := by
  have hG := G_anti h1 h2
  have g0 := fun r => Gf_nonneg h1.isHermitian h2 r
  have g1 := fun r => Gf_le_one h1.isHermitian h2 h3 r
  have hmono : Monotone (Fst ρ σ) := by
    intro x y hxy
    unfold Fst
    by_cases hx : x < 0
    · by_cases hy : y < 0
      · simp [hx, hy]
      · simp only [hx, hy, if_true, if_false]; linarith [g1 y]
    · have hy : ¬ y < 0 := by intro h; exact hx (lt_of_le_of_lt hxy h)
      simp only [hx, hy, if_false]; linarith [hG hxy]
  have hrc : ∀ x, ContinuousWithinAt (Fst ρ σ) (Ici x) x := by
    intro x
    by_cases hx : x < 0
    · have : (Fst ρ σ) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [Fst, show y < 0 from hy]
      exact (continuousAt_const.congr this.symm).continuousWithinAt
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      have hG' := Gf_rc h1.isHermitian h2 x
      have : Tendsto (fun y => 1 - Gf ρ σ y) (𝓝[>] x) (𝓝 (1 - Gf ρ σ x)) := tendsto_const_nhds.sub hG'
      have e : (Fst ρ σ) =ᶠ[𝓝[>] x] fun y => 1 - Gf ρ σ y := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have : ¬ y < 0 := by
          intro h; have : x < y := hy; exact hx (by linarith)
        simp [Fst, this]
      have hv : Fst ρ σ x = 1 - Gf ρ σ x := by simp [Fst, hx]
      unfold ContinuousWithinAt
      rw [hv]
      exact this.congr' e.symm
  let F : StieltjesFunction ℝ := ⟨Fst ρ σ, hmono, hrc⟩
  have hbot : Tendsto F atBot (𝓝 0) := by
    have : (F : ℝ → ℝ) =ᶠ[atBot] fun _ => 0 := by
      filter_upwards [eventually_lt_atBot 0] with y hy
      simp [F, Fst, hy]
    exact tendsto_const_nhds.congr' this.symm
  have htop : Tendsto F atTop (𝓝 1) := by
    have : (F : ℝ → ℝ) =ᶠ[atTop] fun y => 1 - Gf ρ σ y := by
      filter_upwards [eventually_ge_atTop 0] with y hy
      simp [F, Fst, not_lt.2 hy]
    have h4 : Tendsto (fun y => 1 - Gf ρ σ y) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (G_tendsto_zero h1 h2)
    simp only [sub_zero] at h4
    exact h4.congr' this.symm
  refine ⟨F.measure, ⟨by simp [F.measure_univ hbot htop]⟩, ?_, ?_⟩
  · have hsub : Iio (0:ℝ) ⊆ ⋃ n : ℕ, Iic (-(1 / ((n : ℝ) + 1))) := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (show y < 0 from hy))
      simp only [mem_iUnion, mem_Iic]
      exact ⟨n, by linarith⟩
    refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null (fun n => ?_))
    rw [F.measure_Iic hbot]
    have : F (-(1 / ((n : ℝ) + 1))) = 0 := by
      have : -(1 / ((n : ℝ) + 1)) < 0 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      show Fst ρ σ _ = 0
      unfold Fst; rw [if_pos this]
    rw [this]; simp
  · intro r hr
    rw [F.measure_Ioi htop]
    have : F r = 1 - Gf ρ σ r := by simp [F, Fst, not_lt.2 hr.le]
    rw [this]; congr 1; ring


lemma layer_int (h1 : ρ.PosSemidef) (h2 : σ.PosSemidef) (h3 : ρ.trace.re = 1) (h3' : σ.trace.re = 1)
    (μ : MeasureTheory.Measure ℝ)
    (htail : ∀ r : ℝ, 0 < r → μ (Ioi r) = ENNReal.ofReal (Gf ρ σ r)) {γ : ℝ} (hγ : 0 ≤ γ) :
    MeasureTheory.Integrable (fun r : ℝ => max (r - γ) 0) μ ∧
      ∫ r, max (r - γ) 0 ∂μ = Hf ρ σ γ - cc ρ σ := by
  have hG := G_anti h1 h2
  have g0 := fun r => Gf_nonneg h1.isHermitian h2 r
  set g : ℝ → ℝ := fun t => Gf ρ σ (t + γ) with hgdef
  have hga : Antitone g := fun a b hab => hG (by linarith)
  have hint : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b => hga.intervalIntegrable
  have hI0 : ∀ n : ℝ, 0 ≤ n → ∫ x in (0:ℝ)..n, g x = Hf ρ σ γ - Hf ρ σ (γ + n) := by
    intro n hn
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := n) (Gf ρ σ) γ
    simp only [zero_add] at this
    rw [hgdef]
    simp only
    rw [this, G_integral h1 h2 h3' (by linarith)]
    ring_nf
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Hf ρ σ γ) 0 (l := atTop)
      (b := fun n : ℕ => (n : ℝ)) (fun i => ?_) tendsto_natCast_atTop_atTop ?_
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg i)).1 (hint _ _)
    · filter_upwards with n
      have : ∀ x, ‖g x‖ = g x := fun x => Real.norm_of_nonneg (g0 _)
      simp only [this]
      rw [hI0 n (Nat.cast_nonneg n)]
      have := Hf_nonneg h1.isHermitian h2.isHermitian (γ + n)
      linarith
  have hlim : Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..n, g x) atTop (𝓝 (Hf ρ σ γ - cc ρ σ)) := by
    have ht := (Hf_tendsto h1 h2 h3).comp (tendsto_atTop_add_const_left atTop γ tendsto_natCast_atTop_atTop)
    have := (tendsto_const_nhds (x := Hf ρ σ γ)).sub ht
    refine this.congr (fun n => ?_)
    simp only [Function.comp]
    rw [hI0 n (Nat.cast_nonneg n)]
  have hI : ∫ x in Ioi (0:ℝ), g x = Hf ρ σ γ - cc ρ σ :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_natCast_atTop_atTop) hlim
  set f : ℝ → ℝ := fun r => max (r - γ) 0 with hfdef
  have hf0 : ∀ r, 0 ≤ f r := fun r => le_max_right _ _
  have hfm : Measurable f := by simp only [hfdef]; fun_prop
  have hL := MeasureTheory.lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hf0) hfm.aemeasurable
  have hL2 : ∫⁻ t in Ioi (0:ℝ), μ {a | t < f a} = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (g t) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht' : (0:ℝ) < t := ht
    have : {a | t < f a} = Ioi (t + γ) := by
      ext a
      simp only [hfdef, mem_setOf_eq, mem_Ioi, lt_max_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h; left; linarith
    rw [this, htail _ (by linarith)]
  have hL3 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (g t) = ENNReal.ofReal (Hf ρ σ γ - cc ρ σ) := by
    rw [← hI]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall (fun t => g0 _))).symm
  have hfin : ∫⁻ r, ENNReal.ofReal (f r) ∂μ = ENNReal.ofReal (Hf ρ σ γ - cc ρ σ) := by
    rw [hL, hL2, hL3]
  have hfi : MeasureTheory.Integrable f μ := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0), hfin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfi, ?_⟩
  have h5 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0)
  rw [hfin] at h5
  have hnn : 0 ≤ Hf ρ σ γ - cc ρ σ := by
    linarith [cc_le_Hf h1.isHermitian h2 γ]
  exact (ENNReal.ofReal_eq_ofReal_iff (MeasureTheory.integral_nonneg hf0) hnn).1 h5

end Ana
open Ana

lemma cc_zero {ρ σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (hs : SuppLE ρ σ) : cc ρ σ = 0 := by
  have hH := hσ.isHermitian
  have e : suppProj σ * ρ = ρ := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro u
    have hu : ρ.mulVecLin u ∈ LinearMap.range σ.mulVecLin := hs ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := hu
    simp only [Matrix.toLin'_apply, Matrix.mulVecLin_apply] at hw ⊢
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, Pi_mul_sigma hH]
  unfold cc
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_mul_comm ρ (suppProj σ), e]
  simp

end L22
end CatalyticLorenzRE

theorem CatalyticLorenzRE.L22.main (A : CatalyticLorenzRE.Pair) (hA : A.IsState) :
    (∃ μ : MeasureTheory.Measure ℝ, CatalyticLorenzRE.IsLayerCake A μ) ∧
    ∀ μ : MeasureTheory.Measure ℝ, CatalyticLorenzRE.IsLayerCake A μ → ∀ γ : ℝ, 0 ≤ γ →
      MeasureTheory.Integrable (fun r => max (r - γ) 0) μ ∧
      (CatalyticLorenzRE.SuppLE A.ρ A.σ → A.hockey γ = ∫ r, max (r - γ) 0 ∂μ) ∧
      A.hockey γ = (A.ρ * (1 - CatalyticLorenzRE.suppProj A.σ)).trace.re + ∫ r, max (r - γ) 0 ∂μ := by
  obtain ⟨⟨hρ, hρt⟩, ⟨hσ, hσt⟩⟩ := hA
  have h3 : A.ρ.trace.re = 1 := by rw [hρt]; simp
  have h3' : A.σ.trace.re = 1 := by rw [hσt]; simp
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, hp, hneg, htail⟩ := CatalyticLorenzRE.L22.Ana.exists_layer hρ hσ h3'
    exact ⟨μ, hp, hneg, fun r hr => htail r hr⟩
  · intro μ hμ γ hγ
    obtain ⟨hint, hval⟩ := CatalyticLorenzRE.L22.Ana.layer_int hρ hσ h3 h3' μ (fun r hr => hμ.2.2 r hr) hγ
    have hh : A.hockey γ = CatalyticLorenzRE.L22.Hf A.ρ A.σ γ := rfl
    refine ⟨hint, fun hs => ?_, ?_⟩
    · rw [hh, hval, CatalyticLorenzRE.L22.cc_zero hσ hs]; ring
    · rw [hh, hval]; unfold CatalyticLorenzRE.L22.cc; ring

namespace CatalyticLorenzRE
namespace E67

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma conj_trace (U : Matrix ι ι ℂ) (hU : star U * U = 1) (X : Matrix ι ι ℂ) :
    (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma diag_trace (d : ι → ℂ) (Y : Matrix ι ι ℂ) :
    (Y * diagonal d).trace = ∑ i, Y i i * d i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]

lemma core {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {Λ : Matrix ι ι ℂ} (hΛ : Pair.IsEffect Λ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (Λ * M).trace.re = ∑ i, w i * hM.eigenvalues i := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) * star U := by
    have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Function.comp_def] using this
  set Λ' := star U * Λ * U with hΛ'
  have h1 : Λ'.PosSemidef := hΛ.1.conjTranspose_mul_mul_same U
  have h2 : (1 - Λ').PosSemidef := by
    have := hΛ.2.conjTranspose_mul_mul_same U
    have e : Uᴴ * (1 - Λ) * U = 1 - Λ' := by
      rw [hΛ', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      have : Uᴴ * U = 1 := hU
      rw [this]; rfl
    rwa [e] at this
  refine ⟨fun i => (Λ' i i).re, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := h1.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.1 this).1
  · have := h2.diag_nonneg (i := i)
    have := (Complex.nonneg_iff.1 this).1
    simp at this
    linarith
  · have : (Λ * M).trace = (Λ' * diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))).trace := by
      set D := diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))
      conv_lhs => rw [hspec]
      have e : Λ * (U * D * star U) = (Λ * U * D) * star U := by
        simp only [Matrix.mul_assoc]
      rw [e, Matrix.trace_mul_comm, hΛ']
      simp only [Matrix.mul_assoc]
    rw [this, diag_trace]
    simp [Complex.re_sum]

lemma hockey_eq {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (cfc (fun x : ℝ => max x 0) M).trace.re = ∑ i, max (hM.eigenvalues i) 0 := by
  rw [hM.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  rw [conj_trace _ (Unitary.coe_star_mul_self hM.eigenvectorUnitary)]
  simp [Matrix.trace, Complex.re_sum, Function.comp_def]

lemma attain {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∃ Λ : Matrix ι ι ℂ, Pair.IsEffect Λ ∧ (Λ * M).trace.re = ∑ i, max (hM.eigenvalues i) 0 := by
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) * star U := by
    have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Function.comp_def] using this
  set w : ι → ℝ := fun i => if 0 < hM.eigenvalues i then 1 else 0 with hw
  refine ⟨U * diagonal (fun i => (w i : ℂ)) * star U, ⟨?_, ?_⟩, ?_⟩
  · have : (diagonal (fun i => (w i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simp only [hw]; split_ifs <;> simp
    exact this.mul_mul_conjTranspose_same U
  · have e : 1 - U * diagonal (fun i => (w i : ℂ)) * star U
        = U * diagonal (fun i => ((1 - w i : ℝ) : ℂ)) * star U := by
      have : diagonal (fun i => ((1 - w i : ℝ) : ℂ)) = 1 - diagonal (fun i => (w i : ℂ)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU']
    rw [e]
    have : (diagonal (fun i => ((1 - w i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simp only [hw]; split_ifs <;> simp
    exact this.mul_mul_conjTranspose_same U
  · set D := diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ))
    set W := diagonal (fun i => (w i : ℂ))
    have e : U * W * star U * M = U * (W * D) * star U := by
      conv_lhs => rw [hspec]
      calc U * W * star U * (U * D * star U) = U * W * (star U * U) * D * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    rw [e, conj_trace _ hU]
    simp [W, D, Matrix.trace, Complex.re_sum, Matrix.diagonal_mul_diagonal, hw]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · simp [max_eq_left h.le]
    · simp [max_eq_right (not_lt.1 h)]

lemma herm_M (A : Pair) (hA : A.IsState) (γ : ℝ) :
    (A.ρ - (γ : ℂ) • A.σ).IsHermitian := by
  have h1 := hA.1.1.isHermitian
  have h2 := hA.2.1.isHermitian
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1, h2]
  simp

lemma wle (w d : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : w * d ≤ max d 0 := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd]; nlinarith
  · rw [max_eq_right hd]; nlinarith

lemma val_eq (A : Pair) (hA : A.IsState) (t : ℝ) (ht : 0 < t) (Λ : Matrix A.ι A.ι ℂ) :
    t * (Λ * A.ρ).trace.re + (1 - t) * ((1 - Λ) * A.σ).trace.re =
      (1 - t) + t * (Λ * (A.ρ - (((1 - t) / t : ℝ) : ℂ) • A.σ)).trace.re := by
  have hσ : A.σ.trace.re = 1 := by rw [hA.2.2]; simp
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.trace_smul]
  simp only [Complex.sub_re, hσ, Complex.re_ofReal_mul, smul_eq_mul]
  field_simp
  ring

lemma pguess_pos (A : Pair) (hA : A.IsState) (t : ℝ) (ht : 0 < t) :
    A.pguess t = (1 - t) + t * A.hockey ((1 - t) / t) := by
  have hM := herm_M A hA ((1 - t) / t)
  unfold Pair.hockey Pair.pguess
  rw [hockey_eq hM]
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨Λ, hΛ, hv⟩ := attain hM
    exact ⟨Λ, hΛ, by rw [val_eq A hA t ht, hv]⟩
  · rintro v ⟨Λ, hΛ, rfl⟩
    rw [val_eq A hA t ht]
    obtain ⟨w, hw, hv⟩ := core hM hΛ
    rw [hv]
    have : ∑ i, w i * hM.eigenvalues i ≤ ∑ i, max (hM.eigenvalues i) 0 :=
      Finset.sum_le_sum (fun i _ => wle _ _ (hw i).1 (hw i).2)
    nlinarith

lemma pguess_zero (A : Pair) (hA : A.IsState) : A.pguess 0 = 1 := by
  unfold Pair.pguess
  have hσ : A.σ.trace.re = 1 := by rw [hA.2.2]; simp
  have hv : ∀ Λ : Matrix A.ι A.ι ℂ, 0 * (Λ * A.ρ).trace.re + (1 - 0) * ((1 - Λ) * A.σ).trace.re
      = 1 - (Λ * A.σ).trace.re := by
    intro Λ
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
    simp [hσ]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨0, ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩, ?_⟩
    rw [hv]; simp
  · rintro v ⟨Λ, hΛ, rfl⟩
    rw [hv]
    obtain ⟨w, hw, hs⟩ := core hA.2.1.isHermitian hΛ
    have : 0 ≤ ∑ i, w i * hA.2.1.isHermitian.eigenvalues i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).1 (hA.2.1.eigenvalues_nonneg i))
    linarith

end E67
end CatalyticLorenzRE

theorem CatalyticLorenzRE.E67.main :
    (∀ A : CatalyticLorenzRE.Pair, A.IsState → ∀ t : ℝ, 0 < t → t < 1 →
      A.pguess t = 1 - t + t * A.hockey ((1 - t) / t)) ∧
    (∀ A B : CatalyticLorenzRE.Pair, A.IsState → B.IsState →
      (CatalyticLorenzRE.LorenzGE A B ↔ ∀ γ : ℝ, 0 ≤ γ → B.hockey γ ≤ A.hockey γ)) := by
  refine ⟨fun A hA t ht _ => CatalyticLorenzRE.E67.pguess_pos A hA t ht, fun A B hA hB => ⟨fun h γ hγ => ?_, fun h t ht => ?_⟩⟩
  · have hp : 0 < 1 + γ := by linarith
    set t : ℝ := 1 / (1 + γ) with htd
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by rw [htd, div_le_one hp]; linarith
    have hg : (1 - t) / t = γ := by rw [htd]; field_simp; ring
    have := h t ⟨ht0.le, ht1⟩
    rw [CatalyticLorenzRE.E67.pguess_pos A hA t ht0, CatalyticLorenzRE.E67.pguess_pos B hB t ht0, hg] at this
    nlinarith
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, CatalyticLorenzRE.E67.pguess_zero A hA, CatalyticLorenzRE.E67.pguess_zero B hB]
    · rw [CatalyticLorenzRE.E67.pguess_pos A hA t h0, CatalyticLorenzRE.E67.pguess_pos B hB t h0]
      have := h ((1 - t) / t) (div_nonneg (by linarith [ht.2]) h0.le)
      nlinarith

open Filter Topology
namespace CatalyticLorenzRE
namespace C23

/-- node, slope, interpolant -/
noncomputable def sl (φ : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ := (φ ((k + 1 : ℕ) * h) - φ (k * h)) / h

noncomputable def JJ (φ : ℝ → ℝ) (h : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  φ 0 + sl φ h 0 * r + ∑ k ∈ Finset.range (N - 1),
    (sl φ h (k + 1) - sl φ h k) * max (r - ((k + 1 : ℕ) : ℝ) * h) 0

lemma sl_mono {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    sl φ h k ≤ sl φ h (k + 1) := by
  unfold sl
  have hk : (0:ℝ) ≤ (k:ℝ) * h := by positivity
  have h1 : (0:ℝ) ≤ ((k+2 : ℕ):ℝ) * h := by positivity
  have := hφ.2 (show (k:ℝ) * h ∈ Set.Ici (0:ℝ) from hk) (show ((k+2 : ℕ):ℝ) * h ∈ Set.Ici (0:ℝ) from h1)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have e : (1/2 : ℝ) • ((k:ℝ) * h) + (1/2 : ℝ) • (((k+2 : ℕ):ℝ) * h) = ((k + 1 : ℕ) : ℝ) * h := by
    simp only [smul_eq_mul]; push_cast; ring
  rw [e] at this
  simp only [smul_eq_mul] at this
  have e2 : ((k + 1 + 1 : ℕ) : ℝ) = ((k+2 : ℕ):ℝ) := by push_cast; ring
  rw [e2, div_le_div_iff_of_pos_right hh]
  linarith

lemma JJ_chord {φ : ℝ → ℝ} {h : ℝ} (N j : ℕ) (hj : j < N) (r : ℝ)
    (hr1 : (j:ℝ) * h ≤ r) (hr2 : r ≤ ((j + 1 : ℕ) : ℝ) * h) (hh : 0 < h) :
    JJ φ h N r = φ (j * h) + sl φ h j * (r - j * h) := by
  have step : ∀ m : ℕ, ∀ r : ℝ, φ 0 + sl φ h 0 * r + ∑ k ∈ Finset.range m,
      (sl φ h (k + 1) - sl φ h k) * (r - ((k + 1 : ℕ) : ℝ) * h) =
      φ (m * h) + sl φ h m * (r - m * h) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have : φ (((m + 1 : ℕ) : ℝ) * h) = φ (m * h) + sl φ h m * h := by
        unfold sl; field_simp; ring_nf
      rw [this]; push_cast; ring
  unfold JJ
  have hsub : Finset.range j ⊆ Finset.range (N - 1) := Finset.range_subset_range.2 (by omega)
  have hsum : ∑ k ∈ Finset.range (N - 1), (sl φ h (k + 1) - sl φ h k) * max (r - ((k + 1 : ℕ) : ℝ) * h) 0
      = ∑ k ∈ Finset.range j, (sl φ h (k + 1) - sl φ h k) * (r - ((k + 1 : ℕ) : ℝ) * h) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k + 1 ≤ j := Finset.mem_range.1 hk
      have : ((k + 1 : ℕ) : ℝ) * h ≤ j * h := by
        have : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hk'
        nlinarith
      rw [max_eq_left (by linarith)]
    · intro k _ hk
      have hk' : j ≤ k := by simpa using hk
      have : ((j + 1 : ℕ) : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
        have : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk'
        nlinarith
      rw [max_eq_right (by linarith), mul_zero]
  rw [hsum, step]


lemma exists_idx {R : ℝ} (hR : 0 < R) (N : ℕ) (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    ∃ j : ℕ, j < N ∧ (j:ℝ) * (R / N) ≤ r ∧ r ≤ ((j + 1 : ℕ) : ℝ) * (R / N) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hh : 0 < R / N := div_pos hR hNpos
  set q := r / (R / N) with hq
  have hq0 : 0 ≤ q := div_nonneg hr0 hh.le
  have hqN : q ≤ N := by
    rw [hq, div_le_iff₀ hh]
    have : (N:ℝ) * (R / N) = R := by field_simp
    linarith
  have hrq : r = q * (R / N) := by rw [hq]; field_simp
  by_cases hlt : q < N
  · refine ⟨⌊q⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt hq0).2 hlt
    · rw [hrq]; exact mul_le_mul_of_nonneg_right (Nat.floor_le hq0) hh.le
    · rw [hrq]; push_cast
      exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one q).le hh.le
  · have hqe : q = N := le_antisymm hqN (not_lt.1 hlt)
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · rw [hrq, hqe]
      refine mul_le_mul_of_nonneg_right ?_ hh.le
      have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
      rw [this]; linarith
    · rw [hrq, hqe]
      refine mul_le_mul_of_nonneg_right ?_ hh.le
      have : N - 1 + 1 = N := by omega
      rw [this]

lemma chord_bounds {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) {h : ℝ} (hh : 0 < h) (j : ℕ) {r : ℝ}
    (hr1 : (j:ℝ) * h ≤ r) (hr2 : r ≤ ((j + 1 : ℕ) : ℝ) * h) :
    φ r ≤ φ (j * h) + sl φ h j * (r - j * h) ∧
    φ (j * h) + sl φ h j * (r - j * h) ≤ max (φ (j * h)) (φ (((j + 1 : ℕ) : ℝ) * h)) := by
  set t := (r - j * h) / h with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hh.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hh]; push_cast at hr2; linarith
  have hx0 : (0:ℝ) ≤ j * h := by positivity
  have hx1 : (0:ℝ) ≤ ((j + 1 : ℕ) : ℝ) * h := by positivity
  have hrr : (1 - t) • ((j:ℝ) * h) + t • (((j + 1 : ℕ) : ℝ) * h) = r := by
    simp only [smul_eq_mul]; rw [ht]; push_cast; field_simp; ring
  have hc := hφ.2 (show (j:ℝ) * h ∈ Set.Ici (0:ℝ) from hx0) (show ((j + 1 : ℕ) : ℝ) * h ∈ Set.Ici (0:ℝ) from hx1)
    (show (0:ℝ) ≤ 1 - t by linarith) ht0 (by ring)
  rw [hrr] at hc
  simp only [smul_eq_mul] at hc
  have e : φ (j * h) + sl φ h j * (r - j * h) = (1 - t) * φ (j * h) + t * φ (((j + 1 : ℕ) : ℝ) * h) := by
    unfold sl; rw [ht]; field_simp; ring
  rw [e]
  refine ⟨hc, ?_⟩
  rcases le_total (φ (j * h)) (φ (((j + 1 : ℕ) : ℝ) * h)) with hle | hle
  · rw [max_eq_right hle]; nlinarith
  · rw [max_eq_left hle]; nlinarith

lemma JJ_ge {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) {R : ℝ} (hR : 0 < R) (n : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    φ r ≤ JJ φ (R / ((n + 1 : ℕ) : ℝ)) (n + 1) r ∧
    JJ φ (R / ((n + 1 : ℕ) : ℝ)) (n + 1) r ≤ max (φ 0) (φ R) := by
  have hNpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hh : 0 < R / ((n + 1 : ℕ) : ℝ) := div_pos hR hNpos
  obtain ⟨j, hj, h1, h2⟩ := exists_idx hR (n + 1) (by omega) hr0 hrR
  rw [JJ_chord (n + 1) j hj r h1 h2 hh]
  obtain ⟨a, b⟩ := chord_bounds hφ hh j h1 h2
  refine ⟨a, b.trans ?_⟩
  have hjN : ((j + 1 : ℕ) : ℝ) * (R / ((n + 1 : ℕ) : ℝ)) ≤ R := by
    have : ((j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj
    calc ((j + 1 : ℕ) : ℝ) * (R / ((n + 1 : ℕ) : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) * (R / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right this hh.le
      _ = R := by field_simp
  have hx0 : (0:ℝ) ≤ j * (R / ((n + 1 : ℕ) : ℝ)) := by positivity
  have hx1 : (0:ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (R / ((n + 1 : ℕ) : ℝ)) := by positivity
  have hxx : j * (R / ((n + 1 : ℕ) : ℝ)) ≤ R := by
    have : (j:ℝ) * (R / ((n + 1 : ℕ) : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) * (R / ((n + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hh.le
    linarith
  have m1 := hφ.le_max_of_mem_Icc (Set.mem_Ici.2 le_rfl) (show R ∈ Set.Ici (0:ℝ) from hR.le)
    (show j * (R / ((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0:ℝ) R from ⟨hx0, hxx⟩)
  have m2 := hφ.le_max_of_mem_Icc (Set.mem_Ici.2 le_rfl) (show R ∈ Set.Ici (0:ℝ) from hR.le)
    (show ((j + 1 : ℕ) : ℝ) * (R / ((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0:ℝ) R from ⟨hx1, hjN⟩)
  exact max_le m1 m2

lemma JJ_tendsto {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ici 0) φ) {R : ℝ} (hR : 0 < R) {a : ℝ}
    (ha0 : 0 ≤ a) (haR : a ≤ R) :
    Tendsto (fun n : ℕ => JJ φ (R / ((n + 1 : ℕ) : ℝ)) (n + 1) a) atTop (𝓝 (φ a)) := by
  rcases ha0.eq_or_lt with h0 | hpos
  · subst h0
    have : ∀ n : ℕ, JJ φ (R / ((n + 1 : ℕ) : ℝ)) (n + 1) 0 = φ 0 := by
      intro n
      have hNpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hh : 0 < R / ((n + 1 : ℕ) : ℝ) := div_pos hR hNpos
      rw [JJ_chord (n + 1) 0 (by omega) 0 (by simp) (by positivity) hh]
      simp
    simp only [this]; exact tendsto_const_nhds
  · have hcont : ContinuousAt φ a :=
      ((hφ.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds hpos)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (R / δ)
    refine ⟨N0, fun n hn => ?_⟩
    have hNpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hh : 0 < R / ((n + 1 : ℕ) : ℝ) := div_pos hR hNpos
    have hhδ : R / ((n + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have : R / δ < ((n + 1 : ℕ) : ℝ) := by
        have : (N0:ℝ) ≤ n := by exact_mod_cast hn
        push_cast; linarith
      rw [div_lt_iff₀ hδ] at this; linarith
    obtain ⟨j, hj, h1, h2⟩ := exists_idx hR (n + 1) (by omega) ha0 haR
    have hlow := (JJ_ge hφ hR n ha0 haR).1
    rw [JJ_chord (n + 1) j hj a h1 h2 hh] at hlow ⊢
    obtain ⟨_, b⟩ := chord_bounds hφ hh j h1 h2
    generalize R / ((n + 1 : ℕ) : ℝ) = h at *
    have hd1 : dist (φ (j * h)) (φ a) < ε := by
      apply hδ'; rw [Real.dist_eq, abs_lt]; push_cast at h2 ⊢; constructor <;> nlinarith
    have hd2 : dist (φ (((j + 1 : ℕ) : ℝ) * h)) (φ a) < ε := by
      apply hδ'; rw [Real.dist_eq, abs_lt]; push_cast at h1 h2 ⊢; constructor <;> nlinarith
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    rw [Real.dist_eq, abs_lt]
    have hm : max (φ (j * h)) (φ (((j + 1 : ℕ) : ℝ) * h)) < φ a + ε :=
      max_lt (by linarith [hd1.2]) (by linarith [hd2.2])
    constructor <;> linarith


lemma ae_Icc (μ : Measure ℝ) {R : ℝ} (h0 : μ (Set.Iio 0) = 0) (hR : μ (Set.Ioi R) = 0) :
    ∀ᵐ r ∂μ, 0 ≤ r ∧ r ≤ R := by
  rw [ae_iff]
  refine measure_mono_null (t := Set.Iio 0 ∪ Set.Ioi R) (fun r hr => ?_) (measure_union_null h0 hR)
  simp only [Set.mem_setOf_eq, not_and_or, not_le] at hr
  rcases hr with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma intJ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hr : Integrable (fun r : ℝ => r) μ)
    (hg : ∀ x : ℝ, 0 ≤ x → Integrable (fun r : ℝ => max (r - x) 0) μ) (φ : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (N : ℕ) :
    Integrable (JJ φ h N) μ ∧ ∫ r, JJ φ h N r ∂μ = φ 0 + sl φ h 0 * ∫ r, r ∂μ +
      ∑ k ∈ Finset.range (N - 1), (sl φ h (k + 1) - sl φ h k) *
        ∫ r, max (r - ((k + 1 : ℕ) : ℝ) * h) 0 ∂μ := by
  have hk : ∀ k : ℕ, Integrable (fun r : ℝ => (sl φ h (k + 1) - sl φ h k) * max (r - ((k + 1 : ℕ) : ℝ) * h) 0) μ :=
    fun k => (hg _ (by positivity)).const_mul _
  have hsum : Integrable (fun r : ℝ => ∑ k ∈ Finset.range (N - 1),
      (sl φ h (k + 1) - sl φ h k) * max (r - ((k + 1 : ℕ) : ℝ) * h) 0) μ :=
    integrable_finset_sum _ (fun k _ => hk k)
  have h1 : Integrable (fun r : ℝ => φ 0 + sl φ h 0 * r) μ := (integrable_const _).add (hr.const_mul _)
  have hJ : Integrable (JJ φ h N) μ := h1.add hsum
  refine ⟨hJ, ?_⟩
  have e : JJ φ h N = fun r => (φ 0 + sl φ h 0 * r) + ∑ k ∈ Finset.range (N - 1),
      (sl φ h (k + 1) - sl φ h k) * max (r - ((k + 1 : ℕ) : ℝ) * h) 0 := by
    funext r; unfold JJ; ring
  rw [e, integral_add h1 hsum, integral_add (integrable_const _) (hr.const_mul _), integral_const,
    integral_const_mul, integral_finset_sum _ (fun k _ => hk k)]
  simp only [probReal_univ, one_smul, integral_const_mul]

theorem abs_lim (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R)
    (h0 : μ (Set.Iio 0) = 0) (hRμ : μ (Set.Ioi R) = 0)
    (hg : ∀ x : ℝ, 0 ≤ x → Integrable (fun r : ℝ => max (r - x) 0) μ)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Ici 0) φ) (hφi : Integrable φ μ) :
    Tendsto (fun n : ℕ => ∫ r, JJ φ (R / ((n + 1 : ℕ) : ℝ)) (n + 1) r ∂μ) atTop (𝓝 (∫ r, φ r ∂μ)) := by
  have hae := ae_Icc μ h0 hRμ
  have hr : Integrable (fun r : ℝ => r) μ := by
    refine (hg 0 le_rfl).congr ?_
    filter_upwards [hae] with r hr
    simp [max_eq_left hr.1]
  have hJi : ∀ n : ℕ, Integrable (JJ φ (R / ((n + 1 : ℕ) : ℝ)) (n + 1)) μ := fun n =>
    (intJ μ hr hg φ _ (div_pos hR (by positivity)) _).1
  refine tendsto_integral_of_dominated_convergence (fun a => ‖φ a‖ + |max (φ 0) (φ R)|)
    (fun n => (hJi n).aestronglyMeasurable) (hφi.norm.add (integrable_const _)) (fun n => ?_) ?_
  · filter_upwards [hae] with r hr
    obtain ⟨a, b⟩ := JJ_ge hφ hR n hr.1 hr.2
    rw [Real.norm_eq_abs, abs_le]
    have := neg_abs_le (φ r)
    have := le_abs_self (max (φ 0) (φ R))
    have := abs_nonneg (max (φ 0) (φ R))
    rw [Real.norm_eq_abs]
    constructor <;> linarith [neg_abs_le (φ r), le_abs_self (φ r)]
  · filter_upwards [hae] with r hr
    exact JJ_tendsto hφ hR hr.1 hr.2

theorem abs_main (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : ℝ} (hR : 0 < R)
    (hμ0 : μ (Set.Iio 0) = 0) (hμR : μ (Set.Ioi R) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hνR : ν (Set.Ioi R) = 0)
    (hgμ : ∀ x : ℝ, 0 ≤ x → Integrable (fun r : ℝ => max (r - x) 0) μ)
    (hgν : ∀ x : ℝ, 0 ≤ x → Integrable (fun r : ℝ => max (r - x) 0) ν)
    (hmean : ∫ r, r ∂ν = ∫ r, r ∂μ)
    (hle : ∀ x : ℝ, 0 ≤ x → ∫ r, max (r - x) 0 ∂ν ≤ ∫ r, max (r - x) 0 ∂μ)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Ici 0) φ) (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ∫ r, φ r ∂ν ≤ ∫ r, φ r ∂μ := by
  have hrμ : Integrable (fun r : ℝ => r) μ := by
    refine (hgμ 0 le_rfl).congr ?_
    filter_upwards [ae_Icc μ hμ0 hμR] with r hr
    simp [max_eq_left hr.1]
  have hrν : Integrable (fun r : ℝ => r) ν := by
    refine (hgν 0 le_rfl).congr ?_
    filter_upwards [ae_Icc ν hν0 hνR] with r hr
    simp [max_eq_left hr.1]
  refine le_of_tendsto_of_tendsto' (abs_lim ν hR hν0 hνR hgν φ hφ hφν) (abs_lim μ hR hμ0 hμR hgμ φ hφ hφμ) (fun n => ?_)
  have hh : 0 < R / ((n + 1 : ℕ) : ℝ) := div_pos hR (by positivity)
  rw [(intJ ν hrν hgν φ _ hh _).2, (intJ μ hrμ hgμ φ _ hh _).2, hmean]
  have hs : ∀ k : ℕ, 0 ≤ sl φ (R / ((n + 1 : ℕ) : ℝ)) (k + 1) - sl φ (R / ((n + 1 : ℕ) : ℝ)) k :=
    fun k => sub_nonneg.2 (sl_mono hφ hh k)
  exact add_le_add le_rfl (Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (hle _ (by positivity)) (hs k)))

end C23
end CatalyticLorenzRE

namespace CatalyticLorenzRE
namespace C23

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Pi_rho {ρ σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (hs : SuppLE ρ σ) : suppProj σ * ρ = ρ := by
  have hH := hσ.isHermitian
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  have hu : ρ.mulVecLin u ∈ LinearMap.range σ.mulVecLin := hs ⟨u, rfl⟩
  obtain ⟨w, hw⟩ := hu
  simp only [Matrix.toLin'_apply, Matrix.mulVecLin_apply] at hw ⊢
  rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, L22.Pi_mul_sigma hH]

lemma Pi_sub_rho {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h3 : ρ.trace.re = 1)
    (hσ : σ.PosSemidef) (hs : SuppLE ρ σ) : (suppProj σ - ρ).PosSemidef := by
  have hH := hσ.isHermitian
  have hP : (suppProj σ).IsHermitian := (L22.Pi_eff hH).1.isHermitian
  have e1 := Pi_rho hσ hs
  have e2 : ρ * suppProj σ = ρ := by
    have := congrArg Matrix.conjTranspose e1
    rwa [Matrix.conjTranspose_mul, hP.eq, hρ.isHermitian.eq] at this
  have := (L22.rho_le_one hρ h3).mul_mul_conjTranspose_same (suppProj σ)
  rw [hP.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, L22.Pi_idem hH, e1, e2] at this
  exact this

lemma posProj_zero {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hn : (-M).PosSemidef) : posProj M = 0 := by
  rw [L22.posProj_eq hM]
  have : ∀ i, ¬ (0 < hM.eigenvalues i) := by
    intro i hi
    have h1 := hM.eigenvalues_eq i
    have h2 := hn.dotProduct_mulVec_nonneg (⇑(hM.eigenvectorBasis i))
    rw [Matrix.neg_mulVec, dotProduct_neg] at h2
    have h3 := (Complex.nonneg_iff.1 h2).1
    simp only [Complex.neg_re, Complex.zero_re] at h3
    rw [h1] at hi
    simp only [RCLike.re_to_complex] at hi
    linarith
  simp [this]


lemma bdd_supp (A : Pair) (hA : A.IsQ) : ∃ r : ℝ, 0 < r ∧ posProj (A.ρ - (r : ℂ) • A.σ) = 0 := by
  obtain ⟨⟨⟨hρ, hρt⟩, ⟨hσ, hσt⟩⟩, hs⟩ := hA
  have h3 : A.ρ.trace.re = 1 := by rw [hρt]; simp
  obtain ⟨s, hs0, hsP⟩ := L22.sigma_sub_Pi hσ
  have hP := Pi_sub_rho hρ h3 hσ hs
  refine ⟨1 / s + 1, by positivity, ?_⟩
  apply posProj_zero
  · have := L22.herm_Mg hρ.isHermitian hσ.isHermitian (1 / s + 1)
    exact this
  · have e : -(A.ρ - ((1 / s + 1 : ℝ) : ℂ) • A.σ) = A.σ + ((1 / s : ℝ) : ℂ) • (A.σ - (s : ℂ) • suppProj A.σ)
        + (suppProj A.σ - A.ρ) := by
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      ext i j
      simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e]
    exact (hσ.add (hsP.smul (by positivity))).add hP

lemma hockey_zero (A : Pair) (hA : A.IsState) : A.hockey 0 = 1 := by
  obtain ⟨⟨hρ, hρt⟩, _⟩ := hA
  unfold Pair.hockey
  have e : A.ρ - ((0 : ℝ) : ℂ) • A.σ = A.ρ := by simp
  rw [e, E67.hockey_eq hρ.isHermitian]
  have htr : A.ρ.trace = ∑ i, ((hρ.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hρ.isHermitian.trace_eq_sum_eigenvalues]; simp
  have hs : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have := congrArg Complex.re htr
    rw [hρt] at this
    simpa [Complex.re_sum] using this.symm
  rw [← hs]
  exact Finset.sum_congr rfl (fun i _ => max_eq_left (hρ.eigenvalues_nonneg i))

lemma cvx_hinge (γ : ℝ) : ConvexOn ℝ (Set.Ici 0) (fun r : ℝ => max (r - γ) 0) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 := le_max_left (x - γ) 0
  have h2 := le_max_left (y - γ) 0
  have h3 := le_max_right (x - γ) 0
  have h4 := le_max_right (y - γ) 0
  apply max_le
  · have e : a * x + b * y - γ = a * (x - γ) + b * (y - γ) := by
      have : b = 1 - a := by linarith
      subst this; ring
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · nlinarith [mul_nonneg ha (h3), mul_nonneg hb h4]

theorem main (A B : Pair) (hA : A.IsQ) (hB : B.IsQ) (μ ν : Measure ℝ)
    (hμ : IsLayerCake A μ) (hν : IsLayerCake B ν) :
    LorenzGE A B ↔ ConvexOrderGE μ ν := by
  have hμ' := hμ
  have hν' := hν
  obtain ⟨hμp, hμ0, hμt⟩ := hμ'
  obtain ⟨hνp, hν0, hνt⟩ := hν'
  haveI := hμp
  haveI := hνp
  have LA := (L22.main A hA.1).2 μ hμ
  have LB := (L22.main B hB.1).2 ν hν
  have E := (E67.main.2 A B hA.1 hB.1)
  constructor
  · intro hL φ hφ hφμ hφν
    have hle := E.1 hL
    obtain ⟨r1, hr1, hp1⟩ := bdd_supp A hA
    obtain ⟨r2, hr2, hp2⟩ := bdd_supp B hB
    have hb : ∀ (C : Pair) (ξ : Measure ℝ) (r : ℝ), IsLayerCake C ξ →
        posProj (C.ρ - (r : ℂ) • C.σ) = 0 → 0 < r → ξ (Set.Ioi r) = 0 := by
      intro C ξ r hξ hp hr
      rw [hξ.2.2 r hr, hp]; simp
    have hbμ := hb A μ r1 hμ hp1 hr1
    have hbν := hb B ν r2 hν hp2 hr2
    have hmono : ∀ (ξ : Measure ℝ) (r : ℝ), ξ (Set.Ioi r) = 0 → r ≤ max r1 r2 → ξ (Set.Ioi (max r1 r2)) = 0 :=
      fun ξ r h hle => measure_mono_null (Set.Ioi_subset_Ioi hle) h
    have hRpos : 0 < max r1 r2 := lt_max_of_lt_left hr1
    have mean : ∀ (C : Pair) (hC : C.IsQ) (ξ : Measure ℝ), IsLayerCake C ξ → ∫ r, r ∂ξ = 1 := by
      intro C hC ξ hξ
      have h0 := hξ.2.1
      have hae : ∀ᵐ r ∂ξ, 0 ≤ r := by
        rw [ae_iff]
        have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
        rw [this]; exact h0
      have := ((L22.main C hC.1).2 ξ hξ 0 le_rfl).2.1 hC.2
      rw [hockey_zero C hC.1] at this
      rw [this]
      refine integral_congr_ae ?_
      filter_upwards [hae] with r hr
      simp [max_eq_left hr]
    refine abs_main μ ν hRpos hμ0 (hmono μ r1 hbμ (le_max_left _ _)) hν0
      (hmono ν r2 hbν (le_max_right _ _)) (fun x hx => (LA x hx).1) (fun x hx => (LB x hx).1)
      ((mean B hB ν hν).trans (mean A hA μ hμ).symm) (fun x hx => ?_) φ hφ hφμ hφν
    rw [← (LA x hx).2.1 hA.2, ← (LB x hx).2.1 hB.2]
    exact hle x hx
  · intro hC
    refine E.2 (fun γ hγ => ?_)
    have h := hC _ (cvx_hinge γ) (LA γ hγ).1 (LB γ hγ).1
    rw [(LB γ hγ).2.1 hB.2, (LA γ hγ).2.1 hA.2]
    exact h

end C23
end CatalyticLorenzRE

theorem solution (A B : CatalyticLorenzRE.Pair) (hA : A.IsQ) (hB : B.IsQ)
    (μ ν : MeasureTheory.Measure ℝ)
    (hμ : CatalyticLorenzRE.IsLayerCake A μ) (hν : CatalyticLorenzRE.IsLayerCake B ν) :
    CatalyticLorenzRE.LorenzGE A B ↔ CatalyticLorenzRE.ConvexOrderGE μ ν :=
  CatalyticLorenzRE.C23.main A B hA hB μ ν hμ hν
