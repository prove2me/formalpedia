-- Prove2me | solution 1 for CatalyticLorenzRE.eq_25
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:35:50.142347+00:00
-- url     : https://prove2.me/submissions/22ae905a-7a51-4a08-9aba-35963c72e8c8

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E25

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


lemma posPart_cfc (M : Matrix ι ι ℂ) : cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl


lemma sa_of (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (a b : ℝ) :
    IsSelfAdjoint (a • ρ - b • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact (IsSelfAdjoint.smul (star_trivial a) h1).sub (IsSelfAdjoint.smul (star_trivial b) h2)


lemma hockey_eq2 (A : Pair) (γ : ℝ) :
    A.hockey γ = ((A.ρ - (γ : ℂ) • A.σ)⁺).trace.re := by
  unfold Pair.hockey
  rw [posPart_cfc]

lemma ksub {κ : Type} [Fintype κ] {ι : Type} [Fintype ι] (X Y : Matrix ι ι ℂ) (τ : Matrix κ κ ℂ) :
    kroneckerMap (· * ·) (X - Y) τ = kroneckerMap (· * ·) X τ - kroneckerMap (· * ·) Y τ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [kroneckerMap_apply, Matrix.sub_apply]
  ring

lemma le_hockey {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {Λ : Matrix ι ι ℂ} (hΛ : Pair.IsEffect Λ) :
    (Λ * M).trace.re ≤ ∑ i, max (hM.eigenvalues i) 0 := by
  obtain ⟨w, hw, hv⟩ := core hM hΛ
  rw [hv]
  exact Finset.sum_le_sum (fun i _ => wle _ _ (hw i).1 (hw i).2)

lemma lorenz_iff (A B : Pair) (hA : A.IsState) (hB : B.IsState) :
    LorenzGE A B ↔ ∀ γ : ℝ, 0 ≤ γ → B.hockey γ ≤ A.hockey γ := by
  refine ⟨fun h γ hγ => ?_, fun h t ht => ?_⟩
  · have hp : 0 < 1 + γ := by linarith
    set t : ℝ := 1 / (1 + γ) with htd
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by rw [htd, div_le_one hp]; linarith
    have hg : (1 - t) / t = γ := by rw [htd]; field_simp; ring
    have := h t ⟨ht0.le, ht1⟩
    rw [pguess_pos A hA t ht0, pguess_pos B hB t ht0, hg] at this
    nlinarith
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, pguess_zero A hA, pguess_zero B hB]
    · rw [pguess_pos A hA t h0, pguess_pos B hB t h0]
      have := h ((1 - t) / t) (div_nonneg (by linarith [ht.2]) h0.le)
      nlinarith

lemma relmaj_hockey (A B : Pair) (hA : A.IsState) (hB : B.IsState) (h : RelMaj A B) (γ : ℝ) :
    B.hockey γ ≤ A.hockey γ := by
  obtain ⟨r, K, h1, h2, h3⟩ := h
  have hMA := herm_M A hA γ
  have hMB := herm_M B hB γ
  have hM : B.ρ - (γ : ℂ) • B.σ = ∑ i, K i * (A.ρ - (γ : ℂ) • A.σ) * (K i)ᴴ := by
    rw [← h2, ← h3]
    simp [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, Finset.smul_sum,
      Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨Λ', hΛ', hv⟩ := attain hMB
  set Λ : Matrix A.ι A.ι ℂ := ∑ i, (K i)ᴴ * Λ' * K i with hΛdef
  have hΛ : Pair.IsEffect Λ := by
    constructor
    · exact Matrix.posSemidef_sum _ (fun i _ => hΛ'.1.conjTranspose_mul_mul_same (K i))
    · have e : 1 - Λ = ∑ i, (K i)ᴴ * (1 - Λ') * K i := by
        simp [hΛdef, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, h1]
      rw [e]
      exact Matrix.posSemidef_sum _ (fun i _ => hΛ'.2.conjTranspose_mul_mul_same (K i))
  have key : (Λ' * (B.ρ - (γ : ℂ) • B.σ)).trace = (Λ * (A.ρ - (γ : ℂ) • A.σ)).trace := by
    rw [hM, hΛdef, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show Λ' * (K i * (A.ρ - (γ : ℂ) • A.σ) * (K i)ᴴ)
        = (Λ' * K i * (A.ρ - (γ : ℂ) • A.σ)) * (K i)ᴴ by simp [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  unfold Pair.hockey
  rw [hockey_eq hMB, hockey_eq hMA, ← hv, key]
  exact le_hockey hMA hΛ

lemma tensor_state (A : Pair) (hA : A.IsState) (τ : Matrix (Fin 2) (Fin 2) ℂ) (hτ : τ.PosSemidef)
    (htr : τ.trace = 1) : (A.tensor (qubitPair τ τ)).IsState := by
  refine ⟨⟨hA.1.1.kronecker hτ, ?_⟩, ⟨hA.2.1.kronecker hτ, ?_⟩⟩
  · show (kroneckerMap (· * ·) A.ρ τ).trace = 1
    rw [Matrix.trace_kronecker, hA.1.2, htr]; simp
  · show (kroneckerMap (· * ·) A.σ τ).trace = 1
    rw [Matrix.trace_kronecker, hA.2.2, htr]; simp

lemma tensor_hockey (A : Pair) (hA : A.IsState) (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : τ.PosSemidef) (htr : τ.trace = 1) (γ : ℝ) :
    (A.tensor (qubitPair τ τ)).hockey γ = A.hockey γ := by
  have hρ : A.ρ.PosSemidef := hA.1.1
  have hσ : A.σ.PosSemidef := hA.2.1
  have hsa : IsSelfAdjoint (A.ρ - (γ : ℂ) • A.σ) := by
    have := sa_of A.ρ A.σ hρ hσ 1 γ
    simpa [Complex.coe_smul] using this
  have hM : kroneckerMap (· * ·) A.ρ τ - (γ : ℂ) • kroneckerMap (· * ·) A.σ τ
      = kroneckerMap (· * ·) (A.ρ - (γ : ℂ) • A.σ) τ := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    ring
  have hτ0 : 0 ≤ τ := Matrix.nonneg_iff_posSemidef.2 hτ
  have hu := CFC.posPart_negPart_unique
    (a := kroneckerMap (· * ·) (A.ρ - (γ : ℂ) • A.σ) τ)
    (b := kroneckerMap (· * ·) ((A.ρ - (γ : ℂ) • A.σ)⁺) τ)
    (c := kroneckerMap (· * ·) ((A.ρ - (γ : ℂ) • A.σ)⁻) τ) ?_ ?_
    (Matrix.nonneg_iff_posSemidef.2
      ((Matrix.nonneg_iff_posSemidef.1 (CFC.posPart_nonneg _)).kronecker hτ))
    (Matrix.nonneg_iff_posSemidef.2
      ((Matrix.nonneg_iff_posSemidef.1 (CFC.negPart_nonneg _)).kronecker hτ))
  · have h0 : (A.tensor (qubitPair τ τ)).hockey γ
        = ((kroneckerMap (· * ·) (A.ρ - (γ : ℂ) • A.σ) τ)⁺).trace.re := by
      rw [hockey_eq2]
      exact congrArg (fun M => (M⁺).trace.re) hM
    rw [h0, hu.1, Matrix.trace_kronecker, htr, hockey_eq2]
    simp
  · rw [← ksub, CFC.posPart_sub_negPart _ hsa]
  · rw [← Matrix.mul_kronecker_mul, CFC.posPart_mul_negPart]
    simp

lemma tensor_lorenz (A B : Pair) (hA : A.IsState) (hB : B.IsState) (h : LorenzGE A B)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    LorenzGE (A.tensor (qubitPair τ τ)) (B.tensor (qubitPair τ τ)) := by
  rw [lorenz_iff _ _ (tensor_state A hA τ hτ htr) (tensor_state B hB τ hτ htr)]
  intro γ hγ
  rw [tensor_hockey A hA τ hτ htr, tensor_hockey B hB τ hτ htr]
  exact (lorenz_iff A B hA hB).1 h γ hγ

lemma cat_of_lorenz (A B : Pair) (hA : A.IsState) (hB : B.IsState) (h : LorenzGE A B) :
    CatLorenzGE A B := by
  set τ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hτdef
  have hτ : τ.PosSemidef := Matrix.PosSemidef.one.smul (Complex.nonneg_iff.2 ⟨by norm_num, by simp⟩)
  have htr : τ.trace = 1 := by
    simp [hτdef, Matrix.trace]
  exact ⟨qubitPair τ τ, ⟨⟨⟨hτ, htr⟩, ⟨hτ, htr⟩⟩, le_rfl⟩, tensor_lorenz A B hA hB h τ hτ htr⟩

end E25
end CatalyticLorenzRE

open CatalyticLorenzRE in
theorem solution :
    (∀ A B : CatalyticLorenzRE.Pair, A.IsQ → B.IsQ → CatalyticLorenzRE.RelMaj A B →
      CatalyticLorenzRE.LorenzGE A B) ∧
    (∀ A B : CatalyticLorenzRE.Pair, A.IsQ → B.IsQ → CatalyticLorenzRE.LorenzGE A B →
      CatalyticLorenzRE.CatLorenzGE A B ∧ ∀ τ : Matrix (Fin 2) (Fin 2) ℂ,
        CatalyticLorenzRE.IsFullRankQubit τ τ →
        CatalyticLorenzRE.LorenzGE (A.tensor (CatalyticLorenzRE.qubitPair τ τ))
          (B.tensor (CatalyticLorenzRE.qubitPair τ τ))) ∧
    (∀ D : CatalyticLorenzRE.Pair → ℝ, CatalyticLorenzRE.IsCatMono D →
      CatalyticLorenzRE.IsQLD D ∧ ∀ A B : CatalyticLorenzRE.Pair, A.IsQ → B.IsQ →
        CatalyticLorenzRE.RelMaj A B → D B ≤ D A) := by
  have p1 : ∀ A B : Pair, A.IsQ → B.IsQ → RelMaj A B → LorenzGE A B := fun A B hA hB h =>
    (E25.lorenz_iff A B hA.1 hB.1).2 (fun γ _ => E25.relmaj_hockey A B hA.1 hB.1 h γ)
  refine ⟨p1, fun A B hA hB h => ⟨E25.cat_of_lorenz A B hA.1 hB.1 h, fun τ hτ =>
    E25.tensor_lorenz A B hA.1 hB.1 h τ hτ.1.posSemidef hτ.2.1⟩, fun D hD => ?_⟩
  have hq : IsQLD D := fun A B hA hB h => hD A B hA hB (E25.cat_of_lorenz A B hA.1 hB.1 h)
  exact ⟨hq, fun A B hA hB h => hq A B hA hB (p1 A B hA hB h)⟩
