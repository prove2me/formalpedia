-- Prove2me | solution 1 for GaussRepeaterNoGo.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T10:02:24.228044+00:00
-- url     : https://prove2.me/submissions/cfe1e18a-16ae-4049-ab3f-cfe2a0f233ce

import Mathlib
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_4a.hex_09.Def_GaussRepeaterNoGo_FracExt

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance)
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (IsValidCov Omega)

namespace GaussRepeaterNoGo

private theorem repeater_cplx_mul {m n o : Type} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    cplx (A * B) = cplx A * cplx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem repeater_cplx_apply {m n : Type} (X : Matrix m n ℝ) (i : m) (j : n) :
    cplx X i j = (X i j : ℂ) := rfl

private theorem repeater_vacuum (B : Type) [Fintype B] [DecidableEq B] :
    IsValidCov (1 : OscillatorCovariance B) := by
  let L : Matrix (B × Fin 2) B ℂ := fun a b =>
    if a.1 = b then if a.2 = 0 then 1 else -Complex.I else 0
  have hL : L * Lᴴ = (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) + Complex.I • cplx (Omega B) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [Matrix.mul_apply]
    have he (b' : B) : L (a,i) b' * Lᴴ b' (b,j) =
      if a = b' then L (a,i) a * Lᴴ a (b,j) else 0 := by
      by_cases h : a = b'
      · subst b'
        simp
      · simp [L, h]
    rw [show (∑ b', L (a,i) b' * Lᴴ b' (b,j)) =
        ∑ b' : B, (if a = b' then L (a,i) a * Lᴴ a (b,j) else 0) from
        Finset.sum_congr rfl (fun b' _ => he b')]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a), Matrix.conjTranspose_apply]
    by_cases h : a = b
    · subst b
      have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
        simp [L, Omega, repeater_cplx_apply, Matrix.one_apply, Complex.star_def, Complex.I_mul_I]
    · simp only [L, h, Ne.symm h, Prod.fst, Prod.snd, ite_false, ite_true, if_true, star_zero, mul_zero,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Omega, repeater_cplx_apply,
        Complex.ofReal_zero, smul_zero, add_zero, Prod.ext_iff, false_and]
  refine ⟨transpose_one, ?_⟩
  have hcoe : (1 : OscillatorCovariance B).map (fun x : ℝ => (x : ℂ)) =
      (1 : Matrix (B × Fin 2) (B × Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  change ((1 : OscillatorCovariance B).map _ + Complex.I • cplx (Omega B)).PosSemidef
  rw [hcoe, ← hL]
  exact Matrix.posSemidef_self_mul_conjTranspose L

private theorem repeater_mix_cov {B : Type} [Fintype B] [DecidableEq B]
    (Δ : OscillatorCovariance B) (hΔ : IsValidCov Δ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    IsValidCov (a • Δ + b • (1 : OscillatorCovariance B)) := by
  obtain ⟨ht, hp⟩ := hΔ
  have h0 := (repeater_vacuum B).2
  refine ⟨by simp [ht], ?_⟩
  change (cplx (a • Δ + b • (1 : OscillatorCovariance B)) +
    Complex.I • cplx (Omega B)).PosSemidef
  convert (hp.smul ha).add (h0.smul hb) using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, repeater_cplx_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul, Matrix.map_apply]
  have hsc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hs
  linear_combination -(Complex.I * (↑(Omega B i j) : ℂ)) * hsc

private theorem repeater_dsum_lift_diagonal {A B : Type} [DecidableEq A] [DecidableEq B]
    (g : ℝ) :
    cplx (liftB (g • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ)) :
      Matrix ((A ⊕ B) × Fin 2) ((A ⊕ B) × Fin 2) ℝ) =
    diagonal (fun a => if a.1.isLeft then (1 : ℂ) else (g : ℂ)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rcases a with a | a <;> rcases b with b | b <;>
    simp [liftB, dsum, repeater_cplx_apply, Matrix.diagonal_apply, Matrix.one_apply, apply_ite,
      Prod.ext_iff, mul_ite] <;> split_ifs <;> simp_all

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

/-- arXiv:2606.05097v2, Lemma 3 (Composition with attenuation), p. 3: if the QCM `V_AB` is
`1/γ`-extendable, then after the attenuation channel `A_λ : B → B` the QCM
`V'_AB = (I_A ⊕ √λ I_B) V_AB (I_A ⊕ √λ I_B) + 0_A ⊕ (1 − λ) I_B` is `1/(λγ)`-extendable; for
every `λ ∈ [0, 1]` (and every `γ ∈ [0, 1]`, part of `FracExt`). -/
theorem _root_.solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : OscillatorCovariance (A ⊕ B)) (lam γ : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hV : FracExt V γ) :
    FracExt (attenB lam V) (lam * γ) := by
  obtain ⟨hγ₀, hγ₁, Δ, hΔ, hP⟩ := hV
  refine ⟨mul_nonneg hlam₀ hγ₀, mul_le_one₀ hlam₁ hγ₀ hγ₁, ?_⟩
  let a : ℝ := if lam * γ = 1 then 1 else lam * (1 - γ) / (1 - lam * γ)
  let b : ℝ := if lam * γ = 1 then 0 else (1 - lam) / (1 - lam * γ)
  have hn : 0 ≤ 1 - lam * γ := sub_nonneg.mpr (mul_le_one₀ hlam₁ hγ₀ hγ₁)
  have ha : 0 ≤ a := by
    unfold a
    split_ifs <;> positivity
  have hb : 0 ≤ b := by
    unfold b
    split_ifs <;> positivity
  have haz : (1 - lam * γ) * a = lam * (1 - γ) := by
    unfold a
    split_ifs with h
    · have hh : lam * γ ≤ lam * 1 := mul_le_mul_of_nonneg_left hγ₁ hlam₀
      have hl : lam = 1 := by linarith
      rw [hl, one_mul] at h
      simp [hl, h]
    · field_simp [sub_ne_zero.mpr (Ne.symm h)]
  have hbz : (1 - lam * γ) * b = 1 - lam := by
    unfold b
    split_ifs with h
    · have hh : lam * γ ≤ lam * 1 := mul_le_mul_of_nonneg_left hγ₁ hlam₀
      have hl : lam = 1 := by linarith
      simp [hl]
    · field_simp [sub_ne_zero.mpr (Ne.symm h)]
  have hab : a + b = 1 := by
    by_cases h : lam * γ = 1
    · simp [a, b, h]
    · have he : (1 - lam * γ) * (a + b - 1) = 0 := by linear_combination haz + hbz
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm h)))
  let Δ' : OscillatorCovariance B := a • Δ + b • (1 : OscillatorCovariance B)
  refine ⟨Δ', repeater_mix_cov Δ hΔ a b ha hb hab, ?_⟩
  let D : Matrix ((A ⊕ B) × Fin 2) ((A ⊕ B) × Fin 2) ℂ :=
    diagonal (fun a => if a.1.isLeft then (1 : ℂ) else (Real.sqrt lam : ℂ))
  have hD : Dᴴ = D := by
    ext x y
    by_cases hxy : x = y
    · subst y
      rw [Matrix.conjTranspose_apply]
      simp only [D, Matrix.diagonal_apply_eq, Complex.star_def]
      split_ifs <;> simp
    · simp [D, Matrix.diagonal_apply, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
  have hp := hP.mul_mul_conjTranspose_same D
  rw [hD] at hp
  convert hp using 1
  rw [show (cplx (attenB lam V)) =
    D * cplx V * D +
      cplx (dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℝ)
        ((1 - lam) • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ))) by
      unfold attenB
      rw [show ∀ X Y : OscillatorCovariance (A ⊕ B), cplx (X+Y)=cplx X+cplx Y by
        intro X Y; ext i j; simp [repeater_cplx_apply]]
      rw [repeater_cplx_mul, repeater_cplx_mul, repeater_dsum_lift_diagonal]]
  have hsq : (Real.sqrt lam : ℂ) ^ 2 = (lam : ℂ) := by exact_mod_cast Real.sq_sqrt hlam₀
  have hazc : (1 - (lam : ℂ) * (γ : ℂ)) * (a : ℂ) = (lam : ℂ) * (1 - (γ : ℂ)) := by
    exact_mod_cast haz
  have hbzc : (1 - (lam : ℂ) * (γ : ℂ)) * (b : ℂ) = 1 - (lam : ℂ) := by
    exact_mod_cast hbz
  ext ⟨x,i⟩ ⟨y,j⟩
  rcases x with x | x <;> rcases y with y | y <;>
    simp [D, Δ', dsum, repeater_cplx_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub, Prod.ext_iff] <;>
    try (ring; done)
  by_cases h : x = y ∧ i = j
  · obtain ⟨rfl,rfl⟩ := h
    simp
    linear_combination
      Complex.I * (γ : ℂ) * Omega B (x,i) (x,i) * hsq +
      ((1 - (γ : ℂ)) * Δ (x,i) (x,i)) * hsq -
      (Δ (x,i) (x,i) : ℂ) * hazc - hbzc
  · simp [apply_ite, h]
    linear_combination
      Complex.I * (γ : ℂ) * Omega B (x,i) (y,j) * hsq +
      ((1 - (γ : ℂ)) * Δ (x,i) (y,j)) * hsq -
      (Δ (x,i) (y,j) : ℂ) * hazc


end GaussRepeaterNoGo
