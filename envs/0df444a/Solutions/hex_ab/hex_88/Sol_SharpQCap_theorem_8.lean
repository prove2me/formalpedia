-- Prove2me | solution 1 for SharpQCap.theorem_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:41:50.573112+00:00
-- url     : https://prove2.me/submissions/56a6840b-783a-4205-8fa5-387d87f962c9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight
import Theorems.hex_6a.hex_3d.Thm_SharpQCap_proposition_9
import Theorems.hex_be.hex_ee.Thm_SharpQCap_proposition_7
import Theorems.hex_00.hex_5e.Thm_SharpQCap_eq_41

open Matrix

namespace SharpQCap
namespace T8R
open WildeQIT

/-! ### Linear-algebra facts about Kraus channels -/

section Lin

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma apply_smul (R : QChannel X Y) (a : ℂ) (Z : Matrix X X ℂ) :
    R.apply (a • Z) = a • R.apply Z := by
  simp only [QChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma apply_add (R : QChannel X Y) (Z Z' : Matrix X X ℂ) :
    R.apply (Z + Z') = R.apply Z + R.apply Z' := by
  simp only [QChannel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma apply_zero (R : QChannel X Y) : R.apply 0 = 0 := by
  simp [QChannel.apply]

/-- The identity channel. -/
def idCh (X : Type) [Fintype X] [DecidableEq X] : QChannel X X where
  ι := Unit
  K _ := 1
  complete := by simp

lemma idCh_apply (Z : Matrix X X ℂ) : (idCh X).apply Z = Z := by
  show ∑ _i : Unit, (1 : Matrix X X ℂ) * Z * (1 : Matrix X X ℂ)ᴴ = Z
  simp

end Lin

/-! ### Block projections and the decoding channel -/

section Dec

variable {B₀ B₁ B : Type} [Fintype B₀] [DecidableEq B₀] [Fintype B₁] [DecidableEq B₁]
  [Fintype B] [DecidableEq B]

/-- `⟨(inl b, c)|`, reading the block `B₀ ⊗ |c⟩`. -/
def blk0 (B₀ B₁ : Type) [DecidableEq B₀] [DecidableEq B₁] (c : Fin 2) :
    Matrix B₀ ((B₀ ⊕ B₁) × Fin 2) ℂ :=
  Matrix.of fun b p => if p = (Sum.inl b, c) then 1 else 0

/-- `⟨(inr b, c)|`, reading the block `B₁ ⊗ |c⟩`. -/
def blk1 (B₀ B₁ : Type) [DecidableEq B₀] [DecidableEq B₁] (c : Fin 2) :
    Matrix B₁ ((B₀ ⊕ B₁) × Fin 2) ℂ :=
  Matrix.of fun b p => if p = (Sum.inr b, c) then 1 else 0

lemma blk_complete :
    ∑ c, (blk0 B₀ B₁ c)ᴴ * blk0 B₀ B₁ c + ∑ c, (blk1 B₀ B₁ c)ᴴ * blk1 B₀ B₁ c = 1 := by
  ext ⟨s, c⟩ ⟨s', c'⟩
  rcases s with b | b <;> rcases s' with b' | b' <;>
    simp [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, blk0, blk1,
      Matrix.one_apply, Fin.sum_univ_two, eq_comm] <;>
    fin_cases c <;> fin_cases c' <;> simp

lemma kraus_block_sum {Z : Type} [Fintype Z] [DecidableEq Z] (R : QChannel Z B)
    (π : Matrix Z ((B₀ ⊕ B₁) × Fin 2) ℂ) :
    ∑ i, (R.K i * π)ᴴ * (R.K i * π) = πᴴ * π := by
  calc ∑ i, (R.K i * π)ᴴ * (R.K i * π) = πᴴ * (∑ i, (R.K i)ᴴ * R.K i) * π := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = πᴴ * π := by rw [R.complete, Matrix.mul_one]

/-- The decoder that applies `R₀` on the `B₀`-blocks and `R₁` on the `B₁`-blocks of
`(B₀ ⊕ B₁) ⊗ C` (reading and discarding the flag). -/
def decCh (R₀ : QChannel B₀ B) (R₁ : QChannel B₁ B) : QChannel ((B₀ ⊕ B₁) × Fin 2) B where
  ι := (R₀.ι × Fin 2) ⊕ (R₁.ι × Fin 2)
  K l := match l with
    | Sum.inl (i, c) => R₀.K i * blk0 B₀ B₁ c
    | Sum.inr (j, c) => R₁.K j * blk1 B₀ B₁ c
  complete := by
    rw [Fintype.sum_sum_type]
    simp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_comm (s := (Finset.univ : Finset R₁.ι))]
    simp only [kraus_block_sum]
    exact blk_complete

lemma decCh_apply (R₀ : QChannel B₀ B) (R₁ : QChannel B₁ B)
    (Y : Matrix ((B₀ ⊕ B₁) × Fin 2) ((B₀ ⊕ B₁) × Fin 2) ℂ) :
    (decCh R₀ R₁).apply Y =
      ∑ c, R₀.apply (blk0 B₀ B₁ c * Y * (blk0 B₀ B₁ c)ᴴ) +
        ∑ c, R₁.apply (blk1 B₀ B₁ c * Y * (blk1 B₀ B₁ c)ᴴ) := by
  show (∑ l : (R₀.ι × Fin 2) ⊕ (R₁.ι × Fin 2),
      (decCh R₀ R₁).K l * Y * ((decCh R₀ R₁).K l)ᴴ) = _
  rw [Fintype.sum_sum_type]
  simp only [decCh]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (s := (Finset.univ : Finset R₁.ι))]
  congr 1
  · refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]

lemma blk0_emb0 (c : Fin 2) :
    blk0 B₀ B₁ c * flagEmb0 B₀ B₁ = if c = 0 then 1 else 0 := by
  ext b b'
  fin_cases c <;> simp [Matrix.mul_apply, blk0, flagEmb0, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_two, eq_comm]

lemma blk0_emb1 (c : Fin 2) : blk0 B₀ B₁ c * flagEmb1 B₀ B₁ = 0 := by
  ext b b'
  simp [Matrix.mul_apply, blk0, flagEmb1, Fintype.sum_prod_type, Fintype.sum_sum_type]

lemma blk1_emb0 (c : Fin 2) : blk1 B₀ B₁ c * flagEmb0 B₀ B₁ = 0 := by
  ext b b'
  simp [Matrix.mul_apply, blk1, flagEmb0, Fintype.sum_prod_type, Fintype.sum_sum_type]

lemma blk1_emb1 (c : Fin 2) :
    blk1 B₀ B₁ c * flagEmb1 B₀ B₁ = if c = 1 then 1 else 0 := by
  ext b b'
  fin_cases c <;> simp [Matrix.mul_apply, blk1, flagEmb1, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_two, eq_comm]

end Dec

/-! ### The flagged channel and its decoding -/

section Flag

variable {A' B₀ B₁ B : Type} [Fintype A'] [DecidableEq A'] [Fintype B₀] [DecidableEq B₀]
  [Fintype B₁] [DecidableEq B₁] [Fintype B] [DecidableEq B]

lemma smul_conj {P Q : Type} [Fintype Q] (a : ℝ) (ha : 0 ≤ a) (E : Matrix P Q ℂ)
    (K : Matrix Q A' ℂ) (X : Matrix A' A' ℂ) :
    ((Real.sqrt a : ℂ) • (E * K)) * X * ((Real.sqrt a : ℂ) • (E * K))ᴴ =
      (a : ℂ) • (E * (K * X * Kᴴ) * Eᴴ) := by
  rw [conjTranspose_smul, conjTranspose_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  rw [RCLike.star_def, Complex.conj_ofReal, cSqrt_mul_self ha]

lemma flag_apply (K₀ : QChannel A' B₀) (K₁ : QChannel A' B₁) (q w : ℝ) (hq : 0 ≤ q)
    (hw : 0 ≤ w) (hqw : q + w = 1) (X : Matrix A' A' ℂ) :
    (flagged K₀ K₁ q w hq hw hqw).apply X =
      (q : ℂ) • (flagEmb0 B₀ B₁ * K₀.apply X * (flagEmb0 B₀ B₁)ᴴ) +
        (w : ℂ) • (flagEmb1 B₀ B₁ * K₁.apply X * (flagEmb1 B₀ B₁)ᴴ) := by
  show (∑ l : K₀.ι ⊕ K₁.ι, flagKraus K₀ K₁ q w l * X * (flagKraus K₀ K₁ q w l)ᴴ) = _
  rw [Fintype.sum_sum_type]
  simp only [flagKraus, smul_conj q hq, smul_conj w hw]
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  congr 2
  · simp only [QChannel.apply, Matrix.mul_sum, Matrix.sum_mul]
  · simp only [QChannel.apply, Matrix.mul_sum, Matrix.sum_mul]

lemma blk_conj {Z P : Type} [Fintype P] (π : Matrix Z P ℂ) (E₀ : Matrix P B₀ ℂ)
    (E₁ : Matrix P B₁ ℂ) (Z₀ : Matrix B₀ B₀ ℂ) (Z₁ : Matrix B₁ B₁ ℂ) (q w : ℂ) :
    π * (q • (E₀ * Z₀ * E₀ᴴ) + w • (E₁ * Z₁ * E₁ᴴ)) * πᴴ =
      q • ((π * E₀) * Z₀ * (π * E₀)ᴴ) + w • ((π * E₁) * Z₁ * (π * E₁)ᴴ) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
    Matrix.mul_assoc]

lemma dec_flag (R₀ : QChannel B₀ B) (R₁ : QChannel B₁ B) (K₀ : QChannel A' B₀)
    (K₁ : QChannel A' B₁) (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) (hqw : q + w = 1)
    (X : Matrix A' A' ℂ) :
    (decCh R₀ R₁).apply ((flagged K₀ K₁ q w hq hw hqw).apply X) =
      (q : ℂ) • R₀.apply (K₀.apply X) + (w : ℂ) • R₁.apply (K₁.apply X) := by
  rw [decCh_apply, flag_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [blk_conj, blk0_emb0, blk0_emb1, blk1_emb0, blk1_emb1]
  simp only [if_true, show ((1 : Fin 2) = 0) = False from by decide, if_false,
    show ((0 : Fin 2) = 1) = False from by decide]
  simp only [Matrix.one_mul, Matrix.zero_mul, conjTranspose_one, conjTranspose_zero,
    Matrix.mul_one, Matrix.mul_zero, smul_zero, add_zero, zero_add, apply_smul, apply_zero]

end Flag

/-! ### Theorem 8 -/

theorem main {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : Qexp N ≤ ((UAD N : ℝ) : EReal) := by
  obtain ⟨-, hmax⟩ := eq_41 N
  obtain ⟨hw0, hw1, A, S, hA, hN⟩ := hmax.1
  have hq : 0 ≤ 1 - wAD N := by linarith
  have hqw : (1 - wAD N) + wAD N = 1 := by ring
  unfold UAD
  rcases min_choice (Fintype.card A' : ℝ) (Fintype.card B) with h | h
  · rw [h]
    have hcomp : ∀ X, N.apply X = (decCh S (idCh B)).apply
        ((flagged (idCh A') A (1 - wAD N) (wAD N) hq hw0 hqw).apply X) := by
      intro X
      rw [dec_flag, idCh_apply, idCh_apply, hN X, add_comm]
    exact ((proposition_7 _ _ N hcomp).2).trans (proposition_9 (idCh A') A hA _ _ hq hw0 hqw)
  · rw [h]
    have hcomp : ∀ X, N.apply X = (decCh (idCh B) (idCh B)).apply
        ((flagged S A (1 - wAD N) (wAD N) hq hw0 hqw).apply X) := by
      intro X
      rw [dec_flag, idCh_apply, idCh_apply, hN X, add_comm]
    exact ((proposition_7 _ _ N hcomp).2).trans (proposition_9 S A hA _ _ hq hw0 hqw)

end T8R
end SharpQCap

open SharpQCap
open WildeQIT

/-- **Theorem 8** (antidegradable-weight bound). -/
theorem solution {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : Qexp N ≤ ((UAD N : ℝ) : EReal) :=
  T8R.main N
