-- Prove2me | solution 1 for SemisimpleQFT.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:47:50.049658+00:00
-- url     : https://prove2.me/submissions/e489f3a5-eece-422f-9a48-d6e4be77fd14

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier
import Theorems.hex_57.hex_9b.Thm_SemisimpleQFT_theorem_2_11

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator Matrix

open SemisimpleQFT

namespace T34

variable {A : Type} [Ring A] [Algebra ℂ A] {Λ J ι : Type} [Fintype J] [DecidableEq J]
  [Fintype ι] [DecidableEq ι]

lemma block_expand (F : FourierData A Λ J) (M : Matrix J J ℂ)
    (hM : ∀ i j, F.lab i ≠ F.lab j → M i j = 0) :
    M = ∑ p : F.Idx, M p.row p.col • Matrix.single p.row p.col (1 : ℂ) := by
  ext i j
  have key : ∀ p : F.Idx, (M p.row p.col • Matrix.single p.row p.col (1 : ℂ)) i j =
      if p.row = i ∧ p.col = j then M i j else 0 := by
    intro p
    rw [Matrix.smul_apply, Matrix.single_apply]
    by_cases h : p.row = i ∧ p.col = j
    · rw [if_pos h, if_pos h, smul_eq_mul, mul_one, h.1, h.2]
    · rw [if_neg h, if_neg h, smul_zero]
  rw [Matrix.sum_apply, Finset.sum_congr rfl (fun p _ => key p)]
  by_cases h : F.lab i = F.lab j
  · have hs := Finset.sum_eq_single (s := Finset.univ)
      (f := fun p : F.Idx => if p.row = i ∧ p.col = j then M i j else 0) (⟨(i, j), h⟩ : F.Idx)
      (fun p _ hp => by
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hp
        apply Subtype.ext
        simp only [FourierData.Idx.row, FourierData.Idx.col] at h1 h2
        exact Prod.ext h1 h2) (fun hn => absurd (Finset.mem_univ _) hn)
    refine Eq.trans ?_ hs.symm
    simp [FourierData.Idx.row, FourierData.Idx.col]
  · have h0 : M i j = 0 := hM i j h
    refine Eq.trans h0 ?_
    symm
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply h
    rw [← h1, ← h2]
    exact p.2

lemma fourier_expand (F : FourierData A Λ J) (x : A) :
    x = ∑ p : F.Idx, F.rep x p.row p.col • F.EI p := by
  apply F.rep_injective
  rw [map_sum]
  simp only [map_smul, FourierData.EI]
  have : ∀ p : F.Idx, F.rep (F.E p.row p.col) = Matrix.single p.row p.col (1 : ℂ) :=
    fun p => F.rep_E p.2
  simp only [this]
  exact block_expand F (F.rep x) (F.rep_block x)

section Main

variable (F : FourierData A Λ J) (b : Module.Basis ι ℂ A)

lemma coord_vec (a : ι) :
    (CompBasis.ofBasis b).coord ((CompBasis.ofBasis b).vec a) = Pi.single a 1 := by
  simp [CompBasis.ofBasis, Module.Basis.equivFun_self, Finsupp.single_eq_pi_single]

lemma coord_expand (x : A) (a : ι) :
    (CompBasis.ofBasis b).coord x a =
      ∑ p : F.Idx, F.rep x p.row p.col * (CompBasis.ofBasis b).coord (F.EI p) a := by
  conv_lhs => rw [fourier_expand F x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

lemma inner_vec (x : A) (a : ι) :
    (CompBasis.ofBasis b).inner x ((CompBasis.ofBasis b).vec a) =
      conj ((CompBasis.ofBasis b).coord x a) := by
  unfold CompBasis.inner
  rw [coord_vec]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [Pi.single_apply, ha']
  · simp

lemma norm_EI_pos (p : F.Idx) : 0 < (CompBasis.ofBasis b).norm (F.EI p) := by
  unfold CompBasis.norm
  apply Real.sqrt_pos.mpr
  by_contra hle
  simp only [not_lt] at hle
  have hz : ∀ a, (CompBasis.ofBasis b).coord (F.EI p) a = 0 := by
    intro a
    have h0 : ∑ a : ι, ‖(CompBasis.ofBasis b).coord (F.EI p) a‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun a _ => by positivity))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).mp h0 a (Finset.mem_univ a)
    simpa using this
  have hE : F.EI p = 0 := by
    have : (CompBasis.ofBasis b).coord (F.EI p) = 0 := funext hz
    simp only [CompBasis.ofBasis, LinearEquiv.coe_coe] at this
    exact b.equivFun.injective (by rw [this, map_zero])
  have h2 := F.rep_E p.2
  rw [show F.E (Subtype.val p).1 (Subtype.val p).2 = F.EI p from rfl, hE, map_zero] at h2
  have h3 := congrArg (fun M : Matrix J J ℂ => M p.row p.col) h2
  simp [FourierData.Idx.row, FourierData.Idx.col] at h3

lemma FT_apply (p : F.Idx) (a : ι) :
    F.FT (CompBasis.ofBasis b) p a =
      conj ((CompBasis.ofBasis b).coord (F.EI p) a) / ((CompBasis.ofBasis b).norm (F.EI p) : ℂ) := by
  unfold FourierData.FT
  rw [Matrix.of_apply, inner_vec]

lemma FTtilde_apply (p : F.Idx) (a : ι) :
    F.FTtilde (CompBasis.ofBasis b) p a =
      ((CompBasis.ofBasis b).norm (F.EI p) : ℂ) * F.rep (b a) p.row p.col := by
  unfold FourierData.FTtilde
  rw [Matrix.of_apply]
  rfl

lemma ident1 : (F.FT (CompBasis.ofBasis b))ᴴ * F.FTtilde (CompBasis.ofBasis b) = 1 := by
  ext a a'
  rw [Matrix.mul_apply]
  have key : ∀ p : F.Idx, (F.FT (CompBasis.ofBasis b))ᴴ a p * F.FTtilde (CompBasis.ofBasis b) p a' =
      F.rep (b a') p.row p.col * (CompBasis.ofBasis b).coord (F.EI p) a := by
    intro p
    rw [Matrix.conjTranspose_apply, FT_apply, FTtilde_apply]
    have hn : ((CompBasis.ofBasis b).norm (F.EI p) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_EI_pos F b p).ne'
    rw [star_div₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
    field_simp
  rw [Finset.sum_congr rfl (fun p _ => key p), ← coord_expand]
  rw [show (b a') = (CompBasis.ofBasis b).vec a' from rfl, coord_vec]
  simp only [Pi.single_apply, Matrix.one_apply]
  try (by_cases h : a = a' <;> simp [h])

lemma ident2 : F.gram (CompBasis.ofBasis b) = F.FT (CompBasis.ofBasis b) * (F.FT (CompBasis.ofBasis b))ᴴ := by
  ext p q
  rw [Matrix.mul_apply]
  unfold FourierData.gram
  rw [Matrix.of_apply]
  unfold CompBasis.inner
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.conjTranspose_apply, FT_apply, FT_apply]
  rw [star_div₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  ring

lemma ident3 : F.FT (CompBasis.ofBasis b) - F.FTtilde (CompBasis.ofBasis b) =
    (F.gram (CompBasis.ofBasis b) - 1) * F.FTtilde (CompBasis.ofBasis b) := by
  rw [ident2, Matrix.sub_mul, Matrix.mul_assoc, ident1, Matrix.mul_one, Matrix.one_mul]

end Main

section Norms

variable (F : FourierData A Λ J) (b : Module.Basis ι ℂ A)

lemma norm_one_le {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simp)

theorem main_bound (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (hnice : F.IsNice (CompBasis.ofBasis b) δ) :
    ‖F.FT (CompBasis.ofBasis b) - F.FTtilde (CompBasis.ofBasis b)‖ ≤ 3 * δ := by
  set X := F.FT (CompBasis.ofBasis b) with hX
  set Y := F.FTtilde (CompBasis.ofBasis b) with hY
  set G := F.gram (CompBasis.ofBasis b) with hG
  have hGn : ‖G - 1‖ ≤ δ := hnice
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) hGn
  have h3 : X - Y = (G - 1) * Y := ident3 F b
  have hXY : ‖X - Y‖ ≤ δ * ‖Y‖ := by
    rw [h3]
    exact le_trans (Matrix.l2_opNorm_mul _ _) (mul_le_mul_of_nonneg_right hGn (norm_nonneg _))
  have hYX : ‖Y‖ ≤ ‖X‖ + δ * ‖Y‖ := by
    have : Y = X - (X - Y) := by abel
    calc ‖Y‖ = ‖X - (X - Y)‖ := by rw [← this]
      _ ≤ ‖X‖ + ‖X - Y‖ := norm_sub_le _ _
      _ ≤ ‖X‖ + δ * ‖Y‖ := by linarith
  have hXX : ‖X‖ * ‖X‖ ≤ 3 / 2 := by
    have e : ‖X‖ * ‖X‖ = ‖G‖ := by
      rw [hG, ident2, ← Matrix.l2_opNorm_conjTranspose X]
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self Xᴴ, Matrix.conjTranspose_conjTranspose]
    rw [e]
    have : G = (G - 1) + 1 := by abel
    calc ‖G‖ = ‖(G - 1) + 1‖ := by rw [← this]
      _ ≤ ‖G - 1‖ + ‖(1 : Matrix F.Idx F.Idx ℂ)‖ := norm_add_le _ _
      _ ≤ δ + 1 := add_le_add hGn norm_one_le
      _ ≤ 3 / 2 := by linarith
  have hXn : ‖X‖ ≤ 3 / 2 := by nlinarith [norm_nonneg X]
  have hYn : ‖Y‖ ≤ 3 := by nlinarith [norm_nonneg Y]
  calc ‖X - Y‖ ≤ δ * ‖Y‖ := hXY
    _ ≤ δ * 3 := mul_le_mul_of_nonneg_left hYn hδ0
    _ = 3 * δ := by ring

end Norms

theorem thm34 : ∃ C : ℝ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (Λ J ι : Type)
      [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
      (F : FourierData A Λ J) (b : Module.Basis ι ℂ A) (δ : ℝ),
      δ ≤ 1 / 2 → F.IsNice (CompBasis.ofBasis b) δ →
      QAlgorithms.specNorm (F.FT (CompBasis.ofBasis b) - F.FTtilde (CompBasis.ofBasis b)) ≤
        C * δ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by
  refine ⟨3, ?_⟩
  intro A _ _ Λ J ι _ _ _ _ F b δ hδ hnice
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) hnice
  have hmain := main_bound F b δ hδ hnice
  show ‖F.FT (CompBasis.ofBasis b) - F.FTtilde (CompBasis.ofBasis b)‖ ≤ _
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hz : F.FT (CompBasis.ofBasis b) - F.FTtilde (CompBasis.ofBasis b) = 0 := by
      ext p a
      exact (hempty.false a).elim
    rw [hz, norm_zero, h0]
    simp
  · have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast hpos) (by norm_num)
    calc ‖F.FT (CompBasis.ofBasis b) - F.FTtilde (CompBasis.ofBasis b)‖ ≤ 3 * δ := hmain
      _ = 3 * δ * 1 := by ring
      _ ≤ 3 * δ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)

section L35

lemma entry_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (p : m) (a : n) : ‖M p a‖ ≤ ‖M‖ := by
  set x : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (Pi.single a 1) with hx
  have h1 := Matrix.l2_opNorm_mulVec M x
  have hxn : ‖x‖ = 1 := by
    rw [hx]
    simp [EuclideanSpace.norm_eq, Pi.single_apply, Finset.sum_ite_eq']
  rw [hxn, mul_one] at h1
  refine le_trans ?_ h1
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv m ℂ).symm (M *ᵥ x)) p
  refine le_trans (le_of_eq ?_) h2
  congr 1
  simp [hx, Matrix.mulVec_single_one]

variable {A : Type} [Ring A] [Algebra ℂ A] {Λ J ι : Type} [Fintype J] [DecidableEq J]
  [Fintype ι] [DecidableEq ι]

lemma coord_E (F : FourierData A Λ J) (b : Module.Basis ι ℂ A) (bs : ι → A) (hbs : IsRegDual b bs)
    (i j : J) (hij : F.lab i = F.lab j) (a : ι) :
    (CompBasis.ofBasis b).coord (F.E i j) a = (F.dim (F.lab i) : ℂ) * F.rep (bs a) j i := by
  rw [(SemisimpleQFT.theorem_2_11 F b).2 bs hbs i j hij]
  simp only [CompBasis.ofBasis, LinearEquiv.coe_coe, map_smul, map_sum, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · simp [Module.Basis.equivFun_self, Finsupp.single_eq_pi_single]
  · intro a' _ ha'
    simp [Module.Basis.equivFun_self, Finsupp.single_eq_pi_single, Pi.single_apply, Ne.symm ha']
  · simp

theorem lem35 : ∃ C : ℝ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (Λ J ι : Type)
      [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
      (F : FourierData A Λ J) (b : Module.Basis ι ℂ A) (bs : ι → A) (δ : ℝ),
      IsRegDual b bs → δ ≤ 1 / 2 → F.IsNice (CompBasis.ofBasis b) δ →
      ∀ (a : ι) (i j : J), F.lab i = F.lab j →
        ‖F.rep (b a) i j -
            (F.dim (F.lab i) : ℂ) * conj (F.rep (bs a) j i) /
              (((CompBasis.ofBasis b).norm (F.E i j) : ℝ) : ℂ) ^ 2‖ ≤
          C * δ * Real.sqrt (Fintype.card ι : ℝ) / (CompBasis.ofBasis b).norm (F.E i j) := by
  refine ⟨3, ?_⟩
  intro A _ _ Λ J ι _ _ _ _ F b bs δ hbs hδ hnice a i j hij
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) hnice
  set p : F.Idx := ⟨(i, j), hij⟩ with hp
  have hE : F.EI p = F.E i j := rfl
  have hpos := norm_EI_pos F b p
  rw [hE] at hpos
  set N := (CompBasis.ofBasis b).norm (F.E i j) with hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  -- the entry of FTtilde - FT
  have hentry : F.FTtilde (CompBasis.ofBasis b) p a - F.FT (CompBasis.ofBasis b) p a =
      (N : ℂ) * (F.rep (b a) i j - (F.dim (F.lab i) : ℂ) * conj (F.rep (bs a) j i) / (N : ℂ) ^ 2) := by
    rw [FTtilde_apply, FT_apply, hE, coord_E F b bs hbs i j hij a]
    simp only [map_mul, Complex.conj_natCast]
    rw [← hN]
    show (N : ℂ) * F.rep (b a) i j - _ = _
    field_simp
  have hbound := main_bound F b δ hδ hnice
  have h1 : ‖F.FTtilde (CompBasis.ofBasis b) p a - F.FT (CompBasis.ofBasis b) p a‖ ≤ 3 * δ := by
    have := entry_le (F.FT (CompBasis.ofBasis b) - F.FTtilde (CompBasis.ofBasis b)) p a
    rw [Matrix.sub_apply] at this
    rw [norm_sub_rev]
    exact le_trans this hbound
  rw [hentry, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h1
  have hsq : 1 ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
    exact_mod_cast this
  rw [le_div_iff₀ hpos]
  calc ‖F.rep (b a) i j - (F.dim (F.lab i) : ℂ) * conj (F.rep (bs a) j i) / ((N : ℝ) : ℂ) ^ 2‖ * N
      = N * ‖F.rep (b a) i j - (F.dim (F.lab i) : ℂ) * conj (F.rep (bs a) j i) / (N : ℂ) ^ 2‖ := by ring
    _ ≤ 3 * δ := h1
    _ = 3 * δ * 1 := by ring
    _ ≤ 3 * δ * Real.sqrt (Fintype.card ι : ℝ) := mul_le_mul_of_nonneg_left hsq (by linarith)

end L35

end T34

theorem solution :
    ∃ C : ℝ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (Λ J ι : Type)
      [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
      (F : FourierData A Λ J) (b : Module.Basis ι ℂ A) (bs : ι → A) (δ : ℝ),
      IsRegDual b bs → δ ≤ 1 / 2 → F.IsNice (CompBasis.ofBasis b) δ →
      ∀ (a : ι) (i j : J), F.lab i = F.lab j →
        ‖F.rep (b a) i j -
            (F.dim (F.lab i) : ℂ) * conj (F.rep (bs a) j i) /
              (((CompBasis.ofBasis b).norm (F.E i j) : ℝ) : ℂ) ^ 2‖ ≤
          C * δ * Real.sqrt (Fintype.card ι : ℝ) / (CompBasis.ofBasis b).norm (F.E i j) :=
  T34.lem35
