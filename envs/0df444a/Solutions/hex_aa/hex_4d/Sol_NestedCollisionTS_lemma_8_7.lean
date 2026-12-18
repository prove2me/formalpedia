-- Prove2me | solution 1 for NestedCollisionTS.lemma_8_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:30:51.193053+00:00
-- url     : https://prove2.me/submissions/93e2d9f5-3729-474b-aa82-680239045453

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice
import Theorems.hex_5d.hex_a0.Thm_NestedCollisionTS_lemma_8_6

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Matrix
open scoped ComplexOrder

namespace NestedCollisionTS

section Unit

private lemma invSqrtPow_sq (k : ℕ) : invSqrtPow k * invSqrtPow k = (((2 : ℝ) ^ k)⁻¹ : ℝ) := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

private lemma invSqrtPow_star (k : ℕ) : star (invSqrtPow k) = invSqrtPow k := by
  unfold invSqrtPow; simp [Complex.conj_ofReal]

private lemma sdMat_herm (k : ℕ) : (sdMat k)ᴴ = sdMat k := by
  ext o o'
  rcases o with _ | z <;> rcases o' with _ | w <;>
    simp [sdMat, conjTranspose_apply, invSqrtPow_star, Complex.conj_ofReal, eq_comm]

private lemma sdMat_sq (k : ℕ) : sdMat k * sdMat k = 1 := by
  have hN : ((Fintype.card (Fin (2 ^ k)) : ℝ)) = (2 : ℝ) ^ k := by simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hs := invSqrtPow_sq k
  ext o o'
  rcases o with _ | z <;> rcases o' with _ | w
  · simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, one_apply_eq]
    rw [mul_zero, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  · rw [one_apply_ne (by simp)]
    simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, zero_mul, zero_add]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [mul_comm (((2 : ℝ) ^ k : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, mul_one, sub_self]
  · rw [one_apply_ne (by simp)]
    simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, mul_zero, zero_add]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul, sub_self]
  · simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply]
    rw [hs]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    by_cases hzw : z = w
    · subst hzw; simp only [if_true, one_apply_eq]
      push_cast
      field_simp
      ring
    · rw [if_neg hzw, one_apply_ne (fun h => hzw (Option.some_injective _ h))]
      push_cast
      field_simp
      ring

private lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) :
    (permMat σ)ᴴ * permMat σ = 1 := by
  ext i j
  simp only [mul_apply, conjTranspose_apply, permMat, Matrix.of_apply, one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (fun h' => h (σ.injective h')), if_neg h]

private lemma sum_update {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (d : α → β) (x : α) [inst : ∀ d' : α → β, Decidable (∀ b, b ≠ x → d b = d' b)] (g : (α → β) → ℂ) :
    ∑ d' : α → β, (if ∀ b, b ≠ x → d b = d' b then g d' else 0) = ∑ o : β, g (Function.update d x o) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d' => d' x) (fun o => Function.update d x o) ?_ ?_ ?_ ?_ ?_
  · intro d' _; exact Finset.mem_univ _
  · intro o _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b hb; rw [Function.update_of_ne hb]
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq] at hd'
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb, hd' b hb]
  · intro o _; simp
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    congr 1
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb, hd' b hb]

/-- A block matrix acting on the oracle register, controlled by the working register. -/
private def Blk {Wk Dr : Type} {M l : ℕ} [DecidableEq Wk] (g : Wk → Matrix Dr Dr ℂ) :
    Matrix (Sys8 Wk Dr M l) (Sys8 Wk Dr M l) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.2 = j.2.2.2 then g j.1 i.2.2.1 j.2.2.1 else 0

private lemma sum_blk {Wk Dr : Type} {M l : ℕ} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr]
    (F : Sys8 Wk Dr M l → ℂ) (w : Wk) (r : OutReg M l 1) (s : Tup M l × Fin (2 ^ 1))
    (hF : ∀ k, F k ≠ 0 → k.1 = w ∧ k.2.1 = r ∧ k.2.2.2 = s) :
    ∑ k, F k = ∑ d : Dr, F (w, (r, (d, s))) := by
  have hinj : Function.Injective (fun d : Dr => ((w, (r, (d, s))) : Sys8 Wk Dr M l)) := by
    intro a b hab; simpa using hab
  rw [← Finset.sum_image (fun a _ b _ hab => hinj hab)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := hF k hne
  apply hk
  rw [Finset.mem_image]
  refine ⟨k.2.2.1, Finset.mem_univ _, ?_⟩
  rcases k with ⟨kw, kr, kd, ks⟩
  simp only at h1 h2 h3
  rw [h1, h2, h3]

private lemma Blk_mul {Wk Dr : Type} {M l : ℕ} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr]
    (g h : Wk → Matrix Dr Dr ℂ) :
    (Blk (M := M) (l := l) g) * Blk h = Blk (fun w => g w * h w) := by
  ext i j
  rw [mul_apply, sum_blk _ i.1 i.2.1 i.2.2.2]
  · simp only [Blk, Matrix.of_apply, true_and, and_self, if_true]
    by_cases hc : i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.2 = j.2.2.2
    · simp only [hc, and_self, if_true, mul_apply]
    · simp only [hc, if_false, mul_zero, Finset.sum_const_zero]
  · intro k hk
    simp only [Blk, Matrix.of_apply] at hk
    by_contra hne
    apply hk
    rw [if_neg (fun h => hne ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩), zero_mul]

private lemma Blk_one {Wk Dr : Type} {M l : ℕ} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr] :
    (Blk (M := M) (l := l) (fun _ : Wk => (1 : Matrix Dr Dr ℂ))) = 1 := by
  ext ⟨w, r, d, s⟩ ⟨w', r', d', s'⟩
  simp only [Blk, Matrix.of_apply, one_apply, Prod.mk.injEq]
  by_cases h1 : w = w' <;> by_cases h2 : r = r' <;> by_cases h3 : d = d' <;> by_cases h4 : s = s' <;>
    simp [h1, h2, h3, h4]

private lemma Blk_herm {Wk Dr : Type} {M l : ℕ} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr]
    (g : Wk → Matrix Dr Dr ℂ) : (Blk (M := M) (l := l) g)ᴴ = Blk (fun w => (g w)ᴴ) := by
  ext ⟨w, r, d, s⟩ ⟨w', r', d', s'⟩
  simp only [conjTranspose_apply, Blk, Matrix.of_apply]
  by_cases hc : w = w' ∧ r = r' ∧ s = s'
  · obtain ⟨rfl, rfl, rfl⟩ := hc; simp
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩), star_zero]

private noncomputable def sdAt {M n : ℕ} (x : Fin M) : Matrix (DCmp M n) (DCmp M n) ℂ :=
  fun d d' => if ∀ b, b ≠ x → d b = d' b then sdMat n (d x) (d' x) else 0

private lemma sdAt_herm {M n : ℕ} (x : Fin M) : (sdAt (n := n) x)ᴴ = sdAt x := by
  ext d d'
  simp only [conjTranspose_apply, sdAt]
  have hS := congrFun (congrFun (sdMat_herm n) (d x)) (d' x)
  simp only [conjTranspose_apply] at hS
  by_cases h : ∀ b, b ≠ x → d b = d' b
  · rw [if_pos (fun b hb => (h b hb).symm), if_pos h, hS]
  · rw [if_neg (fun h' => h (fun b hb => (h' b hb).symm)), if_neg h, star_zero]

private lemma sdAt_sq {M n : ℕ} (x : Fin M) : sdAt (n := n) x * sdAt x = 1 := by
  ext d d''
  rw [mul_apply]
  simp only [sdAt, ite_mul, zero_mul]
  refine Eq.trans (sum_update d x (fun d' => sdMat n (d x) (d' x) *
    (if ∀ b, b ≠ x → d' b = d'' b then sdMat n (d' x) (d'' x) else 0))) ?_
  simp only [Function.update_self]
  have hcond : ∀ o : Option (Fin (2 ^ n)), (∀ b, b ≠ x → Function.update d x o b = d'' b) ↔
      (∀ b, b ≠ x → d b = d'' b) := by
    intro o
    constructor
    · intro h b hb; rw [← h b hb, Function.update_of_ne hb]
    · intro h b hb; rw [Function.update_of_ne hb, h b hb]
  simp only [hcond]
  by_cases h : ∀ b, b ≠ x → d b = d'' b
  · have h' : (∀ b, b ≠ x → d b = d'' b) = True := propext ⟨fun _ => trivial, fun _ => h⟩
    simp only [h', if_true]
    have := congrFun (congrFun (sdMat_sq n) (d x)) (d'' x)
    rw [mul_apply] at this
    rw [this]
    by_cases hx : d x = d'' x
    · have hdd : d = d'' := by
        funext b; by_cases hb : b = x
        · subst hb; exact hx
        · exact h b hb
      rw [hdd, one_apply_eq, one_apply_eq]
    · have hdd : d ≠ d'' := fun h' => hx (by rw [h'])
      rw [one_apply_ne hx, one_apply_ne hdd]
  · have h' : (∀ b, b ≠ x → d b = d'' b) = False := propext ⟨fun h2 => h h2, fun h2 => h2.elim⟩
    simp only [h', if_false, mul_zero, Finset.sum_const_zero]
    have hdd : d ≠ d'' := fun h' => h (fun b _ => by rw [h'])
    rw [one_apply_ne hdd]

private noncomputable def sdAll {M n : ℕ} : Matrix (DCmp M n) (DCmp M n) ℂ :=
  fun d d' => ∏ a, sdMat n (d a) (d' a)

private lemma sdAll_herm {M n : ℕ} : (sdAll (M := M) (n := n))ᴴ = sdAll := by
  ext d d'
  simp only [conjTranspose_apply, sdAll, star_prod]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  have hS := congrFun (congrFun (sdMat_herm n) (d a)) (d' a)
  simp only [conjTranspose_apply] at hS
  exact hS

private lemma sdAll_sq {M n : ℕ} : sdAll (M := M) (n := n) * sdAll = 1 := by
  ext d d''
  rw [mul_apply]
  simp only [sdAll]
  simp_rw [← Finset.prod_mul_distrib]
  have e : ∑ x : DCmp M n, ∏ a, sdMat n (d a) (x a) * sdMat n (x a) (d'' a) =
      ∏ a, ∑ o, sdMat n (d a) o * sdMat n o (d'' a) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [e]
  have h1 : ∀ a, ∑ o, sdMat n (d a) o * sdMat n o (d'' a) = if d a = d'' a then 1 else 0 := by
    intro a
    have := congrFun (congrFun (sdMat_sq n) (d a)) (d'' a)
    rw [mul_apply] at this
    rw [this, one_apply]
  simp_rw [h1]
  by_cases hdd : d = d''
  · subst hdd; simp
  · rw [one_apply_ne hdd]
    obtain ⟨a, ha⟩ : ∃ a, d a ≠ d'' a := by
      by_contra hc; push Not at hc; exact hdd (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

private lemma stdDecompPort_eq {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}
    (p : Port Wk (Fin M) (Fin (2 ^ n))) :
    stdDecompPort (l := l) p = Blk (fun w => match p.e w with
      | Sum.inl t => sdAt (n := n) t.1
      | Sum.inr _ => 1) := by
  ext i j
  simp only [stdDecompPort, Blk, Matrix.of_apply]
  rcases h : p.e j.1 with t | z
  · simp only [h, sdAt]
  · simp only [h, one_apply]

private lemma decompressAll_eq {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} :
    decompressAll (Wk := Wk) (M := M) (n := n) (l := l) = Blk (fun _ => sdAll) := by
  ext i j
  simp only [decompressAll, Blk, Matrix.of_apply, sdAll]

private lemma blk_inv_herm {Wk Dr : Type} {M l : ℕ} [Fintype Wk] [DecidableEq Wk] [Fintype Dr] [DecidableEq Dr]
    (g : Wk → Matrix Dr Dr ℂ) (hg : ∀ w, (g w)ᴴ = g w) (hg2 : ∀ w, g w * g w = 1) :
    (Blk (M := M) (l := l) g)ᴴ = Blk g ∧ Blk (M := M) (l := l) g * Blk g = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Blk_herm]; congr 1; funext w; exact hg w
  · rw [Blk_mul]
    have : (fun w => g w * g w) = fun _ => (1 : Matrix Dr Dr ℂ) := funext hg2
    rw [this, Blk_one]

private lemma stdDecompPort_props {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}
    (p : Port Wk (Fin M) (Fin (2 ^ n))) :
    (stdDecompPort (l := l) p)ᴴ = stdDecompPort (l := l) p ∧
      stdDecompPort (l := l) p * stdDecompPort (l := l) p = 1 := by
  rw [stdDecompPort_eq]
  apply blk_inv_herm
  · intro w; rcases p.e w with t | z
    · exact sdAt_herm _
    · exact conjTranspose_one
  · intro w; rcases p.e w with t | z
    · exact sdAt_sq _
    · exact Matrix.one_mul 1

private lemma decompressAll_props {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} :
    (decompressAll (Wk := Wk) (M := M) (n := n) (l := l))ᴴ = decompressAll ∧
      decompressAll (Wk := Wk) (M := M) (n := n) (l := l) * decompressAll = 1 := by
  rw [decompressAll_eq]
  exact blk_inv_herm _ (fun _ => sdAll_herm) (fun _ => sdAll_sq)

private lemma sgn_sq {n : ℕ} (a b : Fin (2 ^ n)) : star (sgn a b) * sgn a b = 1 := by
  unfold sgn
  rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma diag_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℂ) (h : ∀ i, star (φ i) * φ i = 1) :
    (diagonal φ)ᴴ * diagonal φ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  have : (fun i => (star φ) i * φ i) = fun _ => (1 : ℂ) := funext h
  rw [this, diagonal_one]

private lemma cphoPrimePort_unitary {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}
    (p : Port Wk (Fin M) (Fin (2 ^ n))) :
    (cphoPrimePort (l := l) p)ᴴ * cphoPrimePort (l := l) p = 1 := by
  unfold cphoPrimePort
  apply diag_unitary
  intro i
  rcases p.e i.1 with t | z
  · simp only
    rcases i.2.2.1 t.1 with _ | v
    · simp
    · exact sgn_sq _ _
  · simp

private lemma lift_unitary {Wk T : Type} [Fintype Wk] [DecidableEq Wk] [Fintype T] [DecidableEq T]
    (U : Matrix Wk Wk ℂ) (hU : Uᴴ * U = 1) :
    (Matrix.of fun (i j : Wk × T) => if i.2 = j.2 then U i.1 j.1 else 0)ᴴ *
      (Matrix.of fun (i j : Wk × T) => if i.2 = j.2 then U i.1 j.1 else 0) = 1 := by
  ext ⟨w, r⟩ ⟨w', r'⟩
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, Matrix.of_apply]
  have h := congrFun (congrFun hU w) w'
  rw [mul_apply] at h
  simp only [conjTranspose_apply] at h
  by_cases hr : r = r'
  · subst hr
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp only [if_true]
      rw [h, one_apply, one_apply]
      by_cases hw : w = w' <;> simp [hw]
    · intro r2 _ hr2; simp [hr2]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [one_apply_ne (fun h' => hr (Prod.ext_iff.mp h').2)]
    refine Finset.sum_eq_zero (fun w2 _ => Finset.sum_eq_zero (fun r2 _ => ?_))
    by_cases h1 : r2 = r
    · subst h1; simp [Ne.symm hr, hr]
    · simp [h1]

private lemma matCmp_unitary {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} (s : AStep Wk M l n) :
    (s.matCmp)ᴴ * s.matCmp = 1 := by
  cases s with
  | unitary U hU =>
    exact lift_unitary U (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU)
  | qH p =>
    obtain ⟨h1, h2⟩ := stdDecompPort_props (l := l) p
    have h3 := cphoPrimePort_unitary (l := l) p
    simp only [AStep.matCmp, conjTranspose_mul, h1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stdDecompPort p) (stdDecompPort p), h2, Matrix.one_mul,
      ← Matrix.mul_assoc ((cphoPrimePort p)ᴴ), h3, Matrix.one_mul, h2]
  | out p => exact permMat_unitary _

private lemma foldl_unitary {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} (steps : List (AStep Wk M l n))
    (acc : Matrix (Sys8 Wk (DCmp M n) M l) (Sys8 Wk (DCmp M n) M l) ℂ) (hacc : accᴴ * acc = 1) :
    (steps.foldl (fun acc s => s.matCmp * acc) acc)ᴴ * steps.foldl (fun acc s => s.matCmp * acc) acc = 1 := by
  induction steps generalizing acc with
  | nil => simpa using hacc
  | cons s ss ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [conjTranspose_mul]
    calc accᴴ * (s.matCmp)ᴴ * (s.matCmp * acc) = accᴴ * ((s.matCmp)ᴴ * s.matCmp) * acc := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [matCmp_unitary, Matrix.mul_one, hacc]

private lemma opC_unitary {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} (A' : AdvAlg Q M l n) :
    (A'.opC)ᴴ * A'.opC = 1 := by
  unfold AdvAlg.opC
  exact foldl_unitary _ 1 (by simp)

private lemma toStd_inj {M n : ℕ} (D D' : DCmp M n) (H : DStd M n) (h1 : toStd D = some H)
    (h2 : toStd D' = some H) : D = D' := by
  unfold toStd at h1 h2
  split_ifs at h1 h2 with hD hD'
  simp only [Option.some.injEq] at h1 h2
  funext a
  have e1 : D a = some (H a) := by
    rcases hDa : D a with _ | v
    · exact absurd hDa (hD a)
    · rw [← h1]; simp [hDa, dval]
  have e2 : D' a = some (H a) := by
    rcases hDa : D' a with _ | v
    · exact absurd hDa (hD' a)
    · rw [← h2]; simp [hDa, dval]
  rw [e1, e2]

private lemma liftCmp_diag {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}
    {dd : DecidableEq (Sys8 Wk (DStd M n) M l)} (χ : Sys8 Wk (DStd M n) M l → ℂ) :
    liftCmp (@diagonal _ ℂ dd _ χ) = diagonal (fun i : Sys8 Wk (DCmp M n) M l => match toStd i.2.2.1 with
      | some H => χ (i.1, (i.2.1, (H, i.2.2.2)))
      | none => 0) := by
  ext i j
  simp only [liftCmp, Matrix.of_apply, diagonal_apply]
  rcases hi : toStd i.2.2.1 with _ | Hi <;> rcases hj : toStd j.2.2.1 with _ | Hj
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j
    · subst hij; rw [hi] at hj; exact absurd hj (by simp)
    · simp [hij]
  · by_cases hij : i = j
    · subst hij; rw [hi] at hj; exact absurd hj (by simp)
    · simp [hij]
  · simp only
    by_cases hij : i = j
    · subst hij; rw [hi] at hj; simp only [Option.some.injEq] at hj; subst hj; simp
    · rw [if_neg hij, if_neg]
      intro heq
      apply hij
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3, h4⟩ := heq
      subst h3
      have hD := toStd_inj _ _ _ hi hj
      rcases i with ⟨iw, ir, id, is⟩
      rcases j with ⟨jw, jr, jd, js⟩
      simp only at h1 h2 h4 hD
      rw [h1, h2, hD, h4]

private lemma diag01_props {ι : Type*} [Fintype ι] {dI : DecidableEq ι} (lam : ι → ℂ)
    (h : ∀ i, lam i = 0 ∨ lam i = 1) : (diagonal lam)ᴴ = diagonal lam ∧ diagonal lam * diagonal lam = diagonal lam := by
  refine ⟨?_, ?_⟩
  · rw [diagonal_conjTranspose]; congr 1; funext i; rcases h i with hh | hh <;> simp [Pi.star_apply, hh]
  · rw [diagonal_mul_diagonal]; congr 1; funext i; rcases h i with hh | hh <;> simp [hh]

private lemma piAcc_lift_props {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} (K : ℕ) :
    (liftCmp (piAcc (Wk := Wk) (M := M) (n := n) (l := l) K))ᴴ = liftCmp (piAcc K) ∧
      liftCmp (piAcc (Wk := Wk) (M := M) (n := n) (l := l) K) * liftCmp (piAcc K) = liftCmp (piAcc K) := by
  unfold piAcc
  rw [liftCmp_diag]
  apply diag01_props
  intro i
  rcases toStd i.2.2.1 with _ | H
  · simp
  · simp only
    split_ifs <;> simp

private lemma primed_props {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}
    (L : Matrix (Sys8 Wk (DStd M n) M l) (Sys8 Wk (DStd M n) M l) ℂ)
    (hL : (liftCmp L)ᴴ = liftCmp L ∧ liftCmp L * liftCmp L = liftCmp L) :
    (primed L)ᴴ = primed L ∧ primed L * primed L = primed L := by
  obtain ⟨hD1, hD2⟩ := decompressAll_props (Wk := Wk) (M := M) (n := n) (l := l)
  unfold primed
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hL.1, Matrix.mul_assoc]
  · rw [hD1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc decompressAll decompressAll, hD2, Matrix.one_mul, ← Matrix.mul_assoc (liftCmp L) (liftCmp L),
      hL.2]

private lemma piStructure_props {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} (kk : ℕ → ℕ) :
    (piStructure (Wk := Wk) (M := M) (n := n) (l := l) kk)ᴴ = piStructure kk ∧
      piStructure (Wk := Wk) (M := M) (n := n) (l := l) kk * piStructure kk = piStructure kk := by
  unfold piStructure
  apply diag01_props
  intro i
  split_ifs <;> simp

private lemma rhoCmp_psd {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n) :
    (rhoCmp A').PosSemidef := by
  have hdiag : rhoCmp A' = diagonal (fun i => rhoCmp A' i i) := by
    ext i j
    rw [diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      unfold rhoCmp
      rw [Matrix.of_apply, if_neg]
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      apply hij
      rcases i with ⟨⟨iq, ia⟩, ir, id, is, ib⟩
      rcases j with ⟨⟨jq, ja⟩, jr, jd, js, jb⟩
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      have er : ir = jr := by funext t; exact Fin.ext (by rw [h4 t, h5 t])
      have ed : id = jd := by funext a; rw [h6 a, h7 a]
      have eb : ib = jb := Fin.ext (by rw [h10, h11])
      rw [h1, h2, h3, er, ed, h8, h9, eb]
  rw [hdiag, posSemidef_diagonal_iff]
  intro i
  unfold rhoCmp
  rw [Matrix.of_apply]
  split_ifs
  · exact_mod_cast (inv_nonneg.mpr (Nat.cast_nonneg _) : (0 : ℝ) ≤ ((Fintype.card Q : ℝ))⁻¹)
  · exact le_rfl

end Unit

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def Tt (U B1 B2 X : Matrix ι ι ℂ) : ℝ :=
  (trace (B2 * (U * (B1 * X * B1ᴴ) * Uᴴ) * B2ᴴ)).re

private noncomputable def Ssum (U Pi X : Matrix ι ι ℂ) : ℝ :=
  Tt U Pi Pi X + Tt U Pi (1 - Pi) X + Tt U (1 - Pi) Pi X + Tt U (1 - Pi) (1 - Pi) X

private lemma tp_proj (Pi X : Matrix ι ι ℂ) (h1 : Piᴴ = Pi) (h2 : Pi * Pi = Pi) :
    (trace (Pi * X * Piᴴ)).re + (trace ((1 - Pi) * X * (1 - Pi)ᴴ)).re = (trace X).re := by
  have hc : (1 - Pi)ᴴ = 1 - Pi := by rw [conjTranspose_sub, conjTranspose_one, h1]
  have hc2 : (1 - Pi) * (1 - Pi) = 1 - Pi := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, h2]; abel
  rw [h1, hc, Matrix.trace_mul_cycle, h2, Matrix.trace_mul_cycle (1 - Pi), hc2, ← Complex.add_re, ← trace_add,
    ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

private lemma tp_unit (U X : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : (trace (U * X * Uᴴ)).re = (trace X).re := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

private lemma psd_conj (K X : Matrix ι ι ℂ) (hX : X.PosSemidef) : (K * X * Kᴴ).PosSemidef := by
  have := hX.conjTranspose_mul_mul_same Kᴴ
  rwa [conjTranspose_conjTranspose] at this

private lemma re_tr_nonneg (X : Matrix ι ι ℂ) (hX : X.PosSemidef) : 0 ≤ (trace X).re :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

private lemma Tt_eq (U B1 B2 X : Matrix ι ι ℂ) :
    Tt U B1 B2 X = (trace ((B2 * U * B1) * X * (B2 * U * B1)ᴴ)).re := by
  unfold Tt
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private lemma Tt_nonneg (U B1 B2 X : Matrix ι ι ℂ) (hX : X.PosSemidef) : 0 ≤ Tt U B1 B2 X := by
  rw [Tt_eq]; exact re_tr_nonneg _ (psd_conj _ _ hX)

private lemma Tt_split (U Pi B1 X : Matrix ι ι ℂ) (h1 : Piᴴ = Pi) (h2 : Pi * Pi = Pi) (hU : Uᴴ * U = 1) :
    Tt U B1 Pi X + Tt U B1 (1 - Pi) X = (trace (B1 * X * B1ᴴ)).re := by
  unfold Tt
  rw [tp_proj Pi _ h1 h2, tp_unit U _ hU]

private lemma Ssum_eq (U Pi X : Matrix ι ι ℂ) (h1 : Piᴴ = Pi) (h2 : Pi * Pi = Pi) (hU : Uᴴ * U = 1) :
    Ssum U Pi X = (trace X).re := by
  unfold Ssum
  have e1 := Tt_split U Pi Pi X h1 h2 hU
  have e2 := Tt_split U Pi (1 - Pi) X h1 h2 hU
  have e3 := tp_proj Pi X h1 h2
  linarith

private lemma Tt_ineq (U B1 B2 G σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    Tt U B1 B2 σ ≤ 2 * Tt U B1 B2 (G * σ * Gᴴ) + 2 * Tt U B1 B2 ((1 - G) * σ * (1 - G)ᴴ) := by
  rw [Tt_eq, Tt_eq, Tt_eq]
  set K := B2 * U * B1
  have hpsd := psd_conj (K * (G - (1 - G))) σ hσ
  have h0 := re_tr_nonneg _ hpsd
  have key : K * σ * Kᴴ + K * (G - (1 - G)) * σ * (K * (G - (1 - G)))ᴴ =
      (2 : ℂ) • (K * (G * σ * Gᴴ) * Kᴴ) + (2 : ℂ) • (K * ((1 - G) * σ * (1 - G)ᴴ) * Kᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, two_smul]
    abel
  have := congrArg (fun Z => (trace Z).re) key
  simp only [trace_add, Complex.add_re, trace_smul, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at this
  linarith

end Trace

section Expand

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P G Pi U ρ : Matrix ι ι ℂ)

private lemma cmp_PP :
    exptGo [.predicatePassed] [meas P .predicatePassed .predicateFailed, meas Pi .accept0 .rejected0,
      [⟨U, none⟩], meas Pi .accept1 .rejected1] ρ [] = Ssum U Pi (P * ρ * Pᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Ssum, Tt]; ring

private lemma cmp_A0 :
    exptGo [.predicatePassed, .accept0] [meas P .predicatePassed .predicateFailed, meas Pi .accept0 .rejected0,
      [⟨U, none⟩], meas Pi .accept1 .rejected1] ρ [] =
      Tt U Pi Pi (P * ρ * Pᴴ) + Tt U Pi (1 - Pi) (P * ρ * Pᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Tt]

private lemma cmp_A1 :
    exptGo [.predicatePassed, .accept1] [meas P .predicatePassed .predicateFailed, meas Pi .accept0 .rejected0,
      [⟨U, none⟩], meas Pi .accept1 .rejected1] ρ [] =
      Tt U Pi Pi (P * ρ * Pᴴ) + Tt U (1 - Pi) Pi (P * ρ * Pᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Tt]

private lemma str_PP :
    exptGo [.predicatePassed] [meas P .predicatePassed .predicateFailed, meas G .goodStructure .badStructure,
      meas Pi .accept0 .rejected0, [⟨U, none⟩], meas Pi .accept1 .rejected1] ρ [] =
      Ssum U Pi (G * (P * ρ * Pᴴ) * Gᴴ) + Ssum U Pi ((1 - G) * (P * ρ * Pᴴ) * (1 - G)ᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Ssum, Tt]; ring

private lemma str_G :
    exptGo [.predicatePassed, .goodStructure] [meas P .predicatePassed .predicateFailed,
      meas G .goodStructure .badStructure, meas Pi .accept0 .rejected0, [⟨U, none⟩],
      meas Pi .accept1 .rejected1] ρ [] = Ssum U Pi (G * (P * ρ * Pᴴ) * Gᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Ssum, Tt]; ring

private lemma str_GA0 :
    exptGo [.predicatePassed, .goodStructure, .accept0] [meas P .predicatePassed .predicateFailed,
      meas G .goodStructure .badStructure, meas Pi .accept0 .rejected0, [⟨U, none⟩],
      meas Pi .accept1 .rejected1] ρ [] =
      Tt U Pi Pi (G * (P * ρ * Pᴴ) * Gᴴ) + Tt U Pi (1 - Pi) (G * (P * ρ * Pᴴ) * Gᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Tt]

private lemma str_GA1 :
    exptGo [.predicatePassed, .goodStructure, .accept1] [meas P .predicatePassed .predicateFailed,
      meas G .goodStructure .badStructure, meas Pi .accept0 .rejected0, [⟨U, none⟩],
      meas Pi .accept1 .rejected1] ρ [] =
      Tt U Pi Pi (G * (P * ρ * Pᴴ) * Gᴴ) + Tt U (1 - Pi) Pi (G * (P * ρ * Pᴴ) * Gᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Tt]

private lemma str_Bad :
    exptGo [.predicatePassed, .badStructure] [meas P .predicatePassed .predicateFailed,
      meas G .goodStructure .badStructure, meas Pi .accept0 .rejected0, [⟨U, none⟩],
      meas Pi .accept1 .rejected1] ρ [] = Ssum U Pi ((1 - G) * (P * ρ * Pᴴ) * (1 - G)ᴴ) := by
  simp only [exptGo, meas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) only [if_true, if_false, add_zero, zero_add]
  simp only [Ssum, Tt]; ring

end Expand

private lemma final_ineq (C0 C1 X0 X1 g b : ℝ) (hg : 0 ≤ g) (hb : 0 ≤ b) (hX0 : 0 ≤ X0) (hX1 : 0 ≤ X1)
    (hX0g : X0 ≤ g) (hX1g : X1 ≤ g) (hC0 : C0 ≤ 2 * X0 + 2 * b) (hC1 : C1 ≤ 2 * X1 + 2 * b) :
    C0 / (g + b) + C1 / (g + b) ≤ 2 * (X0 / g) + 2 * (X1 / g) + 4 * (b / (g + b)) := by
  have hX0' : 0 ≤ X0 / g := div_nonneg hX0 hg
  have hX1' : 0 ≤ X1 / g := div_nonneg hX1 hg
  rcases (add_nonneg hg hb).lt_or_eq with hs | hs
  · rw [← add_div, div_le_iff₀ hs]
    rcases hg.lt_or_eq with hg' | hg'
    · have e1 : X0 ≤ X0 / g * (g + b) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hg']; nlinarith
      have e2 : X1 ≤ X1 / g * (g + b) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hg']; nlinarith
      have e3 : 4 * (b / (g + b)) * (g + b) = 4 * b := by field_simp
      nlinarith
    · have h0 : X0 = 0 := le_antisymm (hg' ▸ hX0g) hX0
      have h1 : X1 = 0 := le_antisymm (hg' ▸ hX1g) hX1
      subst h0 h1
      have e3 : 4 * (b / (g + b)) * (g + b) = 4 * b := by field_simp
      simp only [zero_div, mul_zero, zero_add, add_mul, zero_mul]
      linarith
  · rw [← hs, div_zero, div_zero, add_zero, div_zero, mul_zero, add_zero]
    positivity

end NestedCollisionTS

open NestedCollisionTS in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (k K : ℕ) (kk : ℕ → ℕ) (hkk : ∀ i ∈ Finset.Icc 1 l, kk i < K) :
    exptStandard A' (piAlter A' yH k) K [.predicatePassed, .accept0] /
          exptStandard A' (piAlter A' yH k) K [.predicatePassed] +
        exptStandard A' (piAlter A' yH k) K [.predicatePassed, .accept1] /
          exptStandard A' (piAlter A' yH k) K [.predicatePassed] ≤
      2 * (exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept0] /
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure]) +
        2 * (exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept1] /
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure]) +
        4 * (exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .badStructure] /
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed]) := by
  rw [lemma_8_6 A' (piAlter A' yH k) K [.predicatePassed, .accept0],
    lemma_8_6 A' (piAlter A' yH k) K [.predicatePassed],
    lemma_8_6 A' (piAlter A' yH k) K [.predicatePassed, .accept1]]
  unfold exptCompressed exptStructured exptProb
  rw [cmp_A0, cmp_PP, cmp_A1, str_GA0, str_G, str_GA1, str_Bad, str_PP]
  set σ := primed (piAlter A' yH k) * rhoCmp A' * (primed (piAlter A' yH k))ᴴ with hσdef
  set G := piStructure (Wk := Q × A'.A) (M := M) (n := n) (l := l) kk with hG
  set Pi := primed (Wk := Q × A'.A) (M := M) (n := n) (l := l) (piAcc K) with hPi
  set U := A'.opC with hU
  have hσ : σ.PosSemidef := psd_conj _ _ (rhoCmp_psd A')
  obtain ⟨hG1, hG2⟩ := piStructure_props (Wk := Q × A'.A) (M := M) (n := n) (l := l) kk
  obtain ⟨hPi1, hPi2⟩ := primed_props (Wk := Q × A'.A) (M := M) (n := n) (l := l) (piAcc K) (piAcc_lift_props K)
  have hUu : Uᴴ * U = 1 := opC_unitary A'
  set Y := (1 - G) * σ * (1 - G)ᴴ with hY
  set Z := G * σ * Gᴴ with hZ
  have hYpsd : Y.PosSemidef := psd_conj _ _ hσ
  have hZpsd : Z.PosSemidef := psd_conj _ _ hσ
  have hsσ : Ssum U Pi σ = (trace Z).re + (trace Y).re := by
    rw [Ssum_eq U Pi σ hPi1 hPi2 hUu, hZ, hY, tp_proj G σ hG1 hG2]
  have hsZ : Ssum U Pi Z = (trace Z).re := Ssum_eq U Pi Z hPi1 hPi2 hUu
  have hsY : Ssum U Pi Y = (trace Y).re := Ssum_eq U Pi Y hPi1 hPi2 hUu
  rw [hsσ, hsZ, hsY]
  have n1 := Tt_nonneg U Pi Pi Z hZpsd
  have n2 := Tt_nonneg U Pi (1 - Pi) Z hZpsd
  have n3 := Tt_nonneg U (1 - Pi) Pi Z hZpsd
  have n4 := Tt_nonneg U (1 - Pi) (1 - Pi) Z hZpsd
  have m1 := Tt_nonneg U Pi Pi Y hYpsd
  have m2 := Tt_nonneg U Pi (1 - Pi) Y hYpsd
  have m3 := Tt_nonneg U (1 - Pi) Pi Y hYpsd
  have m4 := Tt_nonneg U (1 - Pi) (1 - Pi) Y hYpsd
  have i1 := Tt_ineq U Pi Pi G σ hσ
  have i2 := Tt_ineq U Pi (1 - Pi) G σ hσ
  have i3 := Tt_ineq U (1 - Pi) Pi G σ hσ
  have hZs : Ssum U Pi Z = Tt U Pi Pi Z + Tt U Pi (1 - Pi) Z + Tt U (1 - Pi) Pi Z + Tt U (1 - Pi) (1 - Pi) Z := rfl
  have hYs : Ssum U Pi Y = Tt U Pi Pi Y + Tt U Pi (1 - Pi) Y + Tt U (1 - Pi) Pi Y + Tt U (1 - Pi) (1 - Pi) Y := rfl
  apply final_ineq
  · exact re_tr_nonneg _ hZpsd
  · exact re_tr_nonneg _ hYpsd
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

