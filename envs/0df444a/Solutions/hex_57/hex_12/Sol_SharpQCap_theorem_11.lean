-- Prove2me | solution 1 for SharpQCap.theorem_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:59:58.384681+00:00
-- url     : https://prove2.me/submissions/8f708e5c-5a36-4c7d-bb5d-885d3a27d891
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples
import Theorems.hex_d9.hex_ef.Thm_SharpQCap_theorem_4
import Theorems.hex_fa.hex_1b.Thm_SharpQCap_eq_58
import Theorems.hex_3f.hex_63.Thm_SharpQCap_eq_53
import Theorems.hex_99.hex_d2.Thm_SharpQCap_eq_56
import Theorems.hex_34.hex_07.Thm_SharpQCap_eq_14
import Theorems.hex_be.hex_ee.Thm_SharpQCap_proposition_7

open Matrix Filter
open scoped Kronecker

namespace SharpQCap
namespace T11R
open WildeQIT

/-! ### Entries of `N(|x⟩⟨x'|)` and `N^c(|x⟩⟨x'|)` -/

section Entries

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma rev3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

lemma apply_entry (N : QChannel A' B) (X : Matrix A' A' ℂ) (y y' : B) :
    N.apply X y y' = ∑ x, ∑ x', (∑ i, N.K i y x * star (N.K i y' x')) * X x x' := by
  simp only [QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul]
  rw [rev3]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
    Finset.sum_congr rfl (fun i _ => ?_)))
  ring

lemma apply_single (N : QChannel A' B) (x x' : A') (y y' : B) :
    N.apply (Matrix.single x x' 1) y y' = ∑ i, N.K i y x * star (N.K i y' x') := by
  rw [apply_entry]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Matrix.single_apply, Ne.symm hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.single_apply, Ne.symm ha]
  · simp

lemma compl_entry (N : QChannel A' B) (X : Matrix A' A' ℂ) (e e' : N.ι) :
    compl N X e e' = ∑ x, ∑ x', (∑ m, N.K e m x * star (N.K e' m x')) * X x x' := by
  simp only [compl, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]
  rw [rev3]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
    Finset.sum_congr rfl (fun i _ => ?_)))
  ring

lemma compl_single (N : QChannel A' B) (x x' : A') (e e' : N.ι) :
    compl N (Matrix.single x x' 1) e e' = ∑ m, N.K e m x * star (N.K e' m x') := by
  rw [compl_entry]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Matrix.single_apply, Ne.symm hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.single_apply, Ne.symm ha]
  · simp

lemma apply_smul_add (N : QChannel A' B) (a b : ℂ) (X Y : Matrix A' A' ℂ) :
    N.apply (a • X + b • Y) = a • N.apply X + b • N.apply Y := by
  simp only [QChannel.apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, Finset.smul_sum]

lemma entry_smul_add (N : QChannel A' B) (a b : ℂ) (X Y : Matrix A' A' ℂ) (y y' : B) :
    N.apply (a • X + b • Y) y y' = a * N.apply X y y' + b * N.apply Y y y' := by
  rw [apply_smul_add]
  simp [Matrix.add_apply, Matrix.smul_apply]

lemma re_apply_single_self_nonneg (N : QChannel A' B) (x : A') (y : B) :
    0 ≤ (N.apply (Matrix.single x x 1) y y).re := by
  rw [apply_single, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.star_def, Complex.mul_conj]
  simp only [Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end Entries

/-! ### Entries of the Kraus operators of `Ω[η]` -/

section Omega

variable {d : ℕ} {η : ℝ}

lemma K0_apply (i j : Fin d) : omegaKraus d η 0 i j =
    if i = j then (if i.val = 1 then (Real.sqrt (1 - η) : ℂ) else 1) else 0 := by
  simp [omegaKraus]

lemma K1_apply (i j : Fin d) : omegaKraus d η 1 i j =
    if i.val = 0 ∧ j.val = 1 then (Real.sqrt η : ℂ) else 0 := by
  simp [omegaKraus]

lemma K0_col (k : Fin d) (hk : k.val ≠ 1) (i : Fin d) :
    omegaKraus d η 0 i k = if i = k then 1 else 0 := by
  rw [K0_apply]
  by_cases h : i = k
  · subst h
    simp [hk]
  · simp [h]

lemma K1_col (k : Fin d) (hk : k.val ≠ 1) (i : Fin d) : omegaKraus d η 1 i k = 0 := by
  rw [K1_apply]
  simp [hk]

end Omega

section NonDeg

variable (d : ℕ)

lemma compl_omega_single (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (k : Fin d) (hk : k.val ≠ 1)
    (e e' : Fin 2) :
    compl (omega d η h0 h1) (Matrix.single k k 1) e e' = if e = 0 ∧ e' = 0 then 1 else 0 := by
  rw [compl_single (omega d η h0 h1) k k e e']
  show ∑ m, omegaKraus d η e m k * star (omegaKraus d η e' m k) = _
  fin_cases e <;> fin_cases e' <;>
    simp [K0_col k hk, K1_col k hk, Finset.sum_ite_eq']

/-- `Ω[η]` is never antidegradable (`d ≥ 3`): on the noiseless span of `|0⟩, |2⟩` the
complementary output is constant while the output is not. -/
theorem not_antidegradable (hd : 3 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ¬ IsAntidegradable (omega d η h0 h1) := by
  rintro ⟨A, hA⟩
  have hi0 : (⟨0, by omega⟩ : Fin d).val ≠ 1 := by simp
  have hi2 : (⟨2, by omega⟩ : Fin d).val ≠ 1 := by simp
  have hc : compl (omega d η h0 h1) (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) =
      compl (omega d η h0 h1) (Matrix.single ⟨2, by omega⟩ ⟨2, by omega⟩ 1) := by
    ext e e'
    exact (compl_omega_single d η h0 h1 _ hi0 e e').trans
      (compl_omega_single d η h0 h1 _ hi2 e e').symm
  have heq : (omega d η h0 h1).apply (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) =
      (omega d η h0 h1).apply (Matrix.single ⟨2, by omega⟩ ⟨2, by omega⟩ 1) := by
    rw [hA, hA, hc]
  have e1 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [apply_single, apply_single] at e1
  change ∑ i : Fin 2, omegaKraus d η i ⟨0, by omega⟩ ⟨0, by omega⟩ *
        star (omegaKraus d η i ⟨0, by omega⟩ ⟨0, by omega⟩) =
      ∑ i : Fin 2, omegaKraus d η i ⟨0, by omega⟩ ⟨2, by omega⟩ *
        star (omegaKraus d η i ⟨0, by omega⟩ ⟨2, by omega⟩) at e1
  rw [Fin.sum_univ_two, Fin.sum_univ_two, K0_col _ hi0, K0_col _ hi2, K1_col _ hi0,
    K1_col _ hi2] at e1
  simp [Fin.ext_iff] at e1

lemma K0_col1 {η : ℝ} (i1 : Fin d) (h : i1.val = 1) (y : Fin d) :
    omegaKraus d η 0 y i1 = if y = i1 then (Real.sqrt (1 - η) : ℂ) else 0 := by
  rw [K0_apply]
  by_cases hy : y = i1
  · subst hy
    simp [h]
  · simp [hy]

lemma K1_col1 {η : ℝ} (i1 : Fin d) (h : i1.val = 1) (y : Fin d) :
    omegaKraus d η 1 y i1 = if y.val = 0 then (Real.sqrt η : ℂ) else 0 := by
  rw [K1_apply]
  simp [h]

lemma omega_apply_E11 (hd : 3 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (omega d η h0 h1).apply (Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1) =
      (((1 - η : ℝ)) : ℂ) • Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 +
        (η : ℂ) • Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 := by
  ext y y'
  rw [apply_single]
  change ∑ i : Fin 2, omegaKraus d η i y ⟨1, by omega⟩ *
      star (omegaKraus d η i y' ⟨1, by omega⟩) = _
  rw [Fin.sum_univ_two, K0_col1 d _ rfl, K0_col1 d _ rfl, K1_col1 d _ rfl, K1_col1 d _ rfl]
  have hs1 : (Real.sqrt (1 - η) : ℂ) * star (Real.sqrt (1 - η) : ℂ) = ((1 - η : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, cSqrt_mul_self (by linarith)]
  have hs2 : (Real.sqrt η : ℂ) * star (Real.sqrt η : ℂ) = (η : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, cSqrt_mul_self h0]
  have hs1' : (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ) = 1 - (η : ℂ) := by
    rw [cSqrt_mul_self (by linarith)]
    push_cast
    ring
  have hs2' : (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) = (η : ℂ) := cSqrt_mul_self h0
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hy : y = ⟨1, by omega⟩ <;> by_cases hy' : y' = ⟨1, by omega⟩
  · subst hy; subst hy'
    simp [hs1, hs1']
  · subst hy
    have : ¬ ((⟨1, by omega⟩ : Fin d) = y') := fun h => hy' h.symm
    by_cases h0' : y'.val = 0
    · have : (⟨0, by omega⟩ : Fin d) = y' := Fin.ext h0'.symm
      simp [*]
    · have : (⟨0, by omega⟩ : Fin d) ≠ y' := fun h => h0' (by rw [← h])
      simp [*]
  · subst hy'
    have : ¬ ((⟨1, by omega⟩ : Fin d) = y) := fun h => hy h.symm
    by_cases h0' : y.val = 0
    · have : (⟨0, by omega⟩ : Fin d) = y := Fin.ext h0'.symm
      simp [*]
    · have : (⟨0, by omega⟩ : Fin d) ≠ y := fun h => h0' (by rw [← h])
      simp [*]
  · have e1 : ¬ ((⟨1, by omega⟩ : Fin d) = y) := fun h => hy h.symm
    have e2 : ¬ ((⟨1, by omega⟩ : Fin d) = y') := fun h => hy' h.symm
    by_cases ha : y.val = 0 <;> by_cases hb : y'.val = 0
    · have e3 : (⟨0, by omega⟩ : Fin d) = y := Fin.ext ha.symm
      have e4 : (⟨0, by omega⟩ : Fin d) = y' := Fin.ext hb.symm
      simp [e1, e2, e3, e4, ha, hb, hs2, hs2', hy, hy']
      exact fun h => absurd (e3.symm.trans e4) h
    · have e3 : (⟨0, by omega⟩ : Fin d) = y := Fin.ext ha.symm
      have e4 : (⟨0, by omega⟩ : Fin d) ≠ y' := fun h => hb (by rw [← h])
      simp [e1, e2, e3, e4, ha, hb, hy, hy']
      exact fun h => absurd (e3.trans h) e4
    · have e3 : (⟨0, by omega⟩ : Fin d) ≠ y := fun h => ha (by rw [← h])
      simp [e1, e2, e3, ha, hb, hy, hy']
    · have e3 : (⟨0, by omega⟩ : Fin d) ≠ y := fun h => ha (by rw [← h])
      simp [e1, e2, e3, ha, hb, hy, hy']

lemma omega_apply_E00 (hd : 3 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (omega d η h0 h1).apply (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) =
      Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 := by
  ext y y'
  rw [apply_single]
  change ∑ i : Fin 2, omegaKraus d η i y ⟨0, by omega⟩ *
      star (omegaKraus d η i y' ⟨0, by omega⟩) = _
  have hk : (⟨0, by omega⟩ : Fin d).val ≠ 1 := by simp
  rw [Fin.sum_univ_two, K0_col _ hk, K0_col _ hk, K1_col _ hk, K1_col _ hk]
  simp only [Matrix.single_apply]
  by_cases hy : y = ⟨0, by omega⟩ <;> by_cases hy' : y' = ⟨0, by omega⟩
  · subst hy; subst hy'; simp
  · have : ¬ ((⟨0, by omega⟩ : Fin d) = y') := fun h => hy' h.symm
    simp [hy, hy', this]
  · have : ¬ ((⟨0, by omega⟩ : Fin d) = y) := fun h => hy h.symm
    simp [hy, hy', this]
  · have : ¬ ((⟨0, by omega⟩ : Fin d) = y) := fun h => hy h.symm
    simp [hy, hy', this]

lemma compl_E11_00 (hd : 3 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    compl (omega d η h0 h1) (Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1) (0 : Fin 2) (0 : Fin 2)
      = ((1 - η : ℝ) : ℂ) := by
  rw [compl_single (omega d η h0 h1) _ _ (0 : Fin 2) (0 : Fin 2)]
  change ∑ m, omegaKraus d η 0 m ⟨1, by omega⟩ * star (omegaKraus d η 0 m ⟨1, by omega⟩) = _
  simp only [K0_col1 d ⟨1, by omega⟩ rfl]
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · simp only [if_true]
    rw [Complex.star_def, Complex.conj_ofReal, cSqrt_mul_self (by linarith)]
  · intro b _ hb
    simp [hb]
  · simp

/-- `Ω[η]` is not degradable for `η > 1/2`: a degrading map would send `|1⟩⟨1|` to an
operator with negative `⟨0|·|0⟩` entry. -/
theorem not_degradable (hd : 3 ≤ d) (η : ℝ) (h0 : 1 / 2 < η) (h1 : η ≤ 1) :
    ¬ IsDegradable (omega d η (by linarith) h1) := by
  rintro ⟨D, hD⟩
  have hη0 : (0 : ℝ) ≤ η := by linarith
  let D' : QChannel (Fin d) (Fin 2) := ⟨D.ι, D.K, D.complete⟩
  have key : ∀ X : Matrix (Fin d) (Fin d) ℂ, ∀ e e' : Fin 2,
      compl (omega d η hη0 h1) X e e' = D'.apply ((omega d η hη0 h1).apply X) e e' :=
    fun X e e' => congrFun (congrFun (hD X) e) e'
  have hD1 := key (Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1) 0 0
  have hD0 := key (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) 0 0
  rw [compl_E11_00 d hd η hη0 h1, omega_apply_E11 d hd η hη0 h1, entry_smul_add] at hD1
  rw [compl_omega_single d η hη0 h1 _ (by simp) (0 : Fin 2) (0 : Fin 2),
    omega_apply_E00 d hd η hη0 h1] at hD0
  simp only [if_true, and_self] at hD0
  rw [← hD0] at hD1
  have hpos := re_apply_single_self_nonneg D' ⟨1, by omega⟩ (0 : Fin 2)
  have hre := congrArg Complex.re hD1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_one, Complex.one_re, Complex.one_im, mul_zero] at hre
  have hq : 0 ≤ 1 - η := by linarith
  nlinarith [mul_nonneg hq hpos]

end NonDeg

/-! ### Codes on the noiseless subspace `span{|0⟩, |2⟩, …, |d-1⟩}` -/

section Codes

variable (d : ℕ)

/-- The embedding `Fin (d-1) → Fin d` skipping the damped level `|1⟩`. -/
def emb (k : Fin (d - 1)) : Fin d :=
  ⟨if k.val = 0 then 0 else k.val + 1, by have := k.isLt; split_ifs <;> omega⟩

lemma emb_ne_one (k : Fin (d - 1)) : (emb d k).val ≠ 1 := by
  simp only [emb]
  split_ifs <;> omega

lemma emb_injective : Function.Injective (emb d) := by
  intro k k' h
  simp only [emb, Fin.mk.injEq] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The encoding of `Fin ((d-1)^n)` into `n` channel inputs. -/
def phi (n : ℕ) (s : Fin ((d - 1) ^ n)) : Fin n → Fin d :=
  fun j => emb d (finFunctionFinEquiv.symm s j)

lemma phi_injective (n : ℕ) : Function.Injective (phi d n) := by
  intro s s' h
  apply finFunctionFinEquiv.symm.injective
  funext j
  exact emb_injective d (congrFun h j)

/-- The isometry `V : ℂ^{(d-1)^n} → (ℂ^d)^{⊗n}`. -/
def Vmat (n : ℕ) : Matrix (Fin n → Fin d) (Fin ((d - 1) ^ n)) ℂ :=
  Matrix.of fun a s => if a = phi d n s then 1 else 0

lemma Vmat_iso (n : ℕ) : (Vmat d n)ᴴ * Vmat d n = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, conjTranspose_apply, Vmat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : s = s'
  · subst h
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a = phi d n s
    · have : a ≠ phi d n s' := fun h' => h (phi_injective d n (ha.symm.trans h'))
      rw [if_pos ha, if_neg this]
      simp
    · simp [ha]

/-- The encoder. -/
def encCh (n : ℕ) : QChannel (Fin ((d - 1) ^ n)) (Fin n → Fin d) where
  ι := Unit
  K _ := Vmat d n
  complete := by simp [Vmat_iso]

variable {d}

/-- Junk Kraus operators of the decoder: `|s₀⟩⟨a|` for `a` outside the code space. -/
def junk {n : ℕ} (s0 : Fin ((d - 1) ^ n)) (a : Fin n → Fin d) :
    Matrix (Fin ((d - 1) ^ n)) (Fin n → Fin d) ℂ :=
  Matrix.of fun s b => if s = s0 ∧ b = a ∧ (∀ s', phi d n s' ≠ a) then 1 else 0

lemma junk_V {n : ℕ} (s0 : Fin ((d - 1) ^ n)) (a : Fin n → Fin d) :
    junk s0 a * Vmat d n = 0 := by
  ext s s'
  simp only [Matrix.mul_apply, junk, Vmat, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : s = s0 ∧ b = a ∧ (∀ s'', phi d n s'' ≠ a)
  · obtain ⟨-, hb, hall⟩ := h
    subst hb
    have : b ≠ phi d n s' := fun h' => hall s' h'.symm
    simp [this]
  · simp [h]

lemma VVh_apply {n : ℕ} (b b' : Fin n → Fin d) :
    (Vmat d n * (Vmat d n)ᴴ) b b' = if b = b' ∧ (∃ s, phi d n s = b) then 1 else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Vmat, Matrix.of_apply]
  by_cases hr : ∃ s, phi d n s = b
  · obtain ⟨s, hs⟩ := hr
    rw [Finset.sum_eq_single s]
    · by_cases hbb : b = b'
      · subst hbb
        simp only [hs, if_true, true_and]
        simp
        exact ⟨s, hs⟩
      · have : b' ≠ phi d n s := fun h => hbb (hs.symm.trans h.symm)
        simp [hbb, this]
    · intro s' _ hs'
      have : b ≠ phi d n s' := fun h' => hs' (phi_injective d n (h'.symm.trans hs.symm))
      simp [this]
    · simp
  · push_neg at hr
    rw [Finset.sum_eq_zero]
    · simp only [hr, exists_false, and_false, if_false]
    · intro s _
      rw [if_neg (fun h => hr s h.symm)]
      simp

lemma junk_sum_apply {n : ℕ} (s0 : Fin ((d - 1) ^ n)) (b b' : Fin n → Fin d) :
    (∑ a, (junk s0 a)ᴴ * junk s0 a) b b' =
      if b = b' ∧ (∀ s, phi d n s ≠ b) then 1 else 0 := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, junk, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single s0]
    · by_cases hbb : b = b'
      · subst hbb
        by_cases hp : ∀ s, phi d n s ≠ b
        · simp [hp]
        · simp [hp]
      · simp [hbb, Ne.symm hbb]
    · intro s _ hs
      simp [hs]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro s _
    simp [Ne.symm ha]
  · simp

/-- The decoder: `V†` on the code space, junk elsewhere. -/
def decCh {n : ℕ} (s0 : Fin ((d - 1) ^ n)) : QChannel (Fin n → Fin d) (Fin ((d - 1) ^ n)) where
  ι := Option (Fin n → Fin d)
  K l := match l with
    | none => (Vmat d n)ᴴ
    | some a => junk s0 a
  complete := by
    rw [Fintype.sum_option]
    simp only [conjTranspose_conjTranspose]
    ext b b'
    rw [Matrix.add_apply, VVh_apply, junk_sum_apply, Matrix.one_apply]
    by_cases hbb : b = b'
    · subst hbb
      by_cases hr : ∃ s, phi d n s = b
      · have hnot : ¬ (∀ s', phi d n s' ≠ b) := fun h => by
          obtain ⟨s, hs⟩ := hr
          exact h s hs
        simp [hr, hnot]
      · have hall : ∀ s', phi d n s' ≠ b := fun s' h => hr ⟨s', h⟩
        simp [hr, hall]
    · simp [hbb]

lemma decCh_none_V {n : ℕ} (s0 : Fin ((d - 1) ^ n)) :
    (decCh s0).K none * Vmat d n = 1 := Vmat_iso d n

lemma decCh_some_V {n : ℕ} (s0 : Fin ((d - 1) ^ n)) (a : Fin n → Fin d) :
    (decCh s0).K (some a) * Vmat d n = 0 := junk_V s0 a

/-- `(1 ⊗ P)((1 ⊗ V) Z (1 ⊗ V)†)(1 ⊗ P)† = (1 ⊗ PV) Z (1 ⊗ PV)†`. -/
lemma kron_conj_comp {R X Y S : Type} [Fintype R] [DecidableEq R] [Fintype X] [Fintype Y]
    [Fintype S] (P : Matrix Y X ℂ) (V : Matrix X S ℂ) (Z : Matrix (R × S) (R × S) ℂ) :
    ((1 : Matrix R R ℂ) ⊗ₖ P) * (((1 : Matrix R R ℂ) ⊗ₖ V) * Z * ((1 : Matrix R R ℂ) ⊗ₖ V)ᴴ) *
        ((1 : Matrix R R ℂ) ⊗ₖ P)ᴴ =
      ((1 : Matrix R R ℂ) ⊗ₖ (P * V)) * Z * ((1 : Matrix R R ℂ) ⊗ₖ (P * V))ᴴ := by
  have h : (1 : Matrix R R ℂ) ⊗ₖ (P * V) =
      ((1 : Matrix R R ℂ) ⊗ₖ P) * ((1 : Matrix R R ℂ) ⊗ₖ V) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [h, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Codes

/-! ### The codes have fidelity one -/

section Fid

variable {d : ℕ}

lemma omega_K (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : (omega d η h0 h1).K = omegaKraus d η := rfl

lemma fin2_eq_one (c : Fin 2) (h : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl h
  · rfl

lemma powKraus_V_entry (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ)
    (k : Fin n → (omega d η h0 h1).ι) (y : Fin n → Fin d) (s : Fin ((d - 1) ^ n)) :
    (powKraus (omega d η h0 h1) n k * Vmat d n) y s =
      ∏ j, omegaKraus d η (k j) (y j) (phi d n s j) := by
  simp only [Matrix.mul_apply, powKraus, Vmat, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    omega_K]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]

/-- The all-`K₀` Kraus index of `Ω[η]^{⊗n}`. -/
def zk (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) : Fin n → (omega d η h0 h1).ι :=
  fun _ => (0 : Fin 2)

lemma powKraus_V_zero (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) :
    powKraus (omega d η h0 h1) n (zk η h0 h1 n) * Vmat d n = Vmat d n := by
  ext y s
  rw [powKraus_V_entry]
  have : ∀ j, omegaKraus d η (zk (d := d) η h0 h1 n j) (y j) (phi d n s j) =
      if y j = phi d n s j then 1 else 0 :=
    fun j => K0_col _ (emb_ne_one d _) _
  simp only [this]
  rw [Finset.prod_boole]
  simp [Vmat, funext_iff]

lemma powKraus_V_ne (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ)
    (k : Fin n → (omega d η h0 h1).ι) (hk : k ≠ zk η h0 h1 n) :
    powKraus (omega d η h0 h1) n k * Vmat d n = 0 := by
  ext y s
  rw [powKraus_V_entry, Matrix.zero_apply]
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ (0 : Fin 2) := by
    by_contra h
    push_neg at h
    exact hk (funext h)
  have hj1 : k j = (1 : Fin 2) := fin2_eq_one (k j) hj
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hj1]
  exact K1_col _ (emb_ne_one d _) _

lemma refPow_V (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) (R : Type) [Fintype R]
    [DecidableEq R] (Z : Matrix (R × Fin ((d - 1) ^ n)) (R × Fin ((d - 1) ^ n)) ℂ) :
    refPowApply (omega d η h0 h1) n R
        (((1 : Matrix R R ℂ) ⊗ₖ Vmat d n) * Z * ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n)ᴴ) =
      ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n) * Z * ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n)ᴴ := by
  unfold refPowApply
  rw [Finset.sum_eq_single (zk η h0 h1 n)]
  · rw [kron_conj_comp, powKraus_V_zero]
  · intro k _ hk
    rw [kron_conj_comp, powKraus_V_ne η h0 h1 n k hk]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma refApply_enc (n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (Z : Matrix (R × Fin ((d - 1) ^ n)) (R × Fin ((d - 1) ^ n)) ℂ) :
    refApply (encCh d n) R Z =
      ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n) * Z * ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n)ᴴ := by
  show ∑ _u : Unit, ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n) * Z * ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n)ᴴ = _
  simp

lemma refApply_dec_V {n : ℕ} (s0 : Fin ((d - 1) ^ n)) (R : Type) [Fintype R] [DecidableEq R]
    (Z : Matrix (R × Fin ((d - 1) ^ n)) (R × Fin ((d - 1) ^ n)) ℂ) :
    refApply (decCh s0) R
        (((1 : Matrix R R ℂ) ⊗ₖ Vmat d n) * Z * ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n)ᴴ) = Z := by
  show ∑ l : Option (Fin n → Fin d), ((1 : Matrix R R ℂ) ⊗ₖ (decCh s0).K l) *
      (((1 : Matrix R R ℂ) ⊗ₖ Vmat d n) * Z * ((1 : Matrix R R ℂ) ⊗ₖ Vmat d n)ᴴ) *
      ((1 : Matrix R R ℂ) ⊗ₖ (decCh s0).K l)ᴴ = Z
  rw [Fintype.sum_option]
  simp only [kron_conj_comp, decCh_none_V, decCh_some_V]
  simp

lemma trace_bellState (M : ℕ) (hM : 1 ≤ M) : (bellState M).trace = 1 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [bellState, bellVec, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type]
  have h : ∀ i : Fin M, ∑ j : Fin M,
      (if (i, j).1 = (i, j).2 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0) *
        star (if (i, j).1 = (i, j).2 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [if_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt hM0.le]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  exact mul_inv_cancel₀ (by exact_mod_cast (by omega : M ≠ 0))

lemma bellOverlap_bellState (M : ℕ) (hM : 1 ≤ M) : bellOverlap M (bellState M) = 1 := by
  have htr := trace_bellState M hM
  simp only [bellState, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply] at htr
  set v := bellVec M with hv
  have hS : ∑ q, star (v q) * v q = 1 := by
    rw [← htr]
    exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)
  have h1 : ∀ p, ∑ q, v p * star (v q) * v q = v p * ∑ q, star (v q) * v q := by
    intro p
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  unfold bellOverlap bellState
  simp only [dotProduct, Matrix.mulVec, vecMulVec_apply, Pi.star_apply]
  rw [← hv]
  simp only [h1, hS, mul_one]
  simp

end Fid

/-! ### Achievability: `Q(Ω[η]) ≥ log(d-1)` -/

section Ach

variable (d : ℕ) (hd : 3 ≤ d)
include hd

/-- The code sequence on the noiseless subspace, `M_n = (d-1)^n`. -/
def codeSeq (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : CodeSeq (omega d η h0 h1) :=
  ⟨fun n => (d - 1) ^ n, fun n => ⟨encCh d n, decCh ⟨0, pow_pos (by omega) n⟩⟩⟩

lemma codeSeq_fid (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) :
    (codeSeq d hd η h0 h1).fidelity n = 1 := by
  show schemeFidelity (omega d η h0 h1) n ((d - 1) ^ n)
    (refApply (encCh d n) (Fin ((d - 1) ^ n)) (bellState ((d - 1) ^ n)))
    (decCh ⟨0, pow_pos (by omega) n⟩) = 1
  unfold schemeFidelity
  rw [refApply_enc, refPow_V, refApply_dec_V,
    bellOverlap_bellState _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))]

lemma codeSeq_rate (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (codeSeq d hd η h0 h1).rate n = Real.logb 2 ((d : ℝ) - 1) := by
  show Real.logb 2 (((d - 1) ^ n : ℕ) : ℝ) / n = _
  have hcast : (((d - 1) ^ n : ℕ) : ℝ) = ((d : ℝ) - 1) ^ n := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcast, Real.logb_pow]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

lemma qcap_ge (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) ≤ Qcap (omega d η h0 h1) := by
  have hlim : (codeSeq d hd η h0 h1).liminfRate = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) := by
    unfold CodeSeq.liminfRate
    have hev : ∀ᶠ n in atTop, (((codeSeq d hd η h0 h1).rate n : ℝ) : EReal) =
        ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [codeSeq_rate d hd η h0 h1 n hn]
    rw [Filter.liminf_congr hev, liminf_const]
  have herr : (codeSeq d hd η h0 h1).limsupError ≤ ((0 : ℝ) : EReal) := by
    unfold CodeSeq.limsupError
    have h : ∀ n, (((codeSeq d hd η h0 h1).error n : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
      intro n
      simp [CodeSeq.error, codeSeq_fid d hd η h0 h1 n]
    simp only [h, limsup_const, le_refl]
  unfold Qcap Qeps
  exact le_sSup ⟨codeSeq d hd η h0 h1, herr, hlim.symm⟩


end Ach

/-! ### Theorem 11 -/

theorem main (d : ℕ) (hd : 3 ≤ d) :
    (∀ (η : ℝ) (h0 : 1 / 2 ≤ η) (h1 : η ≤ 1),
      Qexp (omega d η (by linarith) h1) = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) ∧
        Qcap (omega d η (by linarith) h1) = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal)) ∧
    (∀ (η : ℝ) (h0 : 1 / 2 < η) (h1 : η ≤ 1),
      ¬ IsDegradable (omega d η (by linarith) h1) ∧
        ¬ IsAntidegradable (omega d η (by linarith) h1)) := by
  refine ⟨fun η h0 h1 => ?_, fun η h0 h1 =>
    ⟨not_degradable d hd η h0 h1, not_antidegradable d hd η (by linarith) h1⟩⟩
  have hη0 : (0 : ℝ) ≤ η := by linarith
  have h7 : Qexp (omega d η hη0 h1) ≤ Qexp (omega d (1 / 2) (by norm_num) (by norm_num)) :=
    (proposition_7 _ _ (omega d η hη0 h1) (fun X => (eq_53 d hd).2 η h0 h1 X)).2
  have hdeg : IsDegradable (omega d (1 / 2) (by norm_num) (by norm_num)) :=
    (eq_56 d hd (1 / 2) (by norm_num) le_rfl).2.2
  have h4 := theorem_4 _ hdeg
  have h58 := (eq_58 d hd).2
  have hup : Qexp (omega d η hη0 h1) ≤ ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) := by
    rw [h4.2.1, h4.2.2.1, h58] at h7
    exact h7
  have hlow := qcap_ge d hd η hη0 h1
  have h14 := eq_14 (omega d η hη0 h1)
  exact ⟨le_antisymm hup (hlow.trans (h14.1.trans h14.2)),
    le_antisymm ((h14.1.trans h14.2).trans hup) hlow⟩

end T11R
end SharpQCap

open SharpQCap

/-- **Theorem 11** (a nondegradable family at its exact capacity). -/
theorem solution (d : ℕ) (hd : 3 ≤ d) :
    (∀ (η : ℝ) (h0 : 1 / 2 ≤ η) (h1 : η ≤ 1),
      Qexp (omega d η (by linarith) h1) = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) ∧
        Qcap (omega d η (by linarith) h1) = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal)) ∧
    (∀ (η : ℝ) (h0 : 1 / 2 < η) (h1 : η ≤ 1),
      ¬ IsDegradable (omega d η (by linarith) h1) ∧
        ¬ IsAntidegradable (omega d η (by linarith) h1)) :=
  T11R.main d hd
