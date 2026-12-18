-- Prove2me | solution 1 for SharpQCap.eq_48
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:51:02.180327+00:00
-- url     : https://prove2.me/submissions/123c3e0c-5d15-416f-98c3-41d985da334a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight
import Theorems.hex_65.hex_c9.Thm_SharpQCap_theorem_1
import Theorems.hex_ab.hex_88.Thm_SharpQCap_theorem_8
import Theorems.hex_00.hex_5e.Thm_SharpQCap_eq_41

open Matrix

namespace SharpQCap
namespace E48
open WildeQIT

/-! ### Reading the environment of a Pauli channel in the Bell basis -/

/-- `A_c[b, i] = s ωᵢ σᵢ[b, c]`. -/
def AcW (s : ℝ) (ω : Fin 4 → ℂ) (c : Fin 2) : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun b i => (s : ℂ) * ω i * pauli i b c

/-- The matrix `[v_i v_j Tr(σᵢ X σⱼ†)]_{ij}`. -/
noncomputable def cm (v : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ((v i * v j : ℝ) : ℂ) * (pauli i * X * (pauli j)ᴴ).trace

/-- The Hadamard-type transform `M`. -/
noncomputable def Mv (u : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![((1 / 2 : ℝ) : ℂ) * (u 0 + u 1 + u 2 + u 3), ((1 / 2 : ℝ) : ℂ) * (u 0 + u 1 - u 2 - u 3),
    ((1 / 2 : ℝ) : ℂ) * (u 0 - u 1 + u 2 - u 3), ((1 / 2 : ℝ) : ℂ) * (u 0 - u 1 - u 2 + u 3)]

lemma AcW_complete (s : ℝ) (ω : Fin 4 → ℂ) :
    ∑ c, (AcW s ω c)ᴴ * AcW s ω c =
      Matrix.of fun i j => if i = j then ((2 * s ^ 2 : ℝ) : ℂ) * (star (ω i) * ω i) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [AcW, pauli, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_two,
      Complex.conj_ofReal] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

lemma conj_two : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2

/-- The Bell-basis reading of the environment of `Λ_v` with phases `ω` is the Pauli channel with
amplitudes `M(ω ∘ v)`. -/
lemma AcW_cm (s : ℝ) (ω : Fin 4 → ℂ) (v : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ c, AcW s ω c * cm v X * (AcW s ω c)ᴴ =
      ∑ i, (((2 * s ^ 2 : ℝ) : ℂ) * (Mv (fun j => ω j * (v j : ℂ)) i *
        star (Mv (fun j => ω j * (v j : ℂ)) i))) • (pauli i * X * (pauli i)ᴴ) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [AcW, cm, Mv, pauli, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.trace, Complex.conj_ofReal, conj_two] <;> ring_nf <;>
    simp [Complex.I_sq, conj_two] <;> ring_nf

/-! ### Antidegradability from a closed quadrilateral -/

lemma pauli_apply_eq (pv : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ pv i) (hs : ∑ i, pv i = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliChannel pv hp hs).apply X = ∑ i, ((pv i : ℝ) : ℂ) • (pauli i * X * (pauli i)ᴴ) := by
  show ∑ i, pauliKraus pv i * X * (pauliKraus pv i)ᴴ = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [pauliKraus, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    RCLike.star_def, Complex.conj_ofReal, cSqrt_mul_self (hp i)]

lemma compl_eq_cm (pv : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ pv i) (hs : ∑ i, pv i = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    compl (pauliChannel pv hp hs) X = cm (fun i => Real.sqrt (pv i)) X := by
  ext i j
  change (pauliKraus pv i * X * (pauliKraus pv j)ᴴ).trace =
    ((Real.sqrt (pv i) * Real.sqrt (pv j) : ℝ) : ℂ) * (pauli i * X * (pauli j)ᴴ).trace
  simp only [pauliKraus, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, RCLike.star_def, Complex.conj_ofReal,
    smul_eq_mul, Complex.ofReal_mul]
  ring

lemma Mv_fix (u : Fin 4 → ℂ) (h : u 0 = u 1 + u 2 + u 3) : Mv u = u := by
  funext i
  fin_cases i <;> simp [Mv, h] <;> ring_nf

/-- The antidegrading channel: Bell-basis reading of the environment with phases `ω`. -/
noncomputable def adW (ω : Fin 4 → ℂ) (hω : ∀ i, star (ω i) * ω i = 1)
    [inst : DecidableEq (Fin 4)] : QChannel (Fin 4) (Fin 2) where
  ι := Fin 2
  K := AcW (Real.sqrt (1 / 2)) ω
  complete := by
    obtain rfl : inst = (fun a b => instDecidableEqFin 4 a b) := Subsingleton.elim _ _
    rw [AcW_complete]
    have hs : 2 * Real.sqrt (1 / 2) ^ 2 = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, hs, hω]
    simp

theorem ad_of_closure (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ω : Fin 4 → ℂ) (hω : ∀ i, star (ω i) * ω i = 1)
    (hcl : ω 0 * (Real.sqrt (p 0) : ℂ) = ω 1 * (Real.sqrt (p 1) : ℂ) +
      ω 2 * (Real.sqrt (p 2) : ℂ) + ω 3 * (Real.sqrt (p 3) : ℂ)) :
    IsAntidegradable (pauliChannel p hp hs) := by
  unfold IsAntidegradable
  have hs2 : 2 * Real.sqrt (1 / 2) ^ 2 = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have key : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      @QChannel.apply (Fin 4) (Fin 2) _ _ (Classical.decEq _)
        (adW ω hω (inst := Classical.decEq _)) (cm (fun i => Real.sqrt (p i)) X) =
      (pauliChannel p hp hs).apply X := by
    intro X
    show ∑ c, AcW (Real.sqrt (1 / 2)) ω c * cm (fun i => Real.sqrt (p i)) X *
      (AcW (Real.sqrt (1 / 2)) ω c)ᴴ = _
    rw [AcW_cm, pauli_apply_eq, Mv_fix _ hcl, hs2]
    have hterm : ∀ i, ((1 : ℝ) : ℂ) * ((ω i * (Real.sqrt (p i) : ℂ)) *
        star (ω i * (Real.sqrt (p i) : ℂ))) = (p i : ℂ) := by
      intro i
      have hst : star ((Real.sqrt (p i) : ℂ)) = (Real.sqrt (p i) : ℂ) := Complex.conj_ofReal _
      have h1 := hω i
      have h2 : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) :=
        cSqrt_mul_self (hp i)
      rw [star_mul, hst]
      calc ((1 : ℝ) : ℂ) * (ω i * (Real.sqrt (p i) : ℂ) * ((Real.sqrt (p i) : ℂ) * star (ω i)))
          = (star (ω i) * ω i) * ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ)) := by
            push_cast; ring
        _ = (p i : ℂ) := by rw [h1, h2, one_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    exact hterm i
  refine ⟨adW ω hω (inst := Classical.decEq _), fun X => ?_⟩
  have hc : compl (pauliChannel p hp hs) X = cm (fun i => Real.sqrt (p i)) X :=
    compl_eq_cm p hp hs X
  exact (key X).symm.trans (congrArg _ hc.symm)

/-! ### Closing the quadrilateral -/

lemma tri (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) (h1 : a - b ≤ z)
    (h1' : b - a ≤ z) (h2 : z ≤ a + b) :
    ∃ μ ν : ℂ, star μ * μ = 1 ∧ star ν * ν = 1 ∧ μ * a + ν * b = z := by
  by_cases hz0 : z = 0
  · have hab : a = b := by linarith
    refine ⟨Complex.I, -Complex.I, ?_, ?_, ?_⟩
    · simp [Complex.star_def]
    · simp [Complex.star_def]
    · rw [hz0, hab]; push_cast; ring
  · have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    set α := (z ^ 2 + a ^ 2 - b ^ 2) / (2 * z) with hα
    have hαz : 2 * z * α = z ^ 2 + a ^ 2 - b ^ 2 := by rw [hα]; field_simp
    have hαa : α ^ 2 ≤ a ^ 2 := by
      have e1 : (2 * z * α) ^ 2 ≤ (2 * z * a) ^ 2 := by
        rw [hαz]
        have u1 : z ^ 2 + a ^ 2 - b ^ 2 ≤ 2 * z * a := by nlinarith
        have u2 : -(2 * z * a) ≤ z ^ 2 + a ^ 2 - b ^ 2 := by nlinarith
        nlinarith
      have hz2 : 0 < (2 * z) ^ 2 := by positivity
      have : (2 * z) ^ 2 * α ^ 2 ≤ (2 * z) ^ 2 * a ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this hz2
    set β := Real.sqrt (a ^ 2 - α ^ 2) with hβ
    have hβ2 : β ^ 2 = a ^ 2 - α ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨⟨α / a, β / a⟩, ⟨(z - α) / b, -(β / b)⟩, ?_, ?_, ?_⟩
    · rw [Complex.star_def, Complex.ext_iff]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]
      constructor
      · field_simp
        nlinarith
      · ring
    · rw [Complex.star_def, Complex.ext_iff]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im]
      constructor
      · field_simp
        nlinarith
      · ring
    · rw [Complex.ext_iff]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      constructor
      · field_simp
        ring
      · field_simp
        ring

lemma closure3 (s0 a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hca : c ≤ a)
    (hcb : c ≤ b) (has : a ≤ s0) (hbs : b ≤ s0) (hsum : s0 ≤ a + b + c) :
    ∃ μ ν : ℂ, star μ * μ = 1 ∧ star ν * ν = 1 ∧ μ * a + ν * b + c = s0 := by
  obtain ⟨μ, ν, hμ, hν, h⟩ := tri a b (s0 - c) ha hb (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine ⟨μ, ν, hμ, hν, ?_⟩
  rw [h]
  push_cast
  ring

lemma closure_exists (s0 s1 s2 s3 : ℝ) (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3)
    (hm1 : s1 ≤ s0) (hm2 : s2 ≤ s0) (hm3 : s3 ≤ s0) (hsum : s0 ≤ s1 + s2 + s3) :
    ∃ ω : Fin 4 → ℂ, (∀ i, star (ω i) * ω i = 1) ∧
      ω 0 * s0 = ω 1 * s1 + ω 2 * s2 + ω 3 * s3 := by
  have hone : star (1 : ℂ) * 1 = 1 := by simp
  by_cases hA : s3 ≤ s1 ∧ s3 ≤ s2
  · obtain ⟨μ, ν, hμ, hν, h⟩ := closure3 s0 s1 s2 s3 h1 h2 h3 hA.1 hA.2 hm1 hm2 (by linarith)
    refine ⟨![1, μ, ν, 1], ?_, ?_⟩
    · intro i; fin_cases i
      exacts [hone, hμ, hν, hone]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show (![1, μ, ν, 1] : Fin 4 → ℂ) 2 = ν from rfl,
        show (![1, μ, ν, 1] : Fin 4 → ℂ) 3 = 1 from rfl, ← h]
      ring
  · by_cases hB : s1 ≤ s2 ∧ s1 ≤ s3
    · obtain ⟨μ, ν, hμ, hν, h⟩ := closure3 s0 s2 s3 s1 h2 h3 h1 hB.1 hB.2 hm2 hm3 (by linarith)
      refine ⟨![1, 1, μ, ν], ?_, ?_⟩
      · intro i; fin_cases i
        exacts [hone, hone, hμ, hν]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [show (![1, 1, μ, ν] : Fin 4 → ℂ) 2 = μ from rfl,
          show (![1, 1, μ, ν] : Fin 4 → ℂ) 3 = ν from rfl, ← h]
        ring
    · have hC1 : s2 ≤ s1 := by
        by_contra hh
        push_neg at hh
        rcases not_and_or.mp hA with hh' | hh'
        · push_neg at hh'
          exact hB ⟨hh.le, by linarith⟩
        · push_neg at hh'
          exact hB ⟨hh.le, by linarith⟩
      have hC3 : s2 ≤ s3 := by
        by_contra hh
        push_neg at hh
        rcases not_and_or.mp hA with hh' | hh'
        · push_neg at hh'
          exact hB ⟨by linarith, by linarith⟩
        · push_neg at hh'
          linarith
      obtain ⟨μ, ν, hμ, hν, h⟩ := closure3 s0 s1 s3 s2 h1 h3 h2 hC1 hC3 hm1 hm3 (by linarith)
      refine ⟨![1, μ, 1, ν], ?_, ?_⟩
      · intro i; fin_cases i
        exacts [hone, hμ, hone, hν]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [show (![1, μ, 1, ν] : Fin 4 → ℂ) 2 = 1 from rfl,
          show (![1, μ, 1, ν] : Fin 4 → ℂ) 3 = ν from rfl, ← h]
        ring

/-! ### Eq. (48) -/

/-- The identity channel on a qubit. -/
def idCh2 : QChannel (Fin 2) (Fin 2) where
  ι := Unit
  K _ := 1
  complete := by simp

lemma idCh2_apply (X : Matrix (Fin 2) (Fin 2) ℂ) : idCh2.apply X = X := by
  show ∑ _i : Unit, (1 : Matrix (Fin 2) (Fin 2) ℂ) * X * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = X
  simp

lemma beta_eq (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    beta p = (1 - p 0) + (Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)) ^ 2 := by
  have h1 := Real.sq_sqrt (hp 1)
  have h2 := Real.sq_sqrt (hp 2)
  have h3 := Real.sq_sqrt (hp 3)
  rw [Fin.sum_univ_four] at hs
  unfold beta
  nlinarith

lemma decomp (p a : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ha : ∀ i, 0 ≤ a i)
    (has : ∑ i, a i = 1) (β : ℝ) (hc0 : p 0 = β * a 0 + (1 - β)) (hc1 : p 1 = β * a 1)
    (hc2 : p 2 = β * a 2) (hc3 : p 3 = β * a 3) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliChannel p hp hs).apply X =
      (β : ℂ) • (pauliChannel a ha has).apply X + ((1 - β : ℝ) : ℂ) • idCh2.apply X := by
  rw [idCh2_apply, pauli_apply_eq, pauli_apply_eq]
  have hp0 : pauli 0 = 1 := by simp [pauli, Matrix.one_fin_two]
  have hX : X = pauli 0 * X * (pauli 0)ᴴ := by rw [hp0]; simp
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  set M0 := pauli 0 * X * (pauli 0)ᴴ with hM0
  set M1 := pauli 1 * X * (pauli 1)ᴴ with hM1
  set M2 := pauli 2 * X * (pauli 2)ᴴ with hM2
  set M3 := pauli 3 * X * (pauli 3)ᴴ with hM3
  rw [hX]
  have e0 : ((p 0 : ℝ) : ℂ) = (β : ℂ) * ((a 0 : ℝ) : ℂ) + ((1 - β : ℝ) : ℂ) := by
    rw [hc0]; push_cast; ring
  have e1 : ((p 1 : ℝ) : ℂ) = (β : ℂ) * ((a 1 : ℝ) : ℂ) := by rw [hc1]; push_cast; ring
  have e2 : ((p 2 : ℝ) : ℂ) = (β : ℂ) * ((a 2 : ℝ) : ℂ) := by rw [hc2]; push_cast; ring
  have e3 : ((p 3 : ℝ) : ℂ) = (β : ℂ) * ((a 3 : ℝ) : ℂ) := by rw [hc3]; push_cast; ring
  rw [e0, e1, e2, e3]
  module

theorem main (p : Fin 4 → ℝ) (hs : ∑ i, p i = 1) (hpos : ∀ i : Fin 4, i ≠ 0 → 0 < p i)
    (hmax : ∀ i : Fin 4, i ≠ 0 → p i ≤ p 0) :
    let Λ := pauliChannel p (fun i => by
      by_cases h : i = 0
      · subst h; exact (hpos 1 (by decide)).le.trans (hmax 1 (by decide))
      · exact (hpos i h).le) hs
    (IsAntidegradable Λ → Qexp Λ ≤ 0) ∧
      (¬ IsAntidegradable Λ → Qexp Λ ≤ ((1 - beta p : ℝ) : EReal)) := by
  have hp : ∀ i, 0 ≤ p i := fun i => by
    by_cases h : i = 0
    · subst h; exact (hpos 1 (by decide)).le.trans (hmax 1 (by decide))
    · exact (hpos i h).le
  show (IsAntidegradable (pauliChannel p hp hs) → Qexp (pauliChannel p hp hs) ≤ 0) ∧
    (¬ IsAntidegradable (pauliChannel p hp hs) →
      Qexp (pauliChannel p hp hs) ≤ ((1 - beta p : ℝ) : EReal))
  have hp1 : 0 < p 1 := hpos 1 (by decide)
  have hp2 : 0 < p 2 := hpos 2 (by decide)
  have hp3 : 0 < p 3 := hpos 3 (by decide)
  have hs1 : 0 < Real.sqrt (p 1) := Real.sqrt_pos.mpr hp1
  have hs2 : 0 < Real.sqrt (p 2) := Real.sqrt_pos.mpr hp2
  have hs3 : 0 < Real.sqrt (p 3) := Real.sqrt_pos.mpr hp3
  have hβ := beta_eq p hp hs
  refine ⟨fun hAD => ?_, fun hnot => ?_⟩
  · rw [(theorem_1 (pauliChannel p hp hs) hAD).2]
  · by_cases hβ1 : 1 ≤ beta p
    · exfalso
      apply hnot
      have hsq : Real.sqrt (p 0) ^ 2 ≤ (Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)) ^ 2 := by
        rw [Real.sq_sqrt (hp 0)]
        linarith
      have hsum : Real.sqrt (p 0) ≤ Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3) := by
        by_contra hcon
        push_neg at hcon
        have h0 : 0 ≤ Real.sqrt (p 0) := Real.sqrt_nonneg _
        nlinarith
      obtain ⟨ω, hω, hcl⟩ := closure_exists (Real.sqrt (p 0)) (Real.sqrt (p 1)) (Real.sqrt (p 2))
        (Real.sqrt (p 3)) hs1 hs2 hs3 (Real.sqrt_le_sqrt (hmax 1 (by decide)))
        (Real.sqrt_le_sqrt (hmax 2 (by decide))) (Real.sqrt_le_sqrt (hmax 3 (by decide))) hsum
      exact ad_of_closure p hp hs ω hω hcl
    · push_neg at hβ1
      set β := beta p with hβdef
      have hp0le : p 0 ≤ 1 := by
        have h := hs
        rw [Fin.sum_univ_four] at h
        linarith [hp 1, hp 2, hp 3]
      have hβpos : 0 < β := by
        rw [hβ]
        have hsqpos : 0 < (Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)) ^ 2 := by
          positivity
        linarith
      have hrest : p 1 + p 2 + p 3 = 1 - p 0 := by rw [Fin.sum_univ_four] at hs; linarith
      set a : Fin 4 → ℝ := ![1 - (1 - p 0) / β, p 1 / β, p 2 / β, p 3 / β] with ha_def
      have ha0 : a 0 = (Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)) ^ 2 / β := by
        show 1 - (1 - p 0) / β = _
        field_simp
        linarith
      have ha1 : a 1 = p 1 / β := rfl
      have ha2 : a 2 = p 2 / β := rfl
      have ha3 : a 3 = p 3 / β := rfl
      have ha : ∀ i, 0 ≤ a i := by
        intro i
        fin_cases i
        · show 0 ≤ a 0
          rw [ha0]; positivity
        · show 0 ≤ p 1 / β; positivity
        · show 0 ≤ p 2 / β; positivity
        · show 0 ≤ p 3 / β; positivity
      have has : ∑ i, a i = 1 := by
        rw [Fin.sum_univ_four, ha1, ha2, ha3]
        show 1 - (1 - p 0) / β + p 1 / β + p 2 / β + p 3 / β = 1
        field_simp
        linarith
      have hsq1 : Real.sqrt (a 1) = Real.sqrt (p 1) / Real.sqrt β := by
        rw [ha1, Real.sqrt_div (hp 1)]
      have hsq2 : Real.sqrt (a 2) = Real.sqrt (p 2) / Real.sqrt β := by
        rw [ha2, Real.sqrt_div (hp 2)]
      have hsq3 : Real.sqrt (a 3) = Real.sqrt (p 3) / Real.sqrt β := by
        rw [ha3, Real.sqrt_div (hp 3)]
      have hsq0 : Real.sqrt (a 0) =
          (Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)) / Real.sqrt β := by
        rw [ha0, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hADa : IsAntidegradable (pauliChannel a ha has) := by
        apply ad_of_closure a ha has (fun _ => 1) (fun _ => by simp)
        rw [hsq0, hsq1, hsq2, hsq3]
        push_cast
        ring
      have hmem : β ∈ adWeightSet (pauliChannel p hp hs) := by
        refine ⟨hβpos.le, hβ1.le, pauliChannel a ha has, idCh2, hADa, fun X => ?_⟩
        apply decomp p a hp hs ha has β
        · show p 0 = β * (1 - (1 - p 0) / β) + (1 - β)
          field_simp
          ring
        · show p 1 = β * (p 1 / β); field_simp
        · show p 2 = β * (p 2 / β); field_simp
        · show p 3 = β * (p 3 / β); field_simp
      have hw : β ≤ wAD (pauliChannel p hp hs) := (eq_41 (pauliChannel p hp hs)).2.2 hmem
      have h8 := theorem_8 (pauliChannel p hp hs)
      have hU : UAD (pauliChannel p hp hs) ≤ 1 - β := by
        unfold UAD
        have hmin : min ((Fintype.card (Fin 2) : ℝ)) (Fintype.card (Fin 2)) = 2 := by simp
        rw [hmin, Real.logb_self_eq_one (by norm_num)]
        linarith
      exact h8.trans (EReal.coe_le_coe_iff.mpr hU)

end E48
end SharpQCap

open SharpQCap

/-- **Eq. (48)** (Pauli-channel bound). -/
theorem solution (p : Fin 4 → ℝ) (hs : ∑ i, p i = 1) (hpos : ∀ i : Fin 4, i ≠ 0 → 0 < p i)
    (hmax : ∀ i : Fin 4, i ≠ 0 → p i ≤ p 0) :
    let Λ := pauliChannel p (fun i => by
      by_cases h : i = 0
      · subst h; exact (hpos 1 (by decide)).le.trans (hmax 1 (by decide))
      · exact (hpos i h).le) hs
    (IsAntidegradable Λ → Qexp Λ ≤ 0) ∧
      (¬ IsAntidegradable Λ → Qexp Λ ≤ ((1 - beta p : ℝ) : EReal)) :=
  E48.main p hs hpos hmax
