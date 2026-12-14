-- Prove2me | solution 1 for LocalLindbladLearn.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:21:35.37203+00:00
-- url     : https://prove2.me/submissions/2d66b465-9acf-48e8-a52f-c3b86381941e

import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_a1.hex_a5.Def_LocalLindbladLearn_Learners
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE
import Definitions.hex_5f.hex_1a.Def_ArbLindbladLearn_Supplement_OpenAdmissible
import Definitions.hex_7e.hex_20.Def_ArbLindbladLearn_Supplement_expectedTime

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement
open MeasureTheory LocalLindbladLearn
noncomputable section

namespace ReflectProb

def prob (a t : ℝ) (b : Bool) : ℝ :=
  if b then (1 - Real.exp (-(2*a*t))) / 2 else (1 + Real.exp (-(2*a*t))) / 2

def phi (w : ℝ) := (5/4 : ℝ) * (1 + w^2) / (1+w)

lemma phi_bounds (w : ℝ) (hw : 0 ≤ w) : 1 ≤ phi w ∧ w ≤ phi w := by
  unfold phi
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (5*w-2)]
  · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (w-2)]
end ReflectProb

namespace ReflectProb

lemma prob_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (b : Bool) : 0 ≤ prob a t b := by
  unfold prob
  split
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))) (by norm_num)
  · positivity

lemma prob_sum (a t : ℝ) : ∑ b, prob a t b = 1 := by
  simp [prob]
  ring

private lemma separation (Λ ε t : ℝ) (hΛ : 0 < Λ) (he : 0 < ε) (ht : 0 ≤ t) (b : Bool) :
    let p := prob (Λ/8) t b
    let q := prob (Λ/8 + 3*ε) t b
    |q - p| ≤ 24 * ε / Λ * p ∧ |q - p| ≤ 3 * ε * t := by
  let s := 2 * (Λ/8) * t
  let u := 6 * ε * t
  let E := Real.exp (-s)
  have hp : 0 < E := Real.exp_pos _
  have h1 : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold s; positivity))
  have h2 : E * s ≤ 1 - E := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hp.le
    have hh' : E * Real.exp s = 1 := by unfold E; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hx : Real.exp (-(2 * (Λ/8 + 3*ε) * t)) = E * Real.exp (-u) := by
    unfold E s u
    rw [← Real.exp_add]; congr 1; ring
  have hu : 0 ≤ u := by unfold u; positivity
  have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)) hp.le
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) hp.le
  have habs : |prob (Λ/8 + 3*ε) t b - prob (Λ/8) t b| = (E - E * Real.exp (-u))/2 := by
    cases b
    · simp only [prob, Bool.false_eq_true, if_false, hx]
      change |(1 + E * Real.exp (-u))/2 - (1 + E)/2| = _
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [prob, if_true, hx]
      change |(1 - E * Real.exp (-u))/2 - (1 - E)/2| = _
      rw [abs_of_nonneg (by linarith)]; ring
  have hv : E - E * Real.exp (-u) ≤ E*u := by linarith
  have hlo : (1 - E)/2 ≤ prob (Λ/8) t b := by
    unfold prob
    split
    · exact le_rfl
    · change (1-E)/2 ≤ (1+E)/2
      linarith
  dsimp only
  rw [habs]
  constructor
  · calc
      _ ≤ E * u / 2 := by linarith
      _ = 24 * ε / Λ * (E * s / 2) := by unfold u s; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have : E * u ≤ u := mul_le_of_le_one_left hu h1
    unfold u at *
    linarith

private lemma phi_majorant (w r : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    phi (w*r) ≤ phi w + (5/4) * (1 - 2 / (1+w)^2) * w * (r-1) + (5/2) * (r-1)^2 := by
  have hD : 0 < (1+w)^2 * (1+w*r) := by positivity
  have hI : phi (w*r) = phi w + (5/4) * (1 - 2 / (1+w)^2) * w * (r-1) +
      (5/2) * (r-1)^2 * (w^2 / ((1+w)^2 * (1+w*r))) := by
    unfold phi
    field_simp
    ring
  rw [hI]
  apply add_le_add_right
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_iff₀ hD, one_mul]
  exact (show w^2 ≤ (1+w)^2 by nlinarith).trans (le_mul_of_one_le_right
    (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))

lemma tilt (Λ ε t : ℝ) (hΛ : 0 < Λ) (he : 0 < ε) (ht : 0 ≤ t) :
    let p := prob (Λ/8) t
    let q := prob (Λ/8 + 3*ε) t
    (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = 1 ∧ ∃ r : Bool → ℝ, (∀ b, 0 ≤ r b) ∧
      (∀ b, q b = r b * p b) ∧ ∀ w : ℝ, 0 ≤ w →
        (∑ b, p b * phi (w*r b)) ≤ phi w + 2000 * (ε^2 / Λ^2) ∧
        (∑ b, p b * phi (w*r b)) ≤ phi w + 2000 * (ε^2 / Λ) * t := by
  intro p q
  have hp : ∀ b, 0 ≤ p b := prob_nonneg (by positivity) ht
  have hq : ∀ b, 0 ≤ q b := prob_nonneg (by positivity) ht
  have h1 : ∑ b, p b = 1 := prob_sum _ _
  have h2 : ∑ b, q b = 1 := prob_sum _ _
  let R := 24 * ε / Λ
  have hR : 0 < R := by unfold R; positivity
  have hs (b : Bool) : |q b - p b| ≤ R * p b ∧ |q b - p b| ≤ 3 * ε * t :=
    separation Λ ε t hΛ he ht b
  let r := fun b => if p b = 0 then 1 else q b / p b
  have hr (b : Bool) : 0 ≤ r b := by
    unfold r
    split
    · norm_num
    · exact div_nonneg (hq b) (hp b)
  have hqr (b : Bool) : q b = r b * p b := by
    unfold r
    split
    next hz =>
      have hm := (hs b).1
      rw [hz, mul_zero, sub_zero, abs_of_nonneg (hq b)] at hm
      rw [hz, mul_zero]
      exact le_antisymm hm (hq b)
    next hne => exact (div_mul_cancel₀ _ hne).symm
  have hid (b : Bool) : p b * (r b - 1) = q b - p b := by rw [mul_sub, mul_one, mul_comm, ← hqr]
  have habs (b : Bool) : p b * |r b - 1| = |q b - p b| := by
    rw [← hid, abs_mul, abs_of_nonneg (hp b)]
  have hratio (b : Bool) : |r b - 1| ≤ R := by
    by_cases h : p b = 0
    · simpa [r, h] using hR.le
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (hp b) (Ne.symm h))
    rw [habs, mul_comm]
    exact (hs b).1
  refine ⟨hp, h1, r, hr, hqr, ?_⟩
  intro w hw
  let D := (5/4) * (1 - 2 / (1+w)^2) * w
  have hen : (∑ b, p b * phi (w*r b)) ≤ phi w + (5/2)*R * ∑ b, |q b - p b| := by
    calc
      _ ≤ ∑ b, (p b * phi w + D * (q b - p b) + (5/2)*R*|q b - p b|) := by
        refine Finset.sum_le_sum fun b _ =>
          (mul_le_mul_of_nonneg_left (phi_majorant w (r b) hw (hr b)) (hp b)).trans ?_
        change p b * (phi w + D * (r b - 1) + 5/2 * (r b - 1)^2) ≤ _
        rw [mul_add, mul_add, mul_left_comm (p b) D, hid]
        apply add_le_add_right
        rw [← habs, ← sq_abs, sq]
        calc
          _ = 5/2 * |r b - 1| * (p b * |r b - 1|) := by ring
          _ ≤ _ := by have := hp b; gcongr; exact hratio b
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2]
        ring
  constructor
  · have hh : (∑ b, |q b - p b|) ≤ R := by
      refine (Finset.sum_le_sum (s := Finset.univ) fun b _ => (hs b).1).trans_eq ?_
      rw [← Finset.mul_sum, h1, mul_one]
    refine hen.trans (add_le_add_right ?_ _)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 5/2*R)).trans ?_
    unfold R
    field_simp
    norm_num
  · have hh : (∑ b, |q b - p b|) ≤ 6*ε*t := by
      refine (Finset.sum_le_sum (s := Finset.univ) fun b _ => (hs b).2).trans_eq ?_
      simp
      ring
    refine hen.trans (add_le_add_right ?_ _)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 5/2*R)).trans ?_
    unfold R
    field_simp
    linarith

end ReflectProb

namespace LocalTesting
lemma bound_cost (R : ℝ) (hR : 0 < R) (T : ℝ≥0∞)
    (h : (2/3:ℝ≥0∞) + 2/3 ≤ ENNReal.ofReal (5/4) + ENNReal.ofReal (2000 * R) * T) :
    ENNReal.ofReal ((1/24000) / R) ≤ T := by
  by_cases ht : T = ⊤
  · rw [ht]; exact le_top
  have hr : 0 ≤ 2000 * R := by positivity
  have hf : ENNReal.ofReal (2000 * R) * T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hf⟩) h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_add (by finiteness) (by finiteness)] at hh
  norm_num at hh
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hR]
  linarith

lemma bound_nat (Λ ε : ℝ) (hΛ : 0 < Λ) (he : 0 < ε) (N : ℕ)
    (h : ENNReal.ofReal ((1/24000) / (ε^2 / Λ^2)) ≤ ENNReal.ofReal N) :
    (1/24000)*Λ^2 / ε^2 ≤ (N:ℝ) := by
  have := mul_pos hΛ he
  rw [div_div_eq_mul_div] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

lemma bound_real (Λ ε : ℝ) (hΛ : 0 < Λ) (he : 0 < ε) (T : ℝ) (hT : 0 ≤ T)
    (h : ENNReal.ofReal ((1/24000) / (ε^2 / Λ)) ≤ ENNReal.ofReal T) :
    (1/24000)*Λ / ε^2 ≤ T := by
  have := mul_pos hΛ he
  rw [div_div_eq_mul_div] at h
  exact (ENNReal.ofReal_le_ofReal_iff hT).mp h

lemma bound_open (Λ ε : ℝ) (hΛ : 0 < Λ) (he : 0 < ε) :
    ENNReal.ofReal ((1/24000) * Λ / ε^2) = ENNReal.ofReal ((1/24000) / (ε^2 / Λ)) := by
  have := mul_pos hΛ he
  rw [div_div_eq_mul_div]
end LocalTesting

section
open scoped Kronecker
open LindbladTolerant.Testing.PL
namespace ReflectChan
variable {n k : ℕ}

def spec (a : Pauli n) (g : ℝ) : Coeffs n :=
  ⟨fun _ => 0, fun p q => if p = a then if q = a then (g : ℂ) else 0 else 0⟩

lemma spec_psd (a : Pauli n) (g : ℝ) (hg : 0 ≤ g) : IsLindbladCoeffs (spec a g) := by
  let D : {p : Pauli n // p ≠ 0} → ℂ := fun p => if p.val = a then (g : ℂ) else 0
  have hd : 0 ≤ D := by
    intro p
    change 0 ≤ if p.val = a then (g : ℂ) else 0
    split <;> positivity
  unfold IsLindbladCoeffs
  convert Matrix.PosSemidef.diagonal hd using 1
  ext p q : 1
  simp only [Matrix.of_apply, Matrix.diagonal_apply, spec, D]
  by_cases he : p = q
  · subst q
    by_cases hp : p.val = a <;> simp [hp]
  rw [if_neg he]
  split
  · rename_i hp
    exact if_neg fun hq => he (Subtype.ext (hp.trans hq.symm))
  rfl

lemma lr_id : leftRight (1 : Op (Qubits n)) 1 = 1 := by
  ext ⟨i, j⟩ ⟨r, s⟩ : 1
  simp only [leftRight, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = r <;> simp [h, eq_comm]

def channel (a : Pauli n) := leftRight (pauliMatrix a) (pauliMatrix a)

lemma gen_spec (a : Pauli n) (ha : weight a = 1) (g : ℝ) :
    gen (spec a g) = (g : ℂ) • (channel a - 1) := by
  have hne : a ≠ 0 := by
    rintro rfl
    simp [weight, support] at ha
  have hm : a ∈ Finset.univ.filter (fun p : Pauli n => p ≠ 0) := by simp [hne]
  simp only [gen, spec, Complex.ofReal_zero, mul_zero, neg_zero, zero_smul, Finset.sum_const_zero,
    zero_add]
  rw [Finset.sum_eq_single_of_mem a hm, Finset.sum_eq_single_of_mem a hm]
  · rw [if_pos rfl, if_pos rfl, pauliMatrix_mul_self, lr_id, ← two_smul ℂ,
      smul_smul, div_mul_cancel₀ _ (by norm_num), one_smul]
    rfl
  · intro p _ hp
    simp [hp]
  · intro p _ hp
    simp [hp]

lemma coord_spec (a : Pauli n) (g : ℝ) (S : Finset (Fin n)) :
    coordPart (spec a g) S = spec a (if support a = S then g else 0) := by
  unfold coordPart spec
  congr 1
  · funext p
    simp
  · funext p q
    by_cases hp : p = a
    · subst p
      by_cases hq : q = a
      · subst q
        simp [apply_ite Complex.ofReal]
      simp [hq]
    simp [hp]

lemma adj_channel (a : Pauli n) : (channel a)ᴴ = channel a := by
  have h (A B : Op (Qubits n)) : (leftRight A B)ᴴ = leftRight Aᴴ Bᴴ := by
    ext i j : 1
    simp only [leftRight, Matrix.conjTranspose_apply, star_mul']
  rw [channel, h, (pauliMatrix_isHermitian a).eq]

lemma apply_gen (a : Pauli n) (ha : weight a = 1) (g : ℝ) (X : Op (Qubits n)) :
    applySuper (gen (spec a g))ᴴ X = (g : ℂ) • (pauliMatrix a * X * pauliMatrix a - X) := by
  have hid : applySuper (1 : Super (Qubits n) (Qubits n)) X = X := by
    ext i j : 1
    simp [applySuper, Matrix.one_apply, Prod.mk.injEq, ite_and]
  have hchan : applySuper (channel a) X = pauliMatrix a * X * pauliMatrix a := by
    ext i j : 1
    simp only [applySuper, channel, leftRight, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_right_comm]
  rw [gen_spec a ha, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, adj_channel, Complex.star_def, Complex.conj_ofReal]
  suffices h : applySuper ((g : ℂ) • (channel a - 1)) X =
      (g : ℂ) • (applySuper (channel a) X - applySuper 1 X) by rwa [hchan, hid] at h
  ext i j : 1
  simp only [applySuper, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]

open scoped Matrix.Norms.L2Operator in
lemma strength_rate (a : Pauli n) (ha : weight a = 1) (g : ℝ) (hg : 0 ≤ g) :
    indNorm (gen (spec a g))ᴴ ≤ 2 * g := by
  have hp : ‖pauliMatrix a‖ = 1 := by
    have h : ‖pauliMatrix a‖ * ‖pauliMatrix a‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
        (pauliMatrix_isHermitian a).eq, pauliMatrix_mul_self, norm_one]
    nlinarith [norm_nonneg (pauliMatrix a)]
  refine csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨by positivity, fun X => ?_⟩
  rw [apply_gen a ha, opNorm, opNorm, Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.l2_opNorm_toEuclideanCLM, norm_smul, Complex.norm_of_nonneg hg]
  have h := (norm_mul_le (pauliMatrix a * X) (pauliMatrix a)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (pauliMatrix a) X) (norm_nonneg _))
  rw [hp, one_mul, mul_one] at h
  calc
    _ ≤ g * (‖X‖ + ‖X‖) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add_left h _)) hg
    _ = _ := by ring

lemma valid (a : Pauli n) (ha : weight a = 1) (hk : 1 ≤ k) (g Λ : ℝ)
    (hg : 0 ≤ g) (h : g ≤ Λ / 2) :
    IsLindbladCoeffs (spec a g) ∧ IsKLocal k (spec a g) ∧ LocalStrengthLE (spec a g) Λ ∧
      (spec a g).γ a a = (g : ℂ) := by
  refine ⟨spec_psd a g hg, ⟨by simp [spec], ?_⟩, ?_, by simp [spec]⟩
  · intro p q _ _ hpq
    have hp : p = a := by by_contra hpa; simp [spec, hpa] at hpq
    have hq : q = a := by by_contra hqa; simp [spec, hqa] at hpq
    rw [hp, hq, Finset.union_idempotent]
    exact ha.le.trans hk
  · intro i
    let F := Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)
    calc
      _ ≤ ∑ S ∈ F, if support a = S then 2 * g else 0 := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [coord_spec]
        split
        · exact strength_rate a ha g hg
        · simpa using strength_rate a ha 0 le_rfl
      _ ≤ Λ := by
        rw [Finset.sum_ite_eq]
        split <;> linarith

lemma channel_sq (a : Pauli n) : channel a * channel a = 1 := by
  have h (A : Op (Qubits n)) : leftRight A A * leftRight A A = leftRight (A*A) (A*A) := by
    ext ⟨i,j⟩ ⟨r,s⟩ : 1
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, leftRight, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [channel, h, pauliMatrix_mul_self, lr_id]

open scoped Matrix.Norms.Operator in
lemma projection_exp (P : Super (Qubits n) (Qubits n)) (hp : IsIdempotentElem P) (z : ℂ) :
    NormedSpace.exp (z • P) = Complex.exp z • P + (1 - P) := by
  rw [Complex.exp_eq_exp_ℂ]
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const P
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • P)).unique
    ((hs.add (hasSum_ite_eq 0 (1 - P))).congr_fun ?_)
  intro m
  by_cases hm : m = 0
  · simp [hm]
  rw [if_neg hm, add_zero, smul_pow, hp.pow_eq hm, smul_smul, smul_eq_mul]

lemma evolution_spec (a : Pauli n) (ha : weight a = 1) (g t : ℝ) :
    evolution (gen (spec a g)) t =
      (ReflectProb.prob g t true : ℂ) • channel a +
      (ReflectProb.prob g t false : ℂ) • (1 : Super (Qubits n) (Qubits n)) := by
  let P := (1 / 2 : ℂ) • (1 - channel a)
  have hp : IsIdempotentElem P := by
    change P * P = P
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one,
      channel_sq]
    module
  have hz : (t : ℂ) • gen (spec a g) = ((-(2*g*t) : ℝ) : ℂ) • P := by
    rw [gen_spec a ha]
    unfold P
    push_cast
    module
  rw [evolution, hz, projection_exp P hp, ← Complex.ofReal_exp]
  simp only [ReflectProb.prob, P, ↓reduceIte, Bool.false_eq_true]
  push_cast
  module
lemma exists_label (n : ℕ) (hn : 1 ≤ n) : ∃ a : Pauli n, weight a = 1 := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨fun j => if j = i then 3 else 0, ?_⟩
  apply Finset.card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext j
  simp [support]

variable {α : Type} [Fintype α] [DecidableEq α]

def flip (a : Pauli n) (b : Bool) (X : Op (Qubits n × α)) : Op (Qubits n × α) :=
  let P := pauliMatrix a ⊗ₖ (1 : Op α)
  if b then P * X * Pᴴ else X

lemma flip_psd (a : Pauli n) (b : Bool) (X : Op (Qubits n × α)) (hX : X.PosSemidef) :
    (flip a b X).PosSemidef := by
  cases b
  · exact hX
  · exact hX.mul_mul_conjTranspose_same _

lemma flip_trace (a : Pauli n) (b : Bool) (X : Op (Qubits n × α)) :
    (flip a b X).trace = X.trace := by
  cases b
  · rfl
  simp only [flip, ↓reduceIte]
  rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
    (pauliMatrix_isHermitian a).eq, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    pauliMatrix_mul_self, one_mul, Matrix.one_kronecker_one, one_mul]

lemma tensor_chan (a : Pauli n) (X : Op (Qubits n × α)) :
    tensorId (channel a) X = flip a true X := by
  simp only [flip, ↓reduceIte]
  rw [Matrix.conjTranspose_kronecker, (pauliMatrix_isHermitian a).eq, Matrix.conjTranspose_one]
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  simp [tensorId, channel, leftRight, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.sum_mul, ite_mul, mul_ite]
  rw [Finset.sum_comm]
  simp only [mul_right_comm]

omit [Fintype α] [DecidableEq α] in
lemma tensor_unit (X : Op (Qubits n × α)) :
    tensorId (1 : Super (Qubits n) (Qubits n)) X = X := by
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  simp [tensorId, Matrix.one_apply, Prod.mk.injEq, ite_and]

lemma reflect (a : Pauli n) (ha : weight a = 1) (g t : ℝ) (X : Op (Qubits n × α)) :
    tensorId (evolution (gen (spec a g)) t) X =
      ∑ b, (ReflectProb.prob g t b) • flip a b X := by
  have h (c d : ℝ) :
      tensorId ((c : ℂ) • channel a + (d : ℂ) • (1 : Super (Qubits n) (Qubits n))) X =
        c • tensorId (channel a) X + d • tensorId (1 : Super (Qubits n) (Qubits n)) X := by
    ext i j : 1
    simp only [tensorId, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [evolution_spec a ha, h, tensor_chan, tensor_unit, Fintype.sum_bool]
  rfl

end ReflectChan

end


namespace LocalTesting
open ReflectProb
variable {n : ℕ} {I J α ι : Type} [Fintype I] [Fintype α] [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω]

def mass (X : Op I) : ℝ≥0∞ := ENNReal.ofReal X.trace.re

lemma tr_nn (X : Op I) (hX : X.PosSemidef) : 0 ≤ X.trace.re :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

def applyM (S : Super I J) : Op I →ₗ[ℝ] Op J where
  toFun := applySuper S
  map_add' := by
    intro x y
    ext i j
    simp [applySuper, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    ext i j
    simp [applySuper, Complex.real_smul, Finset.mul_sum, mul_left_comm]

def liftM (G : Super (Qubits n) (Qubits n)) : Op (Qubits n × α) →ₗ[ℝ] Op (Qubits n × α) where
  toFun := tensorId G
  map_add' := by
    intro x y
    ext i j
    simp [tensorId, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    ext i j
    simp [tensorId, Complex.real_smul, Finset.mul_sum, mul_left_comm]

lemma positive [DecidableEq I] [DecidableEq J] (S : Super I J) (h : IsCP S)
    (X : Op I) (hX : X.PosSemidef) : (applySuper S X).PosSemidef := by
  let e (i : I × Fin 1) := i.1
  have H := h 1 _ (hX.submatrix e)
  exact H.submatrix (fun j => (j,0))

section Instrument
variable [DecidableEq I] {O : Ω → Type} [∀ o, Fintype (O o)] [∀ o, DecidableEq (O o)]

lemma incoming (A : QuantumInstrument I O) (X : Op I) (hX : X.PosSemidef) :
    (∫⁻ o, mass (applySuper (A.branch o) X) ∂A.base) = mass X := by
  have he := ofReal_integral_eq_lintegral_ofReal (A.integrableMass X hX)
    (Filter.Eventually.of_forall (fun o => tr_nn _ (positive _ (A.completelyPositive o) X hX)))
  rw [A.normalized X hX] at he
  exact he.symm

lemma bellman (A : QuantumInstrument I O) (X : Op I) (hX : X.PosSemidef)
    (F G H : Ω → ℝ≥0∞) (k : ℝ) (h : ∀ o, F o + G o ≤ mass (applySuper (A.branch o) X) +
      ENNReal.ofReal k * H o) :
    (∫⁻ o, F o ∂A.base) + (∫⁻ o, G o ∂A.base) ≤
    mass X + ENNReal.ofReal k * (∫⁻ o, H o ∂A.base) := by
  refine (le_lintegral_add F G).trans ((lintegral_mono h).trans ?_)
  have hm : AEMeasurable (fun o => mass (applySuper (A.branch o) X)) A.base :=
    (A.integrableMass X hX).aemeasurable.ennreal_ofReal
  rw [lintegral_add_left' hm, incoming A X hX, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Instrument

def weighted (X : ι → Op I) (w : ι → ℝ) : Op I := ∑ i, w i • X i

lemma tr_weighted (X : ι → Op I) (w : ι → ℝ) :
    (weighted X w).trace.re = ∑ i, w i * (X i).trace.re := by
  simp [weighted, Matrix.trace_sum, Complex.re_sum]

omit [Fintype I] in
lemma weight_pos (X : ι → Op I) (w : ι → ℝ) (hx : ∀ i, (X i).PosSemidef)
    (hw : ∀ i, 0 ≤ w i) : (weighted X w).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (hx i).smul (hw i)

lemma push_weight (S : Super I J) (X : ι → Op I) (w : ι → ℝ) :
    applySuper S (weighted X w) = weighted (fun i => applySuper S (X i)) w := by
  change applyM S (weighted X w) = weighted (fun i => applyM S (X i)) w
  simp [weighted]

lemma push_sum (S : Super I J) (X : ι → Op I) :
    applySuper S (∑ i, X i) = ∑ i, applySuper S (X i) :=
  map_sum (applyM S) X _

lemma value_bound (X : ι → Op I) (w : ι → ℝ) (hx : ∀ i, (X i).PosSemidef)
    (hw : ∀ i, 0 ≤ w i) :
    mass (∑ i, X i) ≤ mass (weighted X (phi ∘ w)) ∧
      mass (weighted X w) ≤ mass (weighted X (phi ∘ w)) := by
  unfold mass
  rw [tr_weighted, tr_weighted, Matrix.trace_sum, Complex.re_sum]
  constructor
  · exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
      le_mul_of_one_le_left (tr_nn _ (hx i)) (phi_bounds _ (hw i)).1)
  · exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (phi_bounds _ (hw i)).2 (tr_nn _ (hx i)))

def feeUpTo (p : OpenProtocol n Ω) (g : Super (Qubits n) (Qubits n)) (f : ℝ → ℝ) :
    (q : ℕ) → (h : List Ω) → Op (Qubits n × Fin (p.memory h)) → ℝ≥0∞
  | 0, _, _ => 0
  | q + 1, h, ρ => if p.stop h then 0 else
      ENNReal.ofReal (f (p.duration h) * ρ.trace.re) +
      ∫⁻ o, feeUpTo p g f q (h ++ [o])
        (applySuper ((p.instrument h).branch o)
          (tensorId (evolution g (p.duration h)) ρ)) ∂(p.instrument h).base

attribute [local instance] Classical.propDecidable

def win (p : OpenProtocol n Ω) (g : Super (Qubits n) (Qubits n)) (B : List Ω → Prop) :
    (q : ℕ) → (h : List Ω) → Op (Qubits n × Fin (p.memory h)) → ℝ≥0∞
  | 0, h, X => if p.stop h then (if B h then mass X else 0) else 0
  | q + 1, h, X => if p.stop h then (if B h then mass X else 0) else
      ∫⁻ o, win p g B q (h ++ [o])
        (applySuper ((p.instrument h).branch o)
          (tensorId (evolution g (p.duration h)) X)) ∂(p.instrument h).base

def report (p : OpenProtocol n Ω) (B : List Ω → Prop) : OpenProtocol n Ω := by
  classical
  exact { p with effect := fun h => if B h then 1 else 0 }

lemma win_eq (p : OpenProtocol n Ω) (B : List Ω → Prop)
    (g : Super (Qubits n) (Qubits n)) (q : ℕ) (h : List Ω)
    (X : Op (Qubits n × Fin (p.memory h))) :
    decideUpTo (report p B) g true q h X = win p g B q h X := by
  induction q generalizing h with
  | zero =>
    simp only [report, decideUpTo, win]
    split
    · change ENNReal.ofReal (((if B h then 1 else 0 : Op (Qubits n × Fin (p.memory h))) * X).trace.re) = _
      split <;> simp [mass]
    · rfl
  | succ q ih =>
    simp only [report, decideUpTo, win]
    split
    · change ENNReal.ofReal (((if B h then 1 else 0 : Op (Qubits n × Fin (p.memory h))) * X).trace.re) = _
      split <;> simp [mass]
    · exact lintegral_congr (fun o => ih (h ++ [o]) _)

lemma terminal (p : OpenProtocol n Ω) (B D : List Ω → Prop) (hsep : ∀ h, B h → ¬D h)
    (g g' : Super (Qubits n) (Qubits n)) (q : ℕ) (h : List Ω) (hs : p.stop h)
    (X : ι → Op (Qubits n × Fin (p.memory h))) (w : ι → ℝ)
    (hx : ∀ i, (X i).PosSemidef) (hw : ∀ i, 0 ≤ w i) :
    win p g B q h (∑ i, X i) +
      win p g' D q h (weighted X w) ≤ mass (weighted X (phi ∘ w)) := by
  classical
  have he := value_bound X w hx hw
  by_cases hb : B h
  · cases q <;> simpa [win, hs, hb, hsep h hb] using he.1
  · by_cases hd : D h
    · cases q <;> simpa [win, hs, hb, hd] using he.2
    · cases q <;> simp [win, hs, hb, hd]

end LocalTesting


namespace LocalTesting
open ReflectProb ReflectChan
variable {n : ℕ} {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]

def Increment (x y κ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∃ r : Bool → ℝ, (∀ b, 0 ≤ r b) ∧ (∀ b, prob y t b = r b * prob x t b) ∧
    ∀ w : ℝ, 0 ≤ w → (∑ b, prob x t b * phi (w*r b)) ≤ phi w + κ * f t

lemma step (a : Pauli n) (ha : weight a = 1)
    (x y t κ : ℝ) (f : ℝ → ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (hf : 0 ≤ f t) (hi : Increment x y κ f)
    (X : ι → Op (Qubits n × α)) (w : ι → ℝ)
    (hX : ∀ i, (X i).PosSemidef) (hw : ∀ i, 0 ≤ w i) :
    ∃ (Y : ι × Bool → Op (Qubits n × α)) (v : ι × Bool → ℝ),
      (∀ i, (Y i).PosSemidef) ∧ (∀ i, 0 ≤ v i) ∧
      tensorId (evolution (gen (spec a x)) t) (∑ i, X i) = (∑ i, Y i) ∧
      tensorId (evolution (gen (spec a y)) t) (weighted X w) = weighted Y v ∧
      mass (weighted Y (phi ∘ v)) ≤ mass (weighted X (phi ∘ w)) +
        ENNReal.ofReal κ * ENNReal.ofReal (f t * (∑ i, X i).trace.re) := by
  obtain ⟨r, hr, hq, hh⟩ := hi t ht
  let Y (i : ι × Bool) := prob x t i.2 • flip a i.2 (X i.1)
  let v (i : ι × Bool) := w i.1 * r i.2
  refine ⟨Y, v, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (flip_psd a i.2 _ (hX i.1)).smul (prob_nonneg hx ht i.2)
  · exact fun i => mul_nonneg (hw _) (hr _)
  · rw [Fintype.sum_prod_type]
    change liftM _ _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => reflect a ha x t (X i))
  · change liftM _ _ = _
    unfold weighted
    rw [map_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change w i • tensorId (evolution (gen (spec a y)) t) (X i) = _
    rw [reflect a ha, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun b _ => by simp [Y, v, hq b, smul_smul, mul_assoc])
  · have htX := tr_nn _ (Matrix.posSemidef_sum Finset.univ (fun i _ => hX i))
    have htW := tr_nn _ (weight_pos X (phi ∘ w) hX (fun i => le_trans zero_le_one
      (phi_bounds _ (hw i)).1))
    unfold mass
    rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_add htW (mul_nonneg hκ (mul_nonneg hf htX))]
    apply ENNReal.ofReal_le_ofReal
    rw [tr_weighted, tr_weighted, Matrix.trace_sum, Complex.re_sum, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa [Y, v, Matrix.trace_smul, flip_trace, add_mul, Finset.sum_mul, mul_assoc,
      mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right (hh (w i) (hw i)) (tr_nn _ (hX i))

end LocalTesting


namespace LocalTesting
open ReflectProb ReflectChan
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma comparison (a : Pauli n) (ha : weight a = 1)
    (x y κ : ℝ) (f : ℝ → ℝ) (hx : 0 ≤ x) (hκ : 0 ≤ κ)
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t) (hi : Increment x y κ f)
    (p : OpenProtocol n Ω) (hp : ∀ h, 0 ≤ p.duration h)
    (B D : List Ω → Prop) (hsep : ∀ h, B h → ¬D h) (q : ℕ) :
    ∀ (h : List Ω) {ι : Type} [Fintype ι]
      (X : ι → Op (Qubits n × Fin (p.memory h))) (w : ι → ℝ),
      (∀ i, (X i).PosSemidef) → (∀ i, 0 ≤ w i) →
      win p (gen (spec a x)) B q h (∑ i, X i) +
        win p (gen (spec a y)) D q h (weighted X w) ≤
      mass (weighted X (phi ∘ w)) +
        ENNReal.ofReal κ * feeUpTo p (gen (spec a x)) f q h (∑ i, X i) := by
  induction q with
  | zero =>
    intro h ι _ X w hX hw
    by_cases hs : p.stop h
    · exact (terminal p B D hsep _ _ _ h hs X w hX hw).trans le_self_add
    · simp [win, hs]
  | succ q ih =>
    intro h ι _ X w hX hw
    by_cases hs : p.stop h
    · exact (terminal p B D hsep _ _ _ h hs X w hX hw).trans le_self_add
    obtain ⟨Y, v, hY, hv, he, he', hm⟩ := step a ha x y _ κ f hx (hp h) hκ
      (hf _ (hp h)) hi X w hX hw
    rw [win, win, feeUpTo, if_neg hs, if_neg hs, if_neg hs, mul_add, ← add_assoc, he, he']
    have hy := weight_pos Y (phi ∘ v) hY (fun i => le_trans zero_le_one (phi_bounds _ (hv i)).1)
    refine le_trans ?_ (add_le_add hm le_rfl)
    apply bellman (p.instrument h) _ hy
    intro o
    rw [push_sum, push_weight, push_weight]
    exact ih (h ++ [o]) (fun i => applySuper ((p.instrument h).branch o) (Y i)) v
      (fun i => positive _ ((p.instrument h).completelyPositive o) _ (hY i)) hv

lemma initial (a : Pauli n) (ha : weight a = 1)
    (x y κ : ℝ) (f : ℝ → ℝ) (hx : 0 ≤ x) (hκ : 0 ≤ κ)
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t) (hi : Increment x y κ f)
    (p : OpenProtocol n Ω) (hp : ∀ h, 0 ≤ p.duration h) (hd : IsDensity p.initial)
    (B D : List Ω → Prop) (hsep : ∀ h, B h → ¬D h) (q : ℕ) :
    win p (gen (spec a x)) B q [] p.initial +
      win p (gen (spec a y)) D q [] p.initial ≤
    ENNReal.ofReal (5/4) + ENNReal.ofReal κ * feeUpTo p (gen (spec a x)) f q [] p.initial := by
  have h := comparison a ha x y κ f hx hκ hf hi p hp B D hsep q [] (fun _ : Unit => p.initial)
    (fun _ => 1) (fun _ => hd.1) (fun _ => zero_le_one)
  have hp1 : phi 1 = 5 / 4 := by norm_num [ReflectProb.phi]
  simpa [weighted, hp1, Function.comp, mass, hd.2] using h

end LocalTesting

namespace LocalTesting
open ReflectProb ReflectChan
variable {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma increments (Λ ε : ℝ) (hΛ : 0 < Λ) (he : 0 < ε) :
    Increment (Λ/8) (Λ/8 + 3*ε) (2000 * (ε^2/Λ^2)) (fun _ => 1) ∧
    Increment (Λ/8) (Λ/8 + 3*ε) (2000 * (ε^2/Λ)) id := by
  constructor <;> intro t ht <;>
    obtain ⟨_, _, r, hr, hq, hh⟩ := tilt Λ ε t hΛ he ht <;>
    refine ⟨r, hr, hq, fun w hw => ?_⟩
  · simpa using (hh w hw).1
  · exact (hh w hw).2

lemma witnesses (a : Pauli n) (ha : weight a = 1) (hk : 1 ≤ k)
    (Λ ε : ℝ) (hΛ : 0 < Λ) (he : 0 < ε) (he' : ε ≤ Λ/16) :
    let c := spec a (Λ/8)
    let d := spec a (Λ/8 + 3*ε)
    (IsLindbladCoeffs c ∧ IsKLocal k c ∧ LocalStrengthLE c Λ) ∧
    (IsLindbladCoeffs d ∧ IsKLocal k d ∧ LocalStrengthLE d Λ) ∧
    ∀ x, CoeffClose k ε x c → ¬CoeffClose k ε x d := by
  intro c d
  obtain ⟨hc, hc', hc'', h1⟩ := valid a ha hk (Λ/8) Λ (by positivity) (by linarith)
  obtain ⟨hd, hd', hd'', h2⟩ := valid a ha hk (Λ/8+3*ε) Λ (by positivity) (by linarith)
  refine ⟨⟨hc,hc',hc''⟩, ⟨hd,hd',hd''⟩, ?_⟩
  intro x hx hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [weight, support] at ha
  have hm : (a,a) ∈ Gammak n k := by
    have h : pairWeight a a = 1 := by simpa [pairWeight, pairSupport, weight] using ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ha0, h.ge, h.le.trans hk⟩
  have htri := (norm_sub_le_norm_sub_add_norm_sub (d.γ a a) (x.γ a a) (c.γ a a))
  rw [norm_sub_rev (d.γ a a) (x.γ a a)] at htri
  have h := htri.trans (add_le_add (hy.2 _ hm) (hx.2 _ hm))
  unfold c d at h
  rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).2]

end LocalTesting


namespace LocalTesting
open ReflectProb ReflectChan
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def closeAt (p : Protocol n Ω) : OpenProtocol n Ω :=
  ⟨fun h => decide (h.length = p.queries), p.memory, p.initial, p.duration, p.instrument, p.effect⟩

lemma bounded_win (p : Protocol n Ω) (B : List Ω → Prop) (g : Super (Qubits n) (Qubits n))
    (q : ℕ) (h : List Ω) (X : Op (Qubits n × Fin (p.memory h))) (hh : h.length + q = p.queries) :
    runOutcome ((report (closeAt p) B).toProtocol p.queries) g true q h X =
      win (closeAt p) g B q h X := by
  classical
  induction q generalizing h with
  | zero =>
    have he : (closeAt p).stop h := decide_eq_true (by simpa using hh)
    simp only [report, OpenProtocol.toProtocol, runOutcome, win, if_pos he]
    change ENNReal.ofReal (((if B h then 1 else 0 : Op (Qubits n × Fin (p.memory h))) * X).trace.re) = _
    split <;> simp [mass]
    rfl
  | succ q ih =>
    have he : (closeAt p).stop h ≠ true := by simp [closeAt]; omega
    simp only [report, OpenProtocol.toProtocol, runOutcome, win, if_neg he]
    exact lintegral_congr (fun o => ih (h ++ [o]) _ (by simp; omega))

lemma success_fixed (p : Protocol n Ω) (est : List Ω → Coeffs n)
    (k : ℕ) (ε : ℝ) (c : Coeffs n) :
    learnSuccess p est k ε c =
      win (closeAt p) (gen c) (fun h => CoeffClose k ε (est h) c) p.queries [] p.initial :=
  bounded_win p (fun h => CoeffClose k ε (est h) c) (gen c) p.queries [] p.initial (by simp)

def spent (p : Protocol n Ω) (f : ℝ → ℝ) (h : List Ω) :=
  ∑ j ∈ Finset.range h.length, f (p.duration (h.take j))

lemma spent_succ (p : Protocol n Ω) (f : ℝ → ℝ) (h : List Ω) (o : Ω) :
    spent p f (h ++ [o]) = spent p f h + f (p.duration h) := by
  unfold spent
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
    List.take_append_of_le_length le_rfl, List.take_length]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => by
    rw [List.take_append_of_le_length (Finset.mem_range.mp hj).le])

lemma spend_one {I : Type} [Fintype I] [DecidableEq I]
    {O : Ω → Type} [∀ o, Fintype (O o)] [∀ o, DecidableEq (O o)]
    (A : QuantumInstrument I O) (X : Op I) (hX : X.PosSemidef)
    (F : Ω → ℝ≥0∞) (u v : ℝ) (h : ∀ o, F o + ENNReal.ofReal u * mass (applySuper (A.branch o) X) ≤
        ENNReal.ofReal v * mass (applySuper (A.branch o) X)) :
    (∫⁻ o, F o ∂A.base) + ENNReal.ofReal u * mass X ≤ ENNReal.ofReal v * mass X := by
  have he := (le_lintegral_add _ _).trans (lintegral_mono (μ := A.base) h)
  rwa [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    incoming A X hX] at he

lemma preserve {α : Type} [Fintype α] [DecidableEq α]
    (a : Pauli n) (ha : weight a = 1) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (X : Op (Qubits n × α)) (hX : X.PosSemidef) :
    let Y := tensorId (evolution (gen (spec a x)) t) X
    Y.PosSemidef ∧ mass Y = mass X := by
  dsimp only
  rw [reflect a ha]
  constructor
  · exact Matrix.posSemidef_sum _ fun b _ => (flip_psd a b X hX).smul (prob_nonneg hx ht b)
  · simp only [mass, Matrix.trace_sum, Matrix.trace_smul, flip_trace, ← Finset.sum_smul,
      prob_sum, one_smul]

lemma prepaid (p : Protocol n Ω) (hp : Admissible p) (a : Pauli n) (ha : weight a = 1)
    (x : ℝ) (hx : 0 ≤ x) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → 0 ≤ f t)
    (T : ℝ) (hT : ∀ z, List.length z = p.queries → spent p f z ≤ T)
    (q : ℕ) (h : List Ω) (X : Op (Qubits n × Fin (p.memory h)))
    (hX : X.PosSemidef) (hh : h.length + q = p.queries) :
    feeUpTo (closeAt p) (gen (spec a x)) f q h X +
      ENNReal.ofReal (spent p f h) * mass X ≤ ENNReal.ofReal T * mass X := by
  induction q generalizing h with
  | zero =>
    have he := ENNReal.ofReal_le_ofReal (hT h (by simpa using hh))
    simp only [feeUpTo, zero_add]
    exact mul_le_mul_left he _
  | succ q ih =>
    let Y := tensorId (evolution (gen (spec a x)) (p.duration h)) X
    obtain ⟨hY, hmass⟩ := preserve a ha x (p.duration h) hx (hp.forward h) X hX
    let F (o : Ω) := feeUpTo (closeAt p) (gen (spec a x)) f q (h ++ [o])
      (applySuper ((p.instrument h).branch o) Y)
    have hr := spend_one (p.instrument h) Y hY F (spent p f h + f (p.duration h)) T (by
      intro o
      rw [← spent_succ p f h o]
      exact ih (h ++ [o]) _ (positive _ ((p.instrument h).completelyPositive o) _ hY)
        (by simp; omega))
    have he : (closeAt p).stop h ≠ true := by simp [closeAt]; omega
    have hs : 0 ≤ spent p f h := Finset.sum_nonneg fun _ _ => hf _ (hp.forward _)
    have ht := hf _ (hp.forward h)
    rw [show mass Y = mass X from hmass, ENNReal.ofReal_add hs ht, add_mul] at hr
    simp only [feeUpTo, if_neg he]
    change ENNReal.ofReal (f (p.duration h) * X.trace.re) + (∫⁻ o, F o ∂(p.instrument h).base) +
      ENNReal.ofReal (spent p f h) * mass X ≤ _
    rw [ENNReal.ofReal_mul ht, add_comm _ (∫⁻ o, F o ∂(p.instrument h).base), add_assoc,
      add_comm (ENNReal.ofReal (f (p.duration h)) * _)]
    exact hr

end LocalTesting

namespace LocalTesting
open ReflectChan
variable {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma lower_fixed (hk : 1 ≤ k) (hn : 1 ≤ n) (Λ ε : ℝ)
    (hΛ : 0 < Λ) (he : 0 < ε) (he' : ε ≤ Λ/16)
    (p : Protocol n Ω) (est : List Ω → Coeffs n) (hp : Admissible p)
    (hall : ∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
      (2 / 3 : ℝ≥0∞) ≤ learnSuccess p est k ε c)
    (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hi : Increment (Λ/8) (Λ/8 + 3*ε) (2000 * R) f)
    (T : ℝ) (hT : ∀ z, List.length z = p.queries → spent p f z ≤ T) :
    ENNReal.ofReal ((1/24000)/R) ≤ ENNReal.ofReal T := by
  obtain ⟨a,ha⟩ := exists_label n hn
  let c := spec a (Λ/8)
  let d := spec a (Λ/8 + 3*ε)
  obtain ⟨hc,hd,hsep⟩ := witnesses a ha hk Λ ε hΛ he he'
  have h1 := hall c hc.1 hc.2.1 hc.2.2
  have h2 := hall d hd.1 hd.2.1 hd.2.2
  rw [success_fixed] at h1 h2
  have h := initial a ha (Λ/8) (Λ/8 + 3*ε) (2000 * R) f (by positivity)
    (by positivity) hf hi (closeAt p) hp.forward hp.initialDensity
    (fun z => CoeffClose k ε (est z) c) (fun z => CoeffClose k ε (est z) d)
    (fun z => hsep (est z)) p.queries
  have hfee := prepaid p hp a ha (Λ/8) (by positivity) f hf T hT p.queries []
    p.initial hp.initialDensity.1 (by simp)
  rw [show spent p f [] = 0 by simp [spent], show mass p.initial = 1 by
    simp [mass, hp.initialDensity.2], ENNReal.ofReal_zero, zero_mul, add_zero, mul_one] at hfee
  exact bound_cost R hR _ (((add_le_add h1 h2).trans h).trans
    (add_le_add le_rfl (mul_le_mul_right hfee _)))

end LocalTesting

open LocalTesting
theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∀ Λ ε : ℝ, 0 < Λ → 0 < ε → ε ≤ Λ / 16 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (p : Protocol n Ω) (est : List Ω → Coeffs n) (T : ℝ),
        Admissible p → EstMeasurable est → TimeAtMost p T →
        (∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
          (2 / 3 : ℝ≥0∞) ≤ learnSuccess p est k ε c) →
        c₀ * Λ / ε ^ 2 ≤ T := by
  refine ⟨1/24000, by norm_num, ?_⟩
  intro k n hk hn Λ ε hΛ he he' Ω _ p est T hp _ hT hall
  apply bound_real Λ ε hΛ he T hT.1
  apply lower_fixed hk hn Λ ε hΛ he he' p est hp hall _ (by positivity)
    id (fun _ ht => ht) (increments Λ ε hΛ he).2
  intro z hz
  simpa [spent, hz] using hT.2 z hz

end
