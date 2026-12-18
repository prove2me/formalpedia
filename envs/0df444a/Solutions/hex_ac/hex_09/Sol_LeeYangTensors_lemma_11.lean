-- Prove2me | solution 1 for LeeYangTensors.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:30:24.258154+00:00
-- url     : https://prove2.me/submissions/6a85a1c0-6818-4349-917f-a087dbfea125

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Definitions.hex_1c.hex_bb.Def_LeeYangTensors_Hamiltonians

open LeeYangTensors

namespace P2M_LY11

lemma alpha_pos (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu) (hlm : lam + mu ≤ 1) (x y z : ℂ)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) : 0 < ‖(1 : ℂ) + lam * x * z + mu * x * y‖ := by
  have ha0 := norm_nonneg x
  have hs : ‖(lam : ℂ) * x * z + mu * x * y‖ < 1 := by
    have e1 : lam * ‖x‖ * ‖z‖ ≤ lam * ‖x‖ * 1 :=
      mul_le_mul_of_nonneg_left hz.le (mul_nonneg hl ha0)
    have e2 : mu * ‖x‖ * ‖y‖ ≤ mu * ‖x‖ * 1 :=
      mul_le_mul_of_nonneg_left hy.le (mul_nonneg hm ha0)
    have e3 : (lam + mu) * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hlm ha0
    calc ‖(lam : ℂ) * x * z + mu * x * y‖ ≤ ‖(lam : ℂ) * x * z‖ + ‖(mu : ℂ) * x * y‖ := norm_add_le _ _
      _ = lam * ‖x‖ * ‖z‖ + mu * ‖x‖ * ‖y‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hm]
      _ < 1 := by linarith
  have h2 := norm_sub_norm_le (1 : ℂ) (-((lam : ℂ) * x * z + mu * x * y))
  rw [norm_neg, sub_neg_eq_add, norm_one, ← add_assoc] at h2
  linarith

lemma core (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu) (hlm : lam + mu ≤ 1) (x y z w : ℂ)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 + x * y * z * w + lam * (x * z + y * w) + mu * (x * y + z * w) ≠ 0 := by
  set α : ℂ := 1 + lam * x * z + mu * x * y with hα
  set β : ℂ := x * y * z + lam * y + mu * z with hβ
  have hP : 1 + x * y * z * w + lam * (x * z + y * w) + mu * (x * y + z * w) = α + w * β := by
    rw [hα, hβ]; ring
  set a := ‖x‖ with ha
  set b := ‖y‖ with hb
  set c := ‖z‖ with hc
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have hD : Complex.normSq α - Complex.normSq β =
      1 - a^2 * b^2 * c^2 + lam^2 * (a^2 * c^2 - b^2) + mu^2 * (a^2 * b^2 - c^2) +
        2 * lam * (1 - b^2) * (x * z).re + 2 * mu * (1 - c^2) * (x * y).re -
        2 * lam * mu * (1 - a^2) * (y * (starRingEnd ℂ) z).re := by
    rw [ha, hb, hc, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [hα, hβ, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h1 : -(a * c) ≤ (x * z).re := by
    have := Complex.abs_re_le_norm (x * z)
    rw [norm_mul] at this
    linarith [neg_abs_le (x * z).re]
  have h2 : -(a * b) ≤ (x * y).re := by
    have := Complex.abs_re_le_norm (x * y)
    rw [norm_mul] at this
    linarith [neg_abs_le (x * y).re]
  have h3 : (y * (starRingEnd ℂ) z).re ≤ b * c := by
    have := Complex.re_le_norm (y * (starRingEnd ℂ) z)
    rwa [norm_mul, Complex.norm_conj] at this
  have hb1 : b ^ 2 ≤ 1 := by
    have : b ≤ 1 := hy.le
    calc b ^ 2 = b * b := sq b
      _ ≤ 1 * 1 := mul_le_mul this this hb0 zero_le_one
      _ = 1 := one_mul 1
  have hc1 : c ^ 2 ≤ 1 := by
    have : c ≤ 1 := hz.le
    calc c ^ 2 = c * c := sq c
      _ ≤ 1 * 1 := mul_le_mul this this hc0 zero_le_one
      _ = 1 := one_mul 1
  have ha1 : a ^ 2 ≤ 1 := by
    have : a ≤ 1 := hx.le
    calc a ^ 2 = a * a := sq a
      _ ≤ 1 * 1 := mul_le_mul this this ha0 zero_le_one
      _ = 1 := one_mul 1
  have hE : Complex.normSq α - Complex.normSq β ≥
      1 - a^2 * b^2 * c^2 + lam^2 * (a^2 * c^2 - b^2) + mu^2 * (a^2 * b^2 - c^2) -
        2 * lam * (1 - b^2) * (a * c) - 2 * mu * (1 - c^2) * (a * b) -
        2 * lam * mu * (1 - a^2) * (b * c) := by
    rw [hD]
    have k1 : 0 ≤ 2 * lam * (1 - b^2) :=
      mul_nonneg (mul_nonneg zero_le_two hl) (sub_nonneg.mpr hb1)
    have k2 : 0 ≤ 2 * mu * (1 - c^2) :=
      mul_nonneg (mul_nonneg zero_le_two hm) (sub_nonneg.mpr hc1)
    have k3 : 0 ≤ 2 * lam * mu * (1 - a^2) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hl) hm) (sub_nonneg.mpr ha1)
    have p1 := mul_le_mul_of_nonneg_left h1 k1
    have p2 := mul_le_mul_of_nonneg_left h2 k2
    have p3 := mul_le_mul_of_nonneg_left h3 k3
    linarith
  have ha' : a < 1 := hx
  have hb' : b < 1 := hy
  have hc' : c < 1 := hz
  have F1 : 0 ≤ (1 - lam - mu) * (1 + a * b * c) + lam * (1 - b) * (1 - a * c) +
      mu * (1 - c) * (1 - a * b) := by
    have e1 : 0 ≤ 1 - a * c := by nlinarith
    have e2 : 0 ≤ 1 - a * b := by nlinarith
    have e3 : 0 ≤ 1 - lam - mu := by linarith
    have e4 : 0 ≤ 1 + a * b * c := by positivity
    have := mul_nonneg e3 e4
    have := mul_nonneg (mul_nonneg hl (by linarith : (0:ℝ) ≤ 1 - b)) e1
    have := mul_nonneg (mul_nonneg hm (by linarith : (0:ℝ) ≤ 1 - c)) e2
    linarith
  have F2 : 0 ≤ (1 - lam - mu) * (1 - a * b * c) + lam * (1 + b) * (1 - a * c) +
      mu * (1 + c) * (1 - a * b) := by
    have e1 : 0 ≤ 1 - a * c := by nlinarith
    have e2 : 0 ≤ 1 - a * b := by nlinarith
    have e3 : 0 ≤ 1 - lam - mu := by linarith
    have e4 : 0 ≤ 1 - a * b * c := by
      have : a * b ≤ 1 := by nlinarith
      have : a * b * c ≤ 1 := by nlinarith [mul_nonneg ha0 hb0]
      linarith
    have := mul_nonneg e3 e4
    have := mul_nonneg (mul_nonneg hl (by linarith : (0:ℝ) ≤ 1 + b)) e1
    have := mul_nonneg (mul_nonneg hm (by linarith : (0:ℝ) ≤ 1 + c)) e2
    linarith
  have hEprod : 1 - a^2 * b^2 * c^2 + lam^2 * (a^2 * c^2 - b^2) + mu^2 * (a^2 * b^2 - c^2) -
        2 * lam * (1 - b^2) * (a * c) - 2 * mu * (1 - c^2) * (a * b) -
        2 * lam * mu * (1 - a^2) * (b * c) =
      ((1 - lam - mu) * (1 + a * b * c) + lam * (1 - b) * (1 - a * c) + mu * (1 - c) * (1 - a * b)) *
      ((1 - lam - mu) * (1 - a * b * c) + lam * (1 + b) * (1 - a * c) + mu * (1 + c) * (1 - a * b)) := by
    ring
  have hnn : Complex.normSq β ≤ Complex.normSq α := by
    have := mul_nonneg F1 F2
    rw [← hEprod] at this
    linarith
  have hnorm : ‖β‖ ≤ ‖α‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hnn
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnn
  have hαpos : 0 < ‖α‖ := by
    rw [hα]; exact alpha_pos lam mu hl hm hlm x y z hx hy hz
  rw [hP]
  intro h0
  have : ‖α‖ ≤ ‖w‖ * ‖β‖ := by
    have : α = -(w * β) := by linear_combination h0
    rw [this, norm_neg, norm_mul]
  have hw0 := norm_nonneg w
  have : ‖w‖ * ‖β‖ ≤ ‖w‖ * ‖α‖ := mul_le_mul_of_nonneg_left hnorm hw0
  have : ‖w‖ * ‖α‖ < 1 * ‖α‖ := mul_lt_mul_of_pos_right hw hαpos
  linarith

lemma exp_idem {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (hK : K * K = K) (a : ℂ) :
    NormedSpace.exp (a • K) = 1 + (Complex.exp a - 1) • K := by
  have hKpow : ∀ k : ℕ, K ^ (k + 1) = K := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hK]
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹) • (a • K) ^ n =
      (((n.factorial : ℂ)⁻¹) * a ^ n) • K + (if n = 0 then (1 - K) else 0) := by
    intro n
    rcases n with _ | k
    · simp
    · rw [smul_pow, hKpow, if_neg (Nat.succ_ne_zero k), add_zero, smul_smul]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simp only [hterm]
  have hsc : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) * a ^ n := by
    have := NormedSpace.expSeries_summable' (𝕂 := ℂ) a
    simpa [smul_eq_mul] using this
  have hs1 : Summable fun n : ℕ => (((n.factorial : ℂ)⁻¹) * a ^ n) • K := hsc.smul_const K
  have hs2 : Summable fun n : ℕ => (if n = 0 then (1 - K) else 0) := (hasSum_ite_eq 0 (1 - K)).summable
  rw [hs1.tsum_add hs2, hsc.tsum_smul_const, tsum_ite_eq]
  have he : ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * a ^ n = Complex.exp a := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simp [smul_eq_mul]
  rw [he, sub_smul, one_smul]
  abel

lemma conj_phiS (s : ℝ) (b : Fin 2 × Fin 2) : (starRingEnd ℂ) (phiS s b) = phiS s b := by
  unfold phiS
  split_ifs <;> simp

/-- The two-qubit projector on qubits 0, 1. -/
noncomputable def Mm (s : ℝ) : QubitMatrix 2 := onPair (0 : Fin 2) 1 (phiProj s)

lemma Mm_apply (s : ℝ) (x y : Fin 2 → Fin 2) : Mm s x y = phiS s (x 0, x 1) * phiS s (y 0, y 1) := by
  unfold Mm onPair phiProj
  rw [Matrix.of_apply, if_pos, Matrix.of_apply, conj_phiS]
  intro k h0 h1
  fin_cases k <;> simp_all

lemma sum_phi_sq (s : ℝ) : ∑ t : Fin 2 → Fin 2, phiS s (t 0, t 1) * phiS s (t 0, t 1) = 1 + (s : ℂ) ^ 2 := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, phiS, finTwoArrowEquiv]
  ring

lemma Mm_sq (s : ℝ) : Mm s * Mm s = (1 + (s : ℂ) ^ 2) • Mm s := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Mm_apply]
  have : ∑ t : Fin 2 → Fin 2, phiS s (x 0, x 1) * phiS s (t 0, t 1) * (phiS s (t 0, t 1) * phiS s (y 0, y 1)) =
      phiS s (x 0, x 1) * phiS s (y 0, y 1) * ∑ t : Fin 2 → Fin 2, phiS s (t 0, t 1) * phiS s (t 0, t 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [this, sum_phi_sq]
  ring

lemma exp_Mm (s t : ℝ) : NormedSpace.exp ((t : ℂ) • Mm s) =
    1 + (((Real.exp (t * (1 + s ^ 2)) - 1) / (1 + s ^ 2) : ℝ) : ℂ) • Mm s := by
  have hκ : (1 + (s : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + s ^ 2 := by positivity
    exact_mod_cast this.ne'
  set K := (1 + (s : ℂ) ^ 2)⁻¹ • Mm s with hKdef
  have hK : K * K = K := by
    rw [hKdef, smul_mul_smul_comm, Mm_sq, smul_smul]
    congr 1
    field_simp
  have e1 : (t : ℂ) • Mm s = ((t : ℂ) * (1 + (s : ℂ) ^ 2)) • K := by
    rw [hKdef, smul_smul, mul_assoc, mul_inv_cancel₀ hκ, mul_one]
  rw [e1, exp_idem K hK, hKdef, smul_smul]
  congr 2
  push_cast
  rw [div_eq_mul_inv]

lemma sum4 (f : (Fin 4 → Fin 2) → ℂ) :
    ∑ w, f w = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f ![a, b, c, d] := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun b => ?_
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun d => ?_
  rw [Fintype.sum_unique]
  rfl

lemma gen_formula (s : ℝ) (c : ℂ) (z : Fin (2 + 2) → ℂ) :
    genPoly (opTensor (1 + c • Mm s)) z =
      (1 + z 0 * z 2) * (1 + z 1 * z 3) + c * (1 + s * z 0 * z 1) * (1 + s * z 2 * z 3) := by
  have hψ : ∀ w : Fin (2 + 2) → Fin 2, opTensor (1 + c • Mm s) w =
      (if w 0 = w 2 ∧ w 1 = w 3 then 1 else 0) + c * (phiS s (w 0, w 1) * phiS s (w 2, w 3)) := by
    intro w
    unfold opTensor
    rw [Matrix.add_apply, Matrix.smul_apply, Mm_apply, Matrix.one_apply, smul_eq_mul]
    congr 1
    · congr 1
      apply propext
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i
        · exact h0
        · exact h1
  unfold genPoly
  simp only [hψ]
  rw [sum4]
  simp [Fin.sum_univ_two, Fin.prod_univ_four, phiS]
  ring

lemma ham_eq (s : ℝ) : eprLikeHam (⊤ : SimpleGraph (Fin 2)) s = -Mm s := by
  unfold eprLikeHam
  congr 1
  rw [Finset.sum_eq_single ((0 : Fin 2), (1 : Fin 2))]
  · rfl
  · intro b hb hne
    exfalso
    have hb' : b ∈ Finset.univ.filter
        (fun p : Fin 2 × Fin 2 => p.1 < p.2 ∧ (⊤ : SimpleGraph (Fin 2)).Adj p.1 p.2) := by
      unfold edgePairs at hb
      convert hb
    obtain ⟨h1, _⟩ := (Finset.mem_filter.mp hb').2
    apply hne
    obtain ⟨b1, b2⟩ := b
    fin_cases b1 <;> fin_cases b2 <;> simp_all
  · intro h
    exfalso
    apply h
    have : ((0 : Fin 2), (1 : Fin 2)) ∈ Finset.univ.filter
        (fun p : Fin 2 × Fin 2 => p.1 < p.2 ∧ (⊤ : SimpleGraph (Fin 2)).Adj p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by simp⟩
    unfold edgePairs
    convert this

lemma expNeg_eq (s β : ℝ) : expNeg β (eprLikeHam (⊤ : SimpleGraph (Fin 2)) s) =
    1 + (((Real.exp (β * (1 + s ^ 2)) - 1) / (1 + s ^ 2) : ℝ) : ℂ) • Mm s := by
  unfold expNeg
  rw [ham_eq, smul_neg, neg_smul, neg_neg]
  exact exp_Mm s β

end P2M_LY11

open P2M_LY11

theorem solution (s β : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 ≤ β) (r : ℝ)
    (hr : r = ((1 + s ^ 2 * Real.exp (-β * (1 + s ^ 2)))
        / (s ^ 2 + Real.exp (-β * (1 + s ^ 2)))) ^ ((1 : ℝ) / 4)) :
    IsLY r (opTensor (expNeg β (eprLikeHam (⊤ : SimpleGraph (Fin 2)) s))) ∧
      (0 < β → 1 < r) ∧
      ∀ r' : ℝ, r < r' → ¬ IsLY r' (opTensor (expNeg β (eprLikeHam (⊤ : SimpleGraph (Fin 2)) s))) := by
  set G := Real.exp (β * (1 + s ^ 2)) with hG
  set E := Real.exp (-β * (1 + s ^ 2)) with hE
  have hGE : G * E = 1 := by
    rw [hG, hE, ← Real.exp_add]
    have : β * (1 + s ^ 2) + -β * (1 + s ^ 2) = 0 := by ring
    rw [this, Real.exp_zero]
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  have hE0 : 0 < E := Real.exp_pos _
  have hs2 : 0 < 1 + s ^ 2 := by positivity
  set c : ℝ := (G - 1) / (1 + s ^ 2) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hs2.le
  set q : ℝ := (1 + s ^ 2 * E) / (s ^ 2 + E) with hq
  have hden : 0 < s ^ 2 + E := by positivity
  have hq0 : 0 < q := div_pos (by positivity) hden
  have hrq : r = q ^ ((1 : ℝ) / 4) := hr
  have hr0 : 0 < r := by rw [hrq]; exact Real.rpow_pos_of_pos hq0 _
  have hr4 : r ^ 4 = q := by
    rw [hrq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hqc : q * (1 + c * s ^ 2) = 1 + c := by
    rw [hq, hc]
    field_simp
    have hE' : E = 1 / G := by field_simp; linarith [hGE]
    rw [hE']
    field_simp
    ring
  -- the generating polynomial
  have hψ : opTensor (expNeg β (eprLikeHam (⊤ : SimpleGraph (Fin 2)) s)) =
      opTensor (1 + (c : ℂ) • Mm s) := by rw [expNeg_eq]
  set ρ : ℝ := r ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 * (1 + c * s ^ 2) = 1 + c := by rw [hρ, ← pow_mul, hr4, hqc]
  set lam : ℝ := ρ / (1 + c) with hlam
  set mu : ℝ := c * s * ρ / (1 + c) with hmu
  have hc1 : 0 < 1 + c := by linarith
  have hl0 : 0 ≤ lam := div_nonneg hρ0.le hc1.le
  have hm0 : 0 ≤ mu := div_nonneg (by positivity) hc1.le
  have hlm : lam + mu ≤ 1 := by
    rw [hlam, hmu, ← add_div, div_le_one hc1]
    have key : (ρ * (1 + c * s)) ^ 2 ≤ (1 + c) ^ 2 := by
      have h1 : (1 + c * s) ^ 2 ≤ (1 + c) * (1 + c * s ^ 2) := by nlinarith [sq_nonneg (1 - s)]
      have h2 : 0 < 1 + c * s ^ 2 := by positivity
      have : (ρ * (1 + c * s)) ^ 2 * (1 + c * s ^ 2) ≤ (1 + c) ^ 2 * (1 + c * s ^ 2) := by
        calc (ρ * (1 + c * s)) ^ 2 * (1 + c * s ^ 2) = (ρ ^ 2 * (1 + c * s ^ 2)) * (1 + c * s) ^ 2 := by ring
          _ = (1 + c) * (1 + c * s) ^ 2 := by rw [hρ2]
          _ ≤ (1 + c) * ((1 + c) * (1 + c * s ^ 2)) := mul_le_mul_of_nonneg_left h1 hc1.le
          _ = (1 + c) ^ 2 * (1 + c * s ^ 2) := by ring
      exact le_of_mul_le_mul_right this h2
    have := (sq_le_sq₀ (by positivity) hc1.le).mp key
    linarith
  have hlamc : (1 + c) * lam = ρ := by rw [hlam]; field_simp
  have hmuc : (1 + c) * mu = c * s * ρ := by rw [hmu]; field_simp
  -- generating polynomial in scaled variables
  have hscale : ∀ w : Fin (2 + 2) → ℂ,
      genPoly (opTensor (1 + (c : ℂ) • Mm s)) (fun a => (r : ℂ) * w a) =
        (1 + c) * (1 + w 0 * w 1 * w 2 * w 3 + lam * (w 0 * w 2 + w 1 * w 3) +
          mu * (w 0 * w 1 + w 2 * w 3)) := by
    intro w
    rw [gen_formula]
    have e1 : ((1 + c : ℝ) : ℂ) * (lam : ℂ) = (ρ : ℂ) := by exact_mod_cast hlamc
    have e2 : ((1 + c : ℝ) : ℂ) * (mu : ℂ) = (c : ℂ) * s * ρ := by exact_mod_cast hmuc
    have e3 : (ρ : ℂ) = (r : ℂ) ^ 2 := by rw [hρ]; push_cast; ring
    have e4 : (ρ : ℂ) ^ 2 * (1 + c * s ^ 2) = 1 + c := by exact_mod_cast hρ2
    push_cast at e1 e2 ⊢
    linear_combination (-(w 0 * w 2 + w 1 * w 3)) * e1 + (-(w 0 * w 1 + w 2 * w 3)) * e2 +
      (-((w 0 * w 2 + w 1 * w 3) + c * s * (w 0 * w 1 + w 2 * w 3)) -
        (r ^ 2 + ρ) * (1 + c * s ^ 2) * (w 0 * w 1 * w 2 * w 3)) * e3 +
      (w 0 * w 1 * w 2 * w 3) * e4
  refine ⟨⟨hr0, fun _ => hr0, fun z hz => ?_⟩, fun hβpos => ?_, fun r' hrr' hLY => ?_⟩
  · -- zero-freeness
    rw [hψ]
    set w : Fin (2 + 2) → ℂ := fun a => z a / r with hw
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hzw : z = fun a => (r : ℂ) * w a := by
      funext a
      rw [hw]
      exact (mul_div_cancel₀ (z a) hrC).symm
    have hwn : ∀ a, ‖w a‖ < 1 := by
      intro a
      rw [hw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_one hr0]
      exact hz a
    rw [hzw, hscale]
    exact mul_ne_zero (by exact_mod_cast hc1.ne') (core lam mu hl0 hm0 hlm _ _ _ _ (hwn 0) (hwn 1) (hwn 2) (hwn 3))
  · -- r > 1
    have hE1 : E < 1 := by
      have h0 : 0 < β * (1 + s ^ 2) := by positivity
      have h1 : Real.exp (-β * (1 + s ^ 2)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_zero] at h1
      exact h1
    have hq1 : 1 < q := by
      rw [hq, one_lt_div hden]
      have : 0 < (1 - s ^ 2) * (1 - E) := by
        apply mul_pos
        · nlinarith
        · linarith
      nlinarith
    rw [hrq]
    exact Real.one_lt_rpow hq1 (by norm_num)
  · -- maximality
    rw [hψ] at hLY
    obtain ⟨_, _, hzf⟩ := hLY
    set κ := lam + mu with hκ
    have hκ0 : 0 ≤ κ := by linarith
    have hκ1 : κ ^ 2 ≤ 1 := by nlinarith
    set ζ : ℂ := -(κ : ℂ) + (Real.sqrt (1 - κ ^ 2) : ℂ) * Complex.I with hζ
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ζ (by norm_num : 0 < 2)
    have hsq : (Real.sqrt (1 - κ ^ 2)) ^ 2 = 1 - κ ^ 2 := Real.sq_sqrt (by linarith)
    have hζn : ‖ζ‖ = 1 := by
      have e : ζ = ((-κ : ℝ) : ℂ) + ((Real.sqrt (1 - κ ^ 2) : ℝ) : ℂ) * Complex.I := by
        rw [hζ]; push_cast; ring
      have h1 : Complex.normSq ζ = 1 := by
        rw [e, Complex.normSq_add_mul_I, hsq]; ring
      rw [Complex.normSq_eq_norm_sq] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero).mp h1
    have hωn : ‖ω‖ = 1 := by
      have h1 : ‖ω‖ ^ 2 = 1 := by rw [← norm_pow, hω, hζn]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) two_ne_zero).mp h1
    apply hzf (fun _ => (r : ℂ) * ω)
    · intro a
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hωn, mul_one]
      exact hrr'
    · have := hscale (fun _ => ω)
      rw [this]
      have hpoly : 1 + ω * ω * ω * ω + (lam : ℂ) * (ω * ω + ω * ω) + (mu : ℂ) * (ω * ω + ω * ω) = 0 := by
        have h2 : ω * ω = ζ := by rw [← sq]; exact hω
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hs' : ((Real.sqrt (1 - κ ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (κ : ℂ) ^ 2 := by
          exact_mod_cast hsq
        have hκc : (κ : ℂ) = lam + mu := by rw [hκ]; push_cast; ring
        calc 1 + ω * ω * ω * ω + (lam : ℂ) * (ω * ω + ω * ω) + (mu : ℂ) * (ω * ω + ω * ω)
            = 1 + ζ * ζ + 2 * (κ : ℂ) * ζ := by rw [hκc, ← h2]; ring
          _ = 0 := by
            rw [hζ]
            linear_combination (Real.sqrt (1 - κ ^ 2) : ℂ) ^ 2 * hI - hs'
      rw [hpoly, mul_zero]
