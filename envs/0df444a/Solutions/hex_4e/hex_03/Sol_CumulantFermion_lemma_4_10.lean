-- Prove2me | solution 1 for CumulantFermion.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T13:22:03.06716+00:00
-- url     : https://prove2.me/submissions/fdcf429b-4658-4aa9-97d7-f70c4e68c42d

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix

namespace CF410
open FermiCap.Gaussian

lemma ps_mul {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString σ * pauliString τ = pauliString (fun k => σ k * τ k) := by
  ext x z
  simp only [Matrix.mul_apply, pauliString]
  have : ∀ y : Fin n → Fin 2, (∏ k, σ k (x k) (y k)) * (∏ k, τ k (y k) (z k))
      = ∏ k, (σ k (x k) (y k) * τ k (y k) (z k)) := fun y => (Finset.prod_mul_distrib).symm
  simp only [this]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun k j => σ k (x k) j * τ k j (z k))
  rw [Fintype.piFinset_univ] at h
  rw [← h]

lemma ps_ct {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString σ)ᴴ = pauliString (fun k => (σ k)ᴴ) := by
  ext x y
  simp [pauliString, Matrix.conjTranspose_apply, map_prod]

lemma ps_smul {n : ℕ} (ε : Fin n → ℂ) (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString (fun k => ε k • σ k) = (∏ k, ε k) • pauliString σ := by
  ext x y
  simp [pauliString, Finset.prod_mul_distrib]

lemma ps_one (n : ℕ) : pauliString (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [pauliString, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma ps_comm {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ε : Fin n → ℂ)
    (h : ∀ k, σ k * τ k = ε k • (τ k * σ k)) :
    pauliString σ * pauliString τ = (∏ k, ε k) • (pauliString τ * pauliString σ) := by
  rw [ps_mul, ps_mul, ← ps_smul]
  congr 1
  funext k
  exact h k

lemma X2 : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
lemma Y2 : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
lemma Z2 : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma XY : pauliX * pauliY = (-1 : ℂ) • (pauliY * pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
lemma XZ : pauliX * pauliZ = (-1 : ℂ) • (pauliZ * pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma YZ : pauliY * pauliZ = (-1 : ℂ) • (pauliZ * pauliY) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma Xh : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]
lemma Yh : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]
lemma Zh : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-- the local factor -/
def loc (n : ℕ) (p : Fin (2 * n)) : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    if k.val < p.val / 2 then pauliZ
    else if k.val = p.val / 2 then (if p.val % 2 = 0 then pauliX else pauliY)
    else 1

lemma maj_eq (n : ℕ) (p : Fin (2 * n)) : majorana n p = pauliString (loc n p) := rfl

lemma maj_herm (n : ℕ) (p : Fin (2 * n)) : (majorana n p)ᴴ = majorana n p := by
  rw [maj_eq, ps_ct]
  congr 1
  funext k
  unfold loc
  split_ifs <;> simp [Xh, Yh, Zh]

lemma maj_sq (n : ℕ) (p : Fin (2 * n)) : majorana n p * majorana n p = 1 := by
  rw [maj_eq, ps_mul, ← ps_one n]
  congr 1
  funext k
  unfold loc
  split_ifs <;> simp [X2, Y2, Z2]

lemma maj_anti (n : ℕ) (p q : Fin (2 * n)) (hpq : p ≠ q) :
    majorana n p * majorana n q + majorana n q * majorana n p = 0 := by
  have key : majorana n p * majorana n q = (-1 : ℂ) • (majorana n q * majorana n p) := by
    rw [maj_eq, maj_eq]
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    rw [ps_comm (loc n p) (loc n q) (fun k => if k.val = min (p.val / 2) (q.val / 2) then (-1 : ℂ) else 1)]
    · have : ∏ k : Fin n, (if k.val = min (p.val / 2) (q.val / 2) then (-1 : ℂ) else 1) = -1 := by
        have hm : min (p.val / 2) (q.val / 2) < n := by
          have := p.isLt; have := q.isLt; omega
        rw [Finset.prod_eq_single (⟨_, hm⟩ : Fin n)]
        · simp
        · intro b _ hb
          have : b.val ≠ min (p.val / 2) (q.val / 2) := fun h => hb (Fin.ext h)
          simp [this]
        · simp
      rw [this]
    · intro k
      unfold loc
      split_ifs <;> first | (exfalso; omega) | simp [XY, XZ, YZ]
  rw [key]; simp

lemma maj_cl (n : ℕ) (p q : Fin (2 * n)) :
    majorana n p * majorana n q + majorana n q * majorana n p = if p = q then (2 : ℂ) • (1 : Op n) else 0 := by
  by_cases h : p = q
  · subst h
    simp [maj_sq, two_smul]
  · simp [h, maj_anti n p q h]

lemma ann_def (n : ℕ) (j : Fin n) : GaussTesting.annihilator n j =
    (1 / 2 : ℂ) • (majorana n ⟨2 * j.val, by omega⟩ + Complex.I • majorana n ⟨2 * j.val + 1, by omega⟩) := rfl

lemma ann_ct (n : ℕ) (j : Fin n) : (GaussTesting.annihilator n j)ᴴ =
    (1 / 2 : ℂ) • (majorana n ⟨2 * j.val, by omega⟩ - Complex.I • majorana n ⟨2 * j.val + 1, by omega⟩) := by
  rw [ann_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    maj_herm, maj_herm]
  simp [sub_eq_add_neg]

lemma car1 (n : ℕ) (i j : Fin n) :
    GaussTesting.annihilator n i * (GaussTesting.annihilator n j)ᴴ
      + (GaussTesting.annihilator n j)ᴴ * GaussTesting.annihilator n i = if i = j then 1 else 0 := by
  rw [ann_def, ann_ct]
  have h1 := maj_cl n ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩
  have h2 := maj_cl n ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩
  have h3 := maj_cl n ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩
  have h4 := maj_cl n ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
  have e1 : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  have e2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val + 1, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  have e3 : ¬ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have e4 : ¬ (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  rw [if_neg e3] at h3
  rw [if_neg e4] at h4
  rw [if_congr e1 rfl rfl] at h1
  rw [if_congr e2 rfl rfl] at h2
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, smul_neg, neg_neg]
  by_cases hij : i = j
  · rw [if_pos hij] at h1 h2 ⊢
    linear_combination (norm := skip) (1/4 : ℂ) • h1 + (1/4 : ℂ) • h2 + (Complex.I / 4) • h3 - (Complex.I / 4) • h4
    match_scalars <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring_nf)
  · rw [if_neg hij] at h1 h2 ⊢
    linear_combination (norm := skip) (1/4 : ℂ) • h1 + (1/4 : ℂ) • h2 + (Complex.I / 4) • h3 - (Complex.I / 4) • h4
    match_scalars <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring_nf)

lemma car2 (n : ℕ) (i j : Fin n) :
    GaussTesting.annihilator n i * GaussTesting.annihilator n j
      + GaussTesting.annihilator n j * GaussTesting.annihilator n i = 0 := by
  simp only [ann_def]
  have h1 := maj_cl n ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩
  have h2 := maj_cl n ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩
  have h3 := maj_cl n ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩
  have h4 := maj_cl n ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
  have e1 : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  have e2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val + 1, by omega⟩ ↔ i = j := by
    simp [Fin.ext_iff]
  have e3 : ¬ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have e4 : ¬ (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = ⟨2 * j.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  rw [if_neg e3] at h3
  rw [if_neg e4] at h4
  rw [if_congr e1 rfl rfl] at h1
  rw [if_congr e2 rfl rfl] at h2
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, smul_neg, neg_neg]
  by_cases hij : i = j
  · rw [if_pos hij] at h1 h2
    linear_combination (norm := skip) (1/4 : ℂ) • h1 - (1/4 : ℂ) • h2 + (Complex.I / 4) • h3 + (Complex.I / 4) • h4
    match_scalars <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring_nf)
  · rw [if_neg hij] at h1 h2
    linear_combination (norm := skip) (1/4 : ℂ) • h1 - (1/4 : ℂ) • h2 + (Complex.I / 4) • h3 + (Complex.I / 4) • h4
    match_scalars <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring_nf)

end CF410

section B1
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace CF410
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
open CumulantFermion

lemma carA (a b : Ω) : ann a * cre b + cre b * ann a = if a = b then (1 : Op Ω) else 0 := by
  have := car1 (Fintype.card Ω) (Fintype.equivFin Ω a) (Fintype.equivFin Ω b)
  simpa [cre, ann, Equiv.apply_eq_iff_eq] using this

lemma carB (a b : Ω) : ann a * ann b + ann b * ann a = 0 :=
  car2 _ _ _

lemma term_comm (a b k : Ω) :
    cre a * ann b * ann k - ann k * (cre a * ann b) = -(if k = a then ann b else 0) := by
  have e1 := carA k a
  have e2 := carB b k
  calc cre a * ann b * ann k - ann k * (cre a * ann b)
      = cre a * (ann b * ann k) - (ann k * cre a) * ann b := by noncomm_ring
    _ = cre a * (-(ann k * ann b)) - ((if k = a then (1 : Op Ω) else 0) - cre a * ann k) * ann b := by
        rw [eq_neg_of_add_eq_zero_left e2, eq_sub_of_add_eq e1]
    _ = -(if k = a then ann b else 0) := by
        split_ifs <;> noncomm_ring

lemma comm_ann (h : Matrix Ω Ω ℂ) (k : Ω) :
    H0op h * ann k = ann k * H0op h - ∑ b, h k b • ann b := by
  have : H0op h * ann k - ann k * H0op h = -∑ b, h k b • ann b := by
    unfold H0op
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : ∀ a : Ω, (∑ b, h a b • (cre a * ann b)) * ann k - ann k * ∑ b, h a b • (cre a * ann b)
        = -(if k = a then ∑ b, h a b • ann b else 0) := by
      intro a
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have : ∀ b : Ω, (h a b • (cre a * ann b)) * ann k - ann k * (h a b • (cre a * ann b))
          = -(if k = a then h a b • ann b else 0) := by
        intro b
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, term_comm]
        split_ifs <;> simp
      simp only [this]
      split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_neg_distrib]
    congr 1
    simp
  rw [sub_eq_iff_eq_add] at this
  rw [this]; abel


lemma heis_deriv (H A : Op Ω) (s : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • H) * A * NormedSpace.exp (-(s : ℂ) • H))
      (NormedSpace.exp ((s : ℂ) • H) * (H * A - A * H) * NormedSpace.exp (-(s : ℂ) • H)) s := by
  have e1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) H s
  have e2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-H) s
  have e3 := (e1.mul_const A).mul e2
  have hc : Commute H (NormedSpace.exp (s • -H)) :=
    (((Commute.refl H).neg_right).smul_right s).exp_right
  have f1 : (fun s : ℝ => NormedSpace.exp ((s : ℂ) • H) * A * NormedSpace.exp (-(s : ℂ) • H))
      = fun s : ℝ => NormedSpace.exp (s • H) * A * NormedSpace.exp (s • -H) := by
    funext u
    simp [Complex.coe_smul]
  have f2 : NormedSpace.exp ((s : ℂ) • H) = NormedSpace.exp (s • H) := by simp [Complex.coe_smul]
  have f3 : NormedSpace.exp (-(s : ℂ) • H) = NormedSpace.exp (s • -H) := by simp [Complex.coe_smul]
  rw [f1, f2, f3]
  refine HasDerivAt.congr_deriv e3 ?_
  have := hc.eq
  symm
  calc _ = NormedSpace.exp (s • H) * H * A * NormedSpace.exp (s • -H)
        - NormedSpace.exp (s • H) * A * (H * NormedSpace.exp (s • -H)) := by noncomm_ring
    _ = _ := by
        rw [this]; noncomm_ring


lemma entry_deriv (h : Matrix Ω Ω ℂ) (s : ℝ) (a b : Ω) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • h) a b)
      ((NormedSpace.exp ((s : ℂ) • h) * h) a b) s := by
  have e1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) h s
  let P : Matrix Ω Ω ℂ →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)).restrictScalars ℝ
  have := (P.hasFDerivAt).comp_hasDerivAt s e1
  have h3 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • h) a b)
      ((NormedSpace.exp (s • h) * h) a b) s := this
  simpa [Complex.coe_smul] using h3

lemma X_deriv (h : Matrix Ω Ω ℂ) (b : Ω) (s : ℝ) :
    HasDerivAt (fun s : ℝ => heis h s (ann b)) (-∑ k, h b k • heis h s (ann k)) s := by
  have := heis_deriv (H0op h) (ann b) s
  refine HasDerivAt.congr_deriv this ?_
  rw [comm_ann h b, sub_sub_cancel_left]
  unfold heis
  simp [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

lemma phi_deriv (h : Matrix Ω Ω ℂ) (a : Ω) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ b, NormedSpace.exp ((s : ℂ) • h) a b • heis h s (ann b)) 0 s := by
  have hd : ∀ b ∈ (Finset.univ : Finset Ω), HasDerivAt
      (fun s : ℝ => NormedSpace.exp ((s : ℂ) • h) a b • heis h s (ann b))
      (NormedSpace.exp ((s : ℂ) • h) a b • (-∑ k, h b k • heis h s (ann k))
        + (NormedSpace.exp ((s : ℂ) • h) * h) a b • heis h s (ann b)) s :=
    fun b _ => (entry_deriv h s a b).smul (X_deriv h b s)
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum hd) ?_
  set E := NormedSpace.exp ((s : ℂ) • h) with hE
  rw [Finset.sum_add_distrib]
  have e1 : ∑ b, (E * h) a b • heis h s (ann b) = ∑ b, ∑ k, (E a k * h k b) • heis h s (ann b) := by
    simp [Matrix.mul_apply, Finset.sum_smul]
  have e2 : ∑ b, E a b • (-∑ k, h b k • heis h s (ann k))
      = -∑ b, ∑ k, (E a b * h b k) • heis h s (ann k) := by
    simp [Finset.smul_sum, smul_smul, Finset.sum_neg_distrib]
  rw [e1, e2, Finset.sum_comm (f := fun b k => (E a b * h b k) • heis h s (ann k))]
  simp

lemma phi_const (h : Matrix Ω Ω ℂ) (a : Ω) (s : ℝ) :
    ∑ b, NormedSpace.exp ((s : ℂ) • h) a b • heis h s (ann b) = ann a := by
  have hf : Differentiable ℝ (fun s : ℝ => ∑ b, NormedSpace.exp ((s : ℂ) • h) a b • heis h s (ann b)) :=
    fun x => (phi_deriv h a x).differentiableAt
  have := is_const_of_deriv_eq_zero hf (fun x => (phi_deriv h a x).deriv) s 0
  rw [this]
  simp [heis, Matrix.one_apply]

lemma heis_ann (h : Matrix Ω Ω ℂ) (a : Ω) (τ : ℝ) :
    heis h τ (ann a) = ∑ b, NormedSpace.exp (-(τ : ℂ) • h) a b • ann b := by
  have hc : NormedSpace.exp (-(τ : ℂ) • h) * NormedSpace.exp ((τ : ℂ) • h) = 1 := by
    have hcm : Commute (-(τ : ℂ) • h) ((τ : ℂ) • h) := ((Commute.refl h).smul_left _).smul_right _
    have e := NormedSpace.exp_add_of_commute hcm
    have z : -(τ : ℂ) • h + (τ : ℂ) • h = 0 := by rw [neg_smul, neg_add_cancel]
    rw [z, NormedSpace.exp_zero] at e
    exact e.symm
  calc heis h τ (ann a)
      = ∑ k, (NormedSpace.exp (-(τ : ℂ) • h) * NormedSpace.exp ((τ : ℂ) • h)) a k • heis h τ (ann k) := by
        rw [hc]; simp [Matrix.one_apply]
    _ = ∑ b, NormedSpace.exp (-(τ : ℂ) • h) a b • ∑ k, NormedSpace.exp ((τ : ℂ) • h) b k • heis h τ (ann k) := by
        simp [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
    _ = _ := by simp only [phi_const]

lemma H0_herm (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) : (H0op h).IsHermitian := by
  unfold Matrix.IsHermitian H0op
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, cre,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : star (h b a) = h a b := by
    have := congrFun (congrFun hh.eq a) b
    simpa [Matrix.conjTranspose_apply] using this
  rw [this]

open ComplexOrder in
lemma Z_ne (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) (β : ℝ) :
    partFn β (H0op h) ≠ 0 := by
  unfold partFn
  set H := H0op h with hH
  have hHh : Hᴴ = H := (H0_herm h hh).eq
  set X : Op Ω := NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • H) with hX
  have hXH : Xᴴ = X := by
    rw [hX, ← Matrix.exp_conjTranspose]
    congr 1
    rw [Matrix.conjTranspose_smul, hHh]
    simp
  have hXX : X * Xᴴ = NormedSpace.exp (-(β : ℂ) • H) := by
    rw [hXH, hX]
    have hc : Commute (-((β / 2 : ℝ) : ℂ) • H) (-((β / 2 : ℝ) : ℂ) • H) := Commute.refl _
    have e := NormedSpace.exp_add_of_commute hc
    have z : -((β / 2 : ℝ) : ℂ) • H + -((β / 2 : ℝ) : ℂ) • H = -(β : ℂ) • H := by
      rw [← add_smul]; congr 1; push_cast; ring
    rw [z] at e
    exact e.symm
  rw [← hXX]
  intro h0
  have := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rwa [hXH] at h0 ⊢ : (X * Xᴴ).trace = 0)
  have h1 : X * NormedSpace.exp ((((β / 2 : ℝ) : ℂ)) • H) = 1 := by
    have hc : Commute (-((β / 2 : ℝ) : ℂ) • H) (((β / 2 : ℝ) : ℂ) • H) :=
      ((Commute.refl H).smul_left _).smul_right _
    have e := NormedSpace.exp_add_of_commute hc
    rw [neg_smul, neg_add_cancel, NormedSpace.exp_zero] at e
    rw [hX, neg_smul]
    exact e.symm
  rw [this, zero_mul] at h1
  exact zero_ne_one h1


lemma expect0_sum (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} (s : Finset ι) (c : ι → ℂ) (A : ι → Op Ω) :
    expect0 β h (∑ k ∈ s, c k • A k) = ∑ k ∈ s, c k * expect0 β h (A k) := by
  unfold expect0
  simp [Finset.sum_mul, Matrix.trace_sum, Finset.sum_div, mul_div_assoc]

lemma expect0_one (β : ℝ) (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) : expect0 β h 1 = 1 := by
  unfold expect0
  have := Z_ne h hh β
  unfold partFn at this ⊢
  rw [one_mul]
  exact div_self this

lemma kms (β : ℝ) (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) (a b : Ω) :
    expect0 β h (cre b * ann a) = NormedSpace.exp (-(β : ℂ) • h) a b
      - ∑ k, NormedSpace.exp (-(β : ℂ) • h) a k * expect0 β h (cre b * ann k) := by
  have hZ := Z_ne h hh β
  set H := H0op h with hH
  set ρ : Op Ω := NormedSpace.exp (-(β : ℂ) • H) with hρdef
  have hρ : ρ * NormedSpace.exp ((β : ℂ) • H) = 1 := by
    have hcm : Commute (-(β : ℂ) • H) ((β : ℂ) • H) := ((Commute.refl H).smul_left _).smul_right _
    have e := NormedSpace.exp_add_of_commute hcm
    have z : -(β : ℂ) • H + (β : ℂ) • H = 0 := by rw [neg_smul, neg_add_cancel]
    rw [z, NormedSpace.exp_zero] at e
    exact e.symm
  have hX : ann a * ρ = ρ * heis h β (ann a) := by
    unfold heis
    rw [← hH, ← hρdef, ← mul_assoc, ← mul_assoc, hρ, one_mul]
  have hX2 := heis_ann h a β
  have htr : (cre b * ann a * ρ).trace = ∑ k, NormedSpace.exp (-(β : ℂ) • h) a k *
      ((if k = b then 1 else 0) * partFn β H - (cre b * ann k * ρ).trace) := by
    calc (cre b * ann a * ρ).trace = (cre b * (ann a * ρ)).trace := by rw [mul_assoc]
      _ = (cre b * (ρ * heis h β (ann a))).trace := by rw [hX]
      _ = (heis h β (ann a) * (cre b * ρ)).trace := by
          rw [← mul_assoc, Matrix.trace_mul_comm]
      _ = _ := by
          rw [hX2, Finset.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
          congr 1
          have e := carA k b
          have : ann k * (cre b * ρ) = ((if k = b then (1 : Op Ω) else 0) - cre b * ann k) * ρ := by
            rw [← mul_assoc, ← e]; noncomm_ring
          rw [this, sub_mul, Matrix.trace_sub]
          split_ifs <;> simp [partFn, hρdef]
  unfold expect0
  rw [htr]
  rw [Finset.sum_div]
  have : ∀ k, NormedSpace.exp (-(β : ℂ) • h) a k *
        ((if k = b then 1 else 0) * partFn β H - (cre b * ann k * ρ).trace) / partFn β H
      = (if k = b then NormedSpace.exp (-(β : ℂ) • h) a k else 0)
        - NormedSpace.exp (-(β : ℂ) • h) a k * ((cre b * ann k * ρ).trace / partFn β H) := by
    intro k
    field_simp
    split_ifs with hk
    · subst hk; ring
    · ring
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rfl

lemma expect0_sub (β : ℝ) (h : Matrix Ω Ω ℂ) (A B : Op Ω) :
    expect0 β h (A - B) = expect0 β h A - expect0 β h B := by
  unfold expect0
  rw [sub_mul, Matrix.trace_sub, sub_div]

lemma G_eq (β : ℝ) (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) :
    (Matrix.of fun a b : Ω => expect0 β h (cre b * ann a))
      = (1 + NormedSpace.exp ((β : ℂ) • h))⁻¹ ∧
    (1 + NormedSpace.exp (-(β : ℂ) • h))⁻¹
      = 1 - Matrix.of fun a b : Ω => expect0 β h (cre b * ann a) := by
  set G : Matrix Ω Ω ℂ := Matrix.of fun a b : Ω => expect0 β h (cre b * ann a) with hG
  set E : Matrix Ω Ω ℂ := NormedSpace.exp ((β : ℂ) • h) with hE
  set F : Matrix Ω Ω ℂ := NormedSpace.exp (-(β : ℂ) • h) with hF
  have hEF : E * F = 1 := by
    have hcm : Commute ((β : ℂ) • h) (-(β : ℂ) • h) := ((Commute.refl h).smul_left _).smul_right _
    have e := NormedSpace.exp_add_of_commute hcm
    have z : (β : ℂ) • h + -(β : ℂ) • h = 0 := by rw [neg_smul, add_neg_cancel]
    rw [z, NormedSpace.exp_zero] at e
    exact e.symm
  have hFG : (1 + F) * G = F := by
    rw [add_mul, one_mul]
    ext a b
    have := kms β h hh a b
    simp only [Matrix.add_apply, Matrix.mul_apply, hG, Matrix.of_apply]
    rw [this]; exact sub_add_cancel _ _
  have h1 : (1 + E) * G = 1 := by
    have : (1 + E) = E * (1 + F) := by rw [mul_add, mul_one, hEF, add_comm]
    rw [this, mul_assoc, hFG, hEF]
  refine ⟨(Matrix.inv_eq_right_inv h1).symm, Matrix.inv_eq_right_inv ?_⟩
  rw [mul_sub, mul_one, hFG]; abel

lemma exp0_ann_cre (β : ℝ) (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) (k b : Ω) :
    expect0 β h (ann k * cre b) = (if k = b then 1 else 0) - expect0 β h (cre b * ann k) := by
  have e := carA k b
  have : ann k * cre b = (if k = b then (1 : Op Ω) else 0) - cre b * ann k := by
    rw [← e]; abel
  rw [this, expect0_sub]
  congr 1
  split_ifs
  · exact expect0_one β h hh
  · simp [expect0]

lemma main (β : ℝ) (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) :
    (∀ (τ : ℝ) (a b : Ω), green β h τ a b = greenMat β h τ a b) ∧
      ∀ a b : Ω, expect0 β h (cre b * ann a) = (1 + NormedSpace.exp ((β : ℂ) • h))⁻¹ a b := by
  obtain ⟨hG1, hG2⟩ := G_eq β h hh
  have hG : ∀ a b, expect0 β h (cre b * ann a) = (1 + NormedSpace.exp ((β : ℂ) • h))⁻¹ a b := by
    intro a b
    rw [← hG1]; rfl
  refine ⟨fun τ a b => ?_, hG⟩
  unfold green greenMat
  split_ifs with hτ
  · rw [heis_ann, Finset.mul_sum]
    simp only [mul_smul_comm]
    rw [expect0_sum, Matrix.neg_apply, Matrix.mul_apply]
    simp only [hG]
  · rw [heis_ann, Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [expect0_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [exp0_ann_cre β h hh, hG2]
    congr 1
    try simp [Matrix.one_apply, hG]

end CF410
end B1

theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) :
    (∀ (τ : ℝ) (a b : Ω), CumulantFermion.green β h τ a b = CumulantFermion.greenMat β h τ a b) ∧
      ∀ a b : Ω, CumulantFermion.expect0 β h (CumulantFermion.cre b * CumulantFermion.ann a)
        = (1 + NormedSpace.exp ((β : ℂ) • h))⁻¹ a b :=
  CF410.main β h hh
