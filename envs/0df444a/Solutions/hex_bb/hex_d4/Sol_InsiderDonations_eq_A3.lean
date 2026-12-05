-- Prove2me | solution 1 for InsiderDonations.eq_A3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:59:56.150543+00:00
-- url     : https://prove2.me/submissions/868e474d-11e7-471c-b53a-88a7cef7ebff

import Mathlib
import Definitions.hex_2f.hex_33.Def_InsiderDonations_Model

open MeasureTheory ProbabilityTheory

namespace InsiderDonations

variable {m n : ℕ}

lemma max_quad {A B C : ℝ} (hA : A < 0) (x : ℝ) :
    (∀ y, A * y ^ 2 + B * y + C ≤ A * x ^ 2 + B * x + C) ↔ x = -B / (2 * A) := by
  have hA0 : A ≠ 0 := hA.ne
  have key : ∀ y, A * y ^ 2 + B * y + C = A * (y - -B / (2 * A)) ^ 2 + (C - B ^ 2 / (4 * A)) := by
    intro y; field_simp; ring
  constructor
  · intro h
    have h1 := h (-B / (2 * A))
    rw [key, key x] at h1
    have h2 : (x - -B / (2 * A)) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x - -B / (2 * A))]
    have : x - -B / (2 * A) = 0 := by nlinarith [sq_nonneg (x - -B / (2 * A))]
    linarith
  · rintro rfl y
    rw [key, key (-B / (2 * A))]
    nlinarith [sq_nonneg (y - -B / (2 * A))]

instance lawψ_prob (P : Params m n) : IsProbabilityMeasure (lawψ P) := by
  unfold lawψ; infer_instance

instance lawU_prob (P : Params m n) : IsProbabilityMeasure (lawU P) := by
  unfold lawU; infer_instance

instance noiseLaw_prob (P : Params m n) : IsProbabilityMeasure (noiseLaw P) := by
  unfold noiseLaw; infer_instance

lemma integrable_donate (P : Params m n) (s : Profile m n) (k : Fin m) (v : ℝ) :
    Integrable (fun ψ => donate s k v ψ) (lawψ P) := by
  unfold donate lawψ
  exact (integrable_const _).add (IsGaussian.integrable_id.const_mul _)

lemma continuous_donate (s : Profile m n) (k : Fin m) (v : ℝ) :
    Continuous (fun ψ => donate s k v ψ) := by
  unfold donate; fun_prop

lemma integrable_donate_noise (P : Params m n) (s : Profile m n) (k : Fin m) (v : ℝ) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => donate s k v (z.2 k)) (noiseLaw P) := by
  have h1 : Integrable (fun ψv : Fin m → ℝ => donate s k v (ψv k))
      (Measure.pi fun _ : Fin m => lawψ P) :=
    ((measurePreserving_eval (fun _ : Fin m => lawψ P) k).integrable_comp
      (continuous_donate s k v).aestronglyMeasurable).mpr (integrable_donate P s k v)
  unfold noiseLaw
  exact h1.comp_snd (lawU P)

lemma integral_donate_noise (P : Params m n) (s : Profile m n) (k : Fin m) (v : ℝ) :
    ∫ z, donate s k v (z.2 k) ∂(noiseLaw P) = expDonation P s k v := by
  unfold noiseLaw
  rw [integral_fun_snd (f := fun ψv : Fin m → ℝ => donate s k v (ψv k))]
  simp only [probReal_univ, one_smul]
  have hm := (measurePreserving_eval (fun _ : Fin m => lawψ P) k).map_eq
  have h := integral_map (μ := Measure.pi fun _ : Fin m => lawψ P)
    (measurable_pi_apply k).aemeasurable
    (f := fun ψ => donate s k v ψ) (by rw [hm]; exact (continuous_donate s k v).aestronglyMeasurable)
  rw [hm] at h
  exact h.symm

lemma integrable_fst_noise (P : Params m n) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => z.1) (noiseLaw P) := by
  unfold noiseLaw
  exact (show Integrable id (lawU P) by unfold lawU; exact IsGaussian.integrable_id).comp_fst _

lemma integral_fst_noise (P : Params m n) :
    ∫ z : ℝ × (Fin m → ℝ), z.1 ∂(noiseLaw P) = 0 := by
  unfold noiseLaw
  rw [integral_fun_fst (f := fun x : ℝ => x)]
  simp only [probReal_univ, one_smul]
  unfold lawU
  exact integral_id_gaussianReal

lemma integral_affine (P : Params m n) (s : Profile m n) (v c a b : ℝ) (t : Finset (Fin m))
    (w : Fin m → ℝ) :
    ∫ z, (c + a * z.1 + b * ∑ k ∈ t, w k * donate s k v (z.2 k)) ∂(noiseLaw P) =
      c + b * ∑ k ∈ t, w k * expDonation P s k v := by
  have hS : Integrable (fun z : ℝ × (Fin m → ℝ) => ∑ k ∈ t, w k * donate s k v (z.2 k))
      (noiseLaw P) :=
    integrable_finsetSum _ fun k _ => (integrable_donate_noise P s k v).const_mul _
  rw [integral_add (f := fun z : ℝ × (Fin m → ℝ) => c + a * z.1)
      ((integrable_const c).add ((integrable_fst_noise P).const_mul a)) (hS.const_mul b),
    integral_add (f := fun _ : ℝ × (Fin m → ℝ) => c) (integrable_const c)
      ((integrable_fst_noise P).const_mul a),
    integral_const, integral_const_mul, integral_const_mul, integral_fst_noise,
    integral_finsetSum _ fun k _ => (integrable_donate_noise P s k v).const_mul _]
  simp only [probReal_univ, one_smul, mul_zero, add_zero, integral_const_mul,
    integral_donate_noise]

lemma donorPayoff_eq (P : Params m n) (s : Profile m n) (i : Fin m) (v ψ₀ d : ℝ) :
    donorPayoff P s i v ψ₀ d =
      -(s.lam * P.omega * P.τo) * d ^ 2 +
        (-(1 - P.τc) * v + P.τo * (s.α - s.lam * (∑ j, trade s j v) -
          s.lam * P.omega * (∑ k ∈ Finset.univ.erase i, expDonation P s k v)) + ψ₀) * d +
        (P.H i * (1 - P.τc) * v + P.I i - P.I i * P.τo) := by
  have h := integral_affine P s v
    ((P.H i - d) * (1 - P.τc) * v + P.I i -
      (P.I i - (s.α - s.lam * (P.omega * d + ∑ j, trade s j v)) * d) * P.τo + ψ₀ * d)
    (-(s.lam * d * P.τo)) (-(s.lam * d * P.τo)) (Finset.univ.erase i) (fun _ => P.omega)
  have hf : (fun z : ℝ × (Fin m → ℝ) => (P.H i - d) * (1 - P.τc) * v + P.I i -
      (P.I i - price s (z.1 + P.omega * d +
        ∑ k ∈ Finset.univ.erase i, P.omega * donate s k v (z.2 k) +
        ∑ j, trade s j v) * d) * P.τo + ψ₀ * d) =
      fun z => ((P.H i - d) * (1 - P.τc) * v + P.I i -
        (P.I i - (s.α - s.lam * (P.omega * d + ∑ j, trade s j v)) * d) * P.τo + ψ₀ * d)
        + -(s.lam * d * P.τo) * z.1
        + -(s.lam * d * P.τo) * ∑ k ∈ Finset.univ.erase i, P.omega * donate s k v (z.2 k) := by
    funext z; simp only [price]; ring
  rw [donorPayoff, hf, h, ← Finset.mul_sum]
  ring

lemma traderPayoff_eq (P : Params m n) (s : Profile m n) (j : Fin n) (v x : ℝ) :
    traderPayoff P s j v x =
      -((1 - P.τc) * s.lam) * x ^ 2 +
        (1 - P.τc) * (s.α - s.lam * P.omega * (∑ i, expDonation P s i v) -
          s.lam * (∑ k ∈ Finset.univ.erase j, trade s k v) - v) * x + 0 := by
  have h := integral_affine P s v
    ((1 - P.τc) * (s.α - s.lam * ((∑ k ∈ Finset.univ.erase j, trade s k v) + x) - v) * x)
    (-((1 - P.τc) * s.lam * x)) (-((1 - P.τc) * s.lam * x)) Finset.univ (fun _ => P.omega)
  have hf : (fun z : ℝ × (Fin m → ℝ) => (1 - P.τc) *
      (price s (z.1 + ∑ i, P.omega * donate s i v (z.2 i) +
        ∑ k ∈ Finset.univ.erase j, trade s k v + x) - v) * x) =
      fun z => (1 - P.τc) * (s.α - s.lam * ((∑ k ∈ Finset.univ.erase j, trade s k v) + x) - v) * x
        + -((1 - P.τc) * s.lam * x) * z.1
        + -((1 - P.τc) * s.lam * x) * ∑ k, P.omega * donate s k v (z.2 k) := by
    funext z; simp only [price]; ring
  rw [traderPayoff, hf, h, ← Finset.mul_sum]
  ring

lemma trader_foc (P : Params m n) (hP : P.Standing) (s : Profile m n)
    (hlam : 0 < s.lam) (j : Fin n) (v x : ℝ) :
    (∀ x', traderPayoff P s j v x' ≤ traderPayoff P s j v x) ↔
      x = (s.α - v) / (2 * s.lam) - P.omega * (∑ i, expDonation P s i v) / 2 -
        (∑ k ∈ Finset.univ.erase j, trade s k v) / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hcc, hto, -⟩ := hP
  have hc : 0 < 1 - P.τc := by linarith
  simp_rw [traderPayoff_eq]
  rw [max_quad (by nlinarith)]
  constructor <;> intro h <;> rw [h] <;> field_simp <;> ring

lemma donor_foc (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo)
    (s : Profile m n) (hlam : 0 < s.lam) (i : Fin m) (v ψ₀ d : ℝ) :
    (∀ d', donorPayoff P s i v ψ₀ d' ≤ donorPayoff P s i v ψ₀ d) ↔
      d = (s.α - v * (1 - P.τc) / P.τo) / (2 * s.lam * P.omega) -
        (∑ k ∈ Finset.univ.erase i, expDonation P s k v) / 2 -
        (∑ j, trade s j v) / (2 * P.omega) + ψ₀ / (2 * s.lam * P.omega * P.τo) := by
  obtain ⟨-, -, -, -, -, -, -, hω, -, -, -, -⟩ := hP
  simp_rw [donorPayoff_eq]
  rw [max_quad (by have := mul_pos (mul_pos hlam hω) hτo; linarith)]
  constructor <;> intro h <;> rw [h] <;> field_simp <;> ring

lemma expDonation_eq (P : Params m n) (s : Profile m n) (i : Fin m) (v : ℝ) :
    expDonation P s i v = donate s i v P.ψbar := by
  unfold expDonation donate lawψ
  rw [integral_add (integrable_const _) (IsGaussian.integrable_id.const_mul _), integral_const,
    integral_const_mul, integral_id_gaussianReal]
  simp

end InsiderDonations

open InsiderDonations in
theorem solution {m n : ℕ} (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo)
    (s : Profile m n) (hlam : 0 < s.lam) :
    TraderOptimal P s ∧ DonorOptimal P s ↔
      (∀ j v, trade s j v =
        -(m * P.ψbar / ((1 + m + n) * s.lam * P.τo)) + s.α / ((1 + m + n) * s.lam) -
          v * (((1 + m) * P.τo - m * (1 - P.τc)) / ((1 + m + n) * s.lam * P.τo))) ∧
      (∀ i v ψ, donate s i v ψ =
        ((1 + n) * (ψ + P.ψbar) + m * (ψ - P.ψbar)) / (2 * (1 + m + n) * s.lam * P.omega * P.τo) +
          s.α / ((1 + m + n) * s.lam * P.omega) -
          v * (((1 + n) * (1 - P.τc) - n * P.τo) / ((1 + m + n) * s.lam * P.omega * P.τo))) := by
  have hω : 0 < P.omega := hP.2.2.2.2.2.2.2.1
  have hN : (0 : ℝ) < 1 + m + n := by positivity
  constructor
  · rintro ⟨hTr, hDo⟩
    have hT : ∀ v j, s.lam * trade s j v =
        s.α - v - s.lam * P.omega * (∑ i, expDonation P s i v) - s.lam * (∑ k, trade s k v) := by
      intro v j
      have h := (trader_foc P hP s hlam j v _).mp (hTr j v)
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)] at h
      field_simp at h
      linarith
    have hE : ∀ v ψ i, 2 * (s.lam * P.omega * P.τo) * donate s i v ψ =
        s.α * P.τo - v * (1 - P.τc) - s.lam * P.omega * P.τo * (∑ k, expDonation P s k v) +
          s.lam * P.omega * P.τo * expDonation P s i v -
          s.lam * P.τo * (∑ j, trade s j v) + ψ := by
      intro v ψ i
      have h := (donor_foc P hP hτo s hlam i v ψ _).mp (hDo i v ψ)
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at h
      field_simp at h
      linarith
    have key : ∀ v, (1 + m + n) * P.τo * (s.lam * ∑ k, trade s k v) =
          (1 + m) * P.τo * n * (s.α - v) - n * m * (s.α * P.τo - v * (1 - P.τc) + P.ψbar) ∧
        (1 + m + n) * P.τo * (s.lam * P.omega * ∑ k, expDonation P s k v) =
          (1 + n) * m * (s.α * P.τo - v * (1 - P.τc) + P.ψbar) - m * P.τo * n * (s.α - v) := by
      intro v
      have h1 : ∑ k, s.lam * trade s k v =
          n * (s.α - v - s.lam * P.omega * (∑ i, expDonation P s i v) - s.lam * (∑ k, trade s k v)) := by
        rw [Finset.sum_congr rfl (fun j _ => hT v j)]
        simp; ring
      have h2 : ∑ k, s.lam * P.omega * P.τo * expDonation P s k v =
          m * (s.α * P.τo - v * (1 - P.τc) - s.lam * P.omega * P.τo * (∑ k, expDonation P s k v) -
            s.lam * P.τo * (∑ j, trade s j v) + P.ψbar) := by
        have hi : ∀ i, s.lam * P.omega * P.τo * expDonation P s i v =
            s.α * P.τo - v * (1 - P.τc) - s.lam * P.omega * P.τo * (∑ k, expDonation P s k v) -
            s.lam * P.τo * (∑ j, trade s j v) + P.ψbar := by
          intro i
          have := hE v P.ψbar i
          rw [← expDonation_eq] at this
          linear_combination this
        rw [Finset.sum_congr rfl (fun i _ => hi i)]
        simp; ring
      rw [← Finset.mul_sum] at h1 h2
      constructor
      · linear_combination (1 + m) * P.τo * h1 - n * h2
      · linear_combination (1 + n) * h2 - m * P.τo * h1
    refine ⟨fun j v => ?_, fun i v ψ => ?_⟩
    · obtain ⟨k1, k2⟩ := key v
      have := hT v j
      have e : (1 + m + n) * s.lam * P.τo * trade s j v =
          -(m * P.ψbar) + s.α * P.τo - v * ((1 + m) * P.τo - m * (1 - P.τc)) := by
        linear_combination (1 + m + n) * P.τo * this - k1 - k2
      field_simp
      linear_combination e
    · obtain ⟨k1, k2⟩ := key v
      have := hE v ψ i
      have h3 := hE v P.ψbar i
      rw [← expDonation_eq] at h3
      have e : 2 * (1 + m + n) * s.lam * P.omega * P.τo * donate s i v ψ =
          (1 + n) * (ψ + P.ψbar) + m * (ψ - P.ψbar) + 2 * s.α * P.τo -
            2 * v * ((1 + n) * (1 - P.τc) - n * P.τo) := by
        linear_combination (1 + m + n) * this + (1 + m + n) * h3 - 2 * k1 - 2 * k2
      field_simp
      linear_combination e
  · rintro ⟨hx, hd⟩
    refine ⟨fun j v x => (trader_foc P hP s hlam j v _).mpr ?_ x,
      fun i v ψ d => (donor_foc P hP hτo s hlam i v ψ _).mpr ?_ d⟩
    · rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      simp only [expDonation_eq, hd, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    · rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      simp only [expDonation_eq, hd, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
