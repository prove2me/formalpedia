-- Prove2me | solution 1 for EntAssistOneWay.Separation.lemma_5_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:18:25.972495+00:00
-- url     : https://prove2.me/submissions/5162933e-7267-4931-b1db-d9d8eab9d146
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_94.hex_ff.Thm_EntAssistOneWay_Separation_lemma_5_6

open scoped BigOperators ComplexOrder
open Classical
set_option autoImplicit false

open EntAssistOneWay.Separation
noncomputable section

namespace L55

variable {G : Type} [Group G] [Fintype G]

/-- Action of `K` on a vector. -/
lemma mixingK_mulVec (v : G × G → ℂ) (a : G × G) :
    (mixingK G).mulVec v a = (Fintype.card G : ℂ)⁻¹ * ∑ w : G, v (a.1 * w, a.2 * w⁻¹) := by
  simp only [Matrix.mulVec, dotProduct, mixingK]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- Action of `P` on a vector. -/
lemma phaseP_mulVec (ζ : G) (y : G × G → ℂ) (a : G × G) :
    (phaseP ζ).mulVec y a = (3 : ℂ)⁻¹ * ∑ j : ZMod 3, y (ζ ^ j.val * a.1, ζ ^ j.val * a.2) := by
  simp only [Matrix.mulVec, dotProduct, phaseP]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- `‖A v‖₂ ≤ ‖A‖ ‖v‖₂`. -/
lemma vecNorm_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    Real.sqrt (∑ i, ‖(A.mulVec v) i‖ ^ 2) ≤ EntAssistOneWay.Separation.spectralNorm A * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simpa [EntAssistOneWay.Separation.spectralNorm, SYKEdge.opNorm] using h


/-- The change of variables `(a, (w, g₂)) ↦ ((w g₂, g₂), (g₂⁻¹ w⁻¹ z⁻¹ a₁⁻¹, g₂⁻¹ z⁻¹ a₂⁻¹))`. -/
def chg (z : G) : (G × G) × (G × G) ≃ (G × G) × (G × G) where
  toFun y := ((y.2.1 * y.2.2, y.2.2), (y.2.2⁻¹ * y.2.1⁻¹ * z⁻¹ * y.1.1⁻¹, y.2.2⁻¹ * z⁻¹ * y.1.2⁻¹))
  invFun g := (((z * g.1.1 * g.2.1)⁻¹, (z * g.1.2 * g.2.2)⁻¹), (g.1.1 * g.1.2⁻¹, g.1.2))
  left_inv y := by
    obtain ⟨⟨a1, a2⟩, ⟨w, g2⟩⟩ := y
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    all_goals (dsimp only; try group)
  right_inv g := by
    obtain ⟨⟨g1, g2⟩, ⟨h1, h2⟩⟩ := g
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    all_goals (dsimp only; try group)

lemma sum_T (z : G) (hz : ∀ x : G, z * x = x * z) (Q R : G × G → ℂ) :
    ∑ g : (G × G) × (G × G),
        Q (z * g.1.1 * g.2.1, z * g.1.2 * g.2.2) * R (g.1.1 * g.2.2, g.1.2 * g.2.1)
      = (Fintype.card G : ℂ) * ∑ a : G × G, ∑ w : G,
          Q (a.1⁻¹, a.2⁻¹) * R ((z * a.2 * w⁻¹)⁻¹, (z * a.1 * w)⁻¹) := by
  have hz' : ∀ x : G, z⁻¹ * x = x * z⁻¹ := by
    intro x
    calc z⁻¹ * x = z⁻¹ * (x * z) * z⁻¹ := by group
      _ = z⁻¹ * (z * x) * z⁻¹ := by rw [hz x]
      _ = x * z⁻¹ := by group
  calc ∑ g : (G × G) × (G × G),
        Q (z * g.1.1 * g.2.1, z * g.1.2 * g.2.2) * R (g.1.1 * g.2.2, g.1.2 * g.2.1)
      = ∑ y : (G × G) × (G × G),
          Q (y.1.1⁻¹, y.1.2⁻¹) * R ((z * y.1.2 * y.2.1⁻¹)⁻¹, (z * y.1.1 * y.2.1)⁻¹) := by
        refine (Fintype.sum_equiv (chg z) _ _ (fun y => ?_)).symm
        obtain ⟨⟨a1, a2⟩, ⟨w, g2⟩⟩ := y
        simp only [chg, Equiv.coe_fn_mk]
        have e1 : z * (w * g2) * (g2⁻¹ * w⁻¹ * z⁻¹ * a1⁻¹) = a1⁻¹ := by group
        have e2 : z * g2 * (g2⁻¹ * z⁻¹ * a2⁻¹) = a2⁻¹ := by group
        have e3 : w * g2 * (g2⁻¹ * z⁻¹ * a2⁻¹) = (z * a2 * w⁻¹)⁻¹ := by
          rw [show (z * a2 * w⁻¹)⁻¹ = w * (a2⁻¹ * z⁻¹) by group, ← hz' a2⁻¹]; group
        have e4 : g2 * (g2⁻¹ * w⁻¹ * z⁻¹ * a1⁻¹) = (z * a1 * w)⁻¹ := by
          rw [show (z * a1 * w)⁻¹ = w⁻¹ * (a1⁻¹ * z⁻¹) by group, ← hz' a1⁻¹]; group
        rw [e1, e2, e3, e4]
    _ = (Fintype.card G : ℂ) * ∑ a : G × G, ∑ w : G,
          Q (a.1⁻¹, a.2⁻¹) * R ((z * a.2 * w⁻¹)⁻¹, (z * a.1 * w)⁻¹) := by
        conv_lhs => rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The common normal form of both averages. -/
def Wf (Q R : G × G → ℂ) (z : G) : ℂ :=
  ∑ a : G × G, ∑ w : G, Q (a.1⁻¹, a.2⁻¹) * R ((z * a.2 * w⁻¹)⁻¹, (z * a.1 * w)⁻¹)

lemma sum_T' (z : G) (hz : ∀ x : G, z * x = x * z) (Q R : G × G → ℂ) :
    ∑ g : (G × G) × (G × G),
        Q (z * g.1.1 * g.2.1, z * g.1.2 * g.2.2) * R (g.1.1 * g.2.2, g.1.2 * g.2.1)
      = (Fintype.card G : ℂ) * Wf Q R z :=
  sum_T z hz Q R

lemma dot_identity (ζ : G) (Q R : G × G → ℂ) :
    (fun a : G × G => Q (a.1⁻¹, a.2⁻¹)) ⬝ᵥ
        ((1 - phaseP ζ) * mixingK G).mulVec (fun c => R (c.2⁻¹, c.1⁻¹))
      = (Fintype.card G : ℂ)⁻¹ * (Wf Q R 1 - (3 : ℂ)⁻¹ * ∑ j : ZMod 3, Wf Q R (ζ ^ j.val)) := by
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have h1 : (fun a : G × G => Q (a.1⁻¹, a.2⁻¹)) ⬝ᵥ (mixingK G).mulVec (fun c => R (c.2⁻¹, c.1⁻¹))
      = (Fintype.card G : ℂ)⁻¹ * Wf Q R 1 := by
    simp only [dotProduct, mixingK_mulVec, Wf, Finset.mul_sum, one_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun w _ => ?_))
    ring
  have h2 : (fun a : G × G => Q (a.1⁻¹, a.2⁻¹)) ⬝ᵥ
        (phaseP ζ).mulVec ((mixingK G).mulVec (fun c => R (c.2⁻¹, c.1⁻¹)))
      = (Fintype.card G : ℂ)⁻¹ * ((3 : ℂ)⁻¹ * ∑ j : ZMod 3, Wf Q R (ζ ^ j.val)) := by
    simp only [dotProduct, phaseP_mulVec, mixingK_mulVec, Wf, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun w _ => ?_)))
    ring
  rw [h1, h2]
  ring

lemma dot_le {ι : Type} [Fintype ι] (q y : ι → ℂ) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ‖q ⬝ᵥ y‖ ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  calc ‖q ⬝ᵥ y‖ = ‖∑ i, q i * y i‖ := rfl
    _ ≤ ∑ i, ‖q i * y i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖y i‖ := Finset.sum_le_sum (fun i _ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hq i))
    _ ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        apply Real.le_sqrt_of_sq_le
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖y i‖)
        simpa [Finset.card_univ] using this

lemma vec_le {ι : Type} [Fintype ι] (v : ι → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt (Fintype.card ι) := by
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
        have h0 := norm_nonneg (v i)
        have h1 := hv i
        nlinarith)
    _ = Fintype.card ι := by simp

end L55

open L55 in
/-- Lemma 5.5, p. 27, equation (9), with independent uniform choices. -/
theorem solution (G : Type) [Group G] [Fintype G] (ζ : G) (D : ℕ)
    (hζ : CentralThree ζ) (hD : DimensionGap ζ D)
    (Q R : G × G → ℂ) (hQ : ∀ t, ‖Q t‖ ≤ 1) (hR : ∀ t, ‖R t‖ ≤ 1) :
    ‖uniformAverage (fun g : (G × G) × (G × G) =>
        Q (g.1.1 * g.2.1, g.1.2 * g.2.2) * R (g.1.1 * g.2.2, g.1.2 * g.2.1)) -
      uniformAverage (fun t : ((G × G) × (G × G)) × ZMod 3 =>
        Q (ζ ^ t.2.val * t.1.1.1 * t.1.2.1, ζ ^ t.2.val * t.1.1.2 * t.1.2.2) *
          R (t.1.1.1 * t.1.2.2, t.1.1.2 * t.1.2.1))‖ ≤ 1 / (D : ℝ) := by
  have hNpos : 0 < Fintype.card G := Fintype.card_pos
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNr : (0 : ℝ) < Fintype.card G := by exact_mod_cast hNpos
  have hcent : ∀ n : ℕ, ∀ x : G, ζ ^ n * x = x * ζ ^ n := fun n x =>
    ((Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hζ.1 n)) x).symm
  have hS1 : ∑ g : (G × G) × (G × G),
        Q (g.1.1 * g.2.1, g.1.2 * g.2.2) * R (g.1.1 * g.2.2, g.1.2 * g.2.1)
      = (Fintype.card G : ℂ) * Wf Q R 1 := by
    have := sum_T' (1 : G) (fun x => by simp) Q R
    simp only [one_mul] at this
    exact this
  have hS2 : ∑ t : ((G × G) × (G × G)) × ZMod 3,
        Q (ζ ^ t.2.val * t.1.1.1 * t.1.2.1, ζ ^ t.2.val * t.1.1.2 * t.1.2.2) *
          R (t.1.1.1 * t.1.2.2, t.1.1.2 * t.1.2.1)
      = (Fintype.card G : ℂ) * ∑ j : ZMod 3, Wf Q R (ζ ^ j.val) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact sum_T' (ζ ^ j.val) (hcent j.val) Q R
  have key : uniformAverage (fun g : (G × G) × (G × G) =>
        Q (g.1.1 * g.2.1, g.1.2 * g.2.2) * R (g.1.1 * g.2.2, g.1.2 * g.2.1)) -
      uniformAverage (fun t : ((G × G) × (G × G)) × ZMod 3 =>
        Q (ζ ^ t.2.val * t.1.1.1 * t.1.2.1, ζ ^ t.2.val * t.1.1.2 * t.1.2.2) *
          R (t.1.1.1 * t.1.2.2, t.1.1.2 * t.1.2.1))
      = ((Fintype.card G : ℂ) ^ 2)⁻¹ *
          ((fun a : G × G => Q (a.1⁻¹, a.2⁻¹)) ⬝ᵥ
            ((1 - phaseP ζ) * mixingK G).mulVec (fun c => R (c.2⁻¹, c.1⁻¹))) := by
    rw [dot_identity]
    simp only [uniformAverage, Complex.real_smul, Fintype.card_prod, ZMod.card]
    rw [hS1, hS2]
    push_cast
    field_simp
  rw [key, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hdot := dot_le (fun a : G × G => Q (a.1⁻¹, a.2⁻¹))
    (((1 - phaseP ζ) * mixingK G).mulVec (fun c => R (c.2⁻¹, c.1⁻¹))) (fun a => hQ _)
  have hAv := vecNorm_mulVec_le ((1 - phaseP ζ) * mixingK G) (fun c => R (c.2⁻¹, c.1⁻¹))
  have hvle := vec_le (fun c : G × G => R (c.2⁻¹, c.1⁻¹)) (fun c => hR _)
  have h56 := EntAssistOneWay.Separation.lemma_5_6 G ζ D hζ hD
  have hcard : Real.sqrt (Fintype.card (G × G)) = Fintype.card G := by
    rw [Fintype.card_prod]; push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg _)
  rw [hcard] at hdot hvle
  have hnorm0 : 0 ≤ EntAssistOneWay.Separation.spectralNorm ((1 - phaseP ζ) * mixingK G) := by
    simp only [EntAssistOneWay.Separation.spectralNorm, SYKEdge.opNorm]
    exact norm_nonneg _
  calc ((Fintype.card G : ℝ) ^ 2)⁻¹ *
        ‖(fun a : G × G => Q (a.1⁻¹, a.2⁻¹)) ⬝ᵥ
            ((1 - phaseP ζ) * mixingK G).mulVec (fun c => R (c.2⁻¹, c.1⁻¹))‖
      ≤ ((Fintype.card G : ℝ) ^ 2)⁻¹ * ((Fintype.card G : ℝ) *
          (EntAssistOneWay.Separation.spectralNorm ((1 - phaseP ζ) * mixingK G) *
            (Fintype.card G : ℝ))) := by
        gcongr
        calc _ ≤ _ := hdot
          _ ≤ (Fintype.card G : ℝ) *
              (EntAssistOneWay.Separation.spectralNorm ((1 - phaseP ζ) * mixingK G) *
                Real.sqrt (∑ c : G × G, ‖R (c.2⁻¹, c.1⁻¹)‖ ^ 2)) := by gcongr
          _ ≤ _ := by gcongr
    _ = EntAssistOneWay.Separation.spectralNorm ((1 - phaseP ζ) * mixingK G) := by
        field_simp
    _ ≤ 1 / (D : ℝ) := h56

end
