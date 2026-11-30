-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_tower_of_integrable_slice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:52.078435+00:00
-- url     : https://prove2.me/submissions/abe4cf88-6ab6-489e-b466-1ff544a8d610

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (k : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_meas : Measurable f)
    (hslice : Integrable (fun y => f (fun j => if j.val < k.val then x j else y j)) μˢ) :
    condExpFirstK (μs := μs) k.castSucc f x =
    condExpExceptCoord (μs := μs) k (condExpFirstK (μs := μs) k.succ f) x := by
  unfold condExpFirstK condExpExceptCoord

  -- The MeasurePreserving property for (z, w) ↦ update w k z
  have hmp : MeasurePreserving (fun p : Ω × (Fin n → Ω) => Function.update p.2 k p.1)
             ((μs k).prod μˢ) μˢ := by
    constructor
    · have : (fun p : Ω × (Fin n → Ω) => Function.update p.2 k p.1) =
             (fun q : (Fin n → Ω) × Ω => Function.update q.1 k q.2) ∘ Prod.swap := rfl
      rw [this]
      exact (measurable_update' (a := k)).comp measurable_swap
    · exact map_update_prod_pi k

  -- Define G for clarity
  let G : Ω → (Fin n → Ω) → ℝ := fun z w =>
    f (fun j => if j.val < k.val then x j else if j = k then z else w j)

  -- Note: k.castSucc.val = k.val (castSucc preserves the value)
  have hcast : (k.castSucc : Fin (n + 1)).val = k.val := Fin.val_castSucc k

  -- Show LHS integrand equals G (y k) y
  have hLHS_eq : ∀ y : Fin n → Ω,
      f (fun j => if j.val < (k.castSucc : Fin (n + 1)).val then x j else y j) = G (y k) y := by
    intro y
    congr 1 with j
    simp only [hcast]
    by_cases hj_lt : j.val < k.val
    · simp [hj_lt]
    · simp only [hj_lt, ↓reduceIte]
      by_cases hj_eq : j = k
      · simp [hj_eq]
      · simp [hj_eq]

  -- Show RHS inner integrand equals G z w
  have hRHS_eq : ∀ z : Ω, ∀ w : Fin n → Ω,
      (fun j => if j.val < (k.succ : Fin (n + 1)).val then
           (Function.update x k z) j else w j) = (fun j => if j.val < k.val then x j else if j = k then z else w j) := by
    intro z w
    ext j
    simp only [Fin.val_succ]
    by_cases hj_lt : j.val < k.val
    · -- j < k implies j < k + 1 and j ≠ k
      have hj_lt_succ : j.val < k.val + 1 := Nat.lt_succ_of_lt hj_lt
      have hj_ne : j ≠ k := fun h => by simp [h] at hj_lt
      simp only [hj_lt_succ, ↓reduceIte, hj_lt]
      rw [Function.update_of_ne hj_ne]
    · -- j ≥ k, so either j = k or j > k
      by_cases hj_eq : j = k
      · -- j = k: j.val = k.val < k.val + 1
        simp only [hj_eq, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl]
        exact Function.update_self k z x
      · -- j ≠ k and j.val ≥ k.val, so j.val > k.val, so j.val ≥ k.val + 1
        have hj_gt : j.val > k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hj_lt) (fun h => hj_eq (Fin.ext h.symm))
        have hj_ge_succ : ¬(j.val < k.val + 1) := Nat.not_lt_of_ge hj_gt
        simp only [hj_ge_succ, ↓reduceIte, hj_lt, hj_eq]

  -- Rewrite both sides using the simplified forms
  conv_lhs =>
    rw [integral_congr_ae (Eventually.of_forall hLHS_eq)]

  -- For RHS, show the inner integrand equals G z w
  have hRHS_eq_G : ∀ z : Ω, ∀ w : Fin n → Ω,
      f (fun j => if j.val < (k.succ : Fin (n + 1)).val then
           (Function.update x k z) j else w j) = G z w := by
    intro z w
    rw [hRHS_eq]

  -- Show the RHS inner integral has equal integrand to G z w
  have hRHS_inner_eq : ∀ z : Ω, ∀ w : Fin n → Ω,
      f (fun j => if j.val < (k.succ : Fin (n + 1)).val then
           (if j = k then z else x j) else w j) = G z w := by
    intro z w
    congr 1 with j
    simp only [Fin.val_succ]
    by_cases hj_lt : j.val < k.val
    · have hj_ne : j ≠ k := fun h => by simp [h] at hj_lt
      have hj_lt_succ : j.val < k.val + 1 := Nat.lt_succ_of_lt hj_lt
      simp only [hj_lt_succ, ↓reduceIte, hj_ne, hj_lt]
    · by_cases hj_eq : j = k
      · subst hj_eq
        simp only [Nat.lt_succ_self, ↓reduceIte, hj_lt]
      · have hj_gt : j.val > k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hj_lt) (fun h => hj_eq (Fin.ext h.symm))
        have hj_ge_succ : ¬(j.val < k.val + 1) := Nat.not_lt_of_ge hj_gt
        simp only [hj_ge_succ, ↓reduceIte, hj_lt, hj_eq]

  -- Show: for all w, the integrand in the unfolded RHS equals f(...) with (if j = k then z else x j)
  have hRHS_update_eq : ∀ z : Ω, ∀ w : Fin n → Ω, ∀ j : Fin n,
      (if j.val < (k.succ : Fin (n + 1)).val then (Function.update x k z) j else w j) =
      (if j.val < (k.succ : Fin (n + 1)).val then (if j = k then z else x j) else w j) := by
    intro z w j
    by_cases h : j.val < (k.succ : Fin (n + 1)).val
    · simp only [h, ↓reduceIte]
      by_cases hj_eq : j = k
      · subst hj_eq; simp only [Function.update_self, ↓reduceIte]
      · simp only [hj_eq, ↓reduceIte, Function.update_of_ne hj_eq]
    · simp only [h, ↓reduceIte]

  -- Now use the simplified form
  have hRHS_simp : ∀ z : Ω, ∀ w : Fin n → Ω,
      (fun j => if j.val < (k.succ : Fin (n + 1)).val then (Function.update x k z) j else w j) =
      (fun j => if j.val < (k.succ : Fin (n + 1)).val then (if j = k then z else x j) else w j) := by
    intro z w; ext j; exact hRHS_update_eq z w j

  have hRHS_eq_G' : ∀ z : Ω, ∀ w : Fin n → Ω,
      f (fun j => if j.val < (k.succ : Fin (n + 1)).val then
           (Function.update x k z) j else w j) = G z w := by
    intro z w
    rw [hRHS_simp z w]
    exact hRHS_inner_eq z w

  -- Create a version that works with the actual unfolded expression
  have hRHS_int_eq : ∀ z : Ω,
      (fun w : Fin n → Ω => f (fun j => if j.val < (k.succ : Fin (n + 1)).val then
           (Function.update x k z) j else w j)) =
      (fun w : Fin n → Ω => G z w) := by
    intro z; ext w; exact hRHS_eq_G' z w

  conv_rhs =>
    arg 2
    ext z
    -- First beta-reduce the function application
    simp only []
    rw [integral_congr_ae (Eventually.of_forall (fun w => hRHS_eq_G' z w))]

  -- G z (update w k z) = G z w since G ignores coord k in w
  have hG_update : ∀ z : Ω, ∀ w : Fin n → Ω,
      G z (Function.update w k z) = G z w := by
    intro z w
    simp only [G]
    congr 1 with j
    by_cases hj_lt : j.val < k.val
    · simp [hj_lt]
    · by_cases hj_eq : j = k
      · simp [hj_eq]
      · simp only [hj_lt, ↓reduceIte, hj_eq]
        rw [Function.update_of_ne hj_eq]

  -- Establish measurability of G
  have hG_meas : Measurable (fun p : Ω × (Fin n → Ω) => G p.1 p.2) := by
    simp only [G]
    apply hf_meas.comp
    apply measurable_pi_lambda
    intro j
    by_cases hj_lt : j.val < k.val
    · -- j < k: returns x j (constant)
      simp only [hj_lt, ↓reduceIte]
      exact measurable_const
    · by_cases hj_eq : j = k
      · -- j = k: returns z (first component)
        subst hj_eq
        simp only [lt_irrefl, ↓reduceIte]
        exact measurable_fst
      · -- j > k: returns w j (from second component)
        simp only [hj_lt, hj_eq, ↓reduceIte]
        exact (measurable_pi_apply j).comp measurable_snd

  -- Integrability of G on product via measure-preserving map
  have hG_int_prod : Integrable (fun p : Ω × (Fin n → Ω) => G p.1 p.2) ((μs k).prod μˢ) := by
      -- Key: G p.1 p.2 = slice_func (update p.2 k p.1) where slice_func is integrable
      -- Define slice_func
      let slice_func : (Fin n → Ω) → ℝ := fun y => f (fun j => if j.val < k.val then x j else y j)
      -- Show G p.1 p.2 = slice_func (update p.2 k p.1)
      have h_eq : (fun p : Ω × (Fin n → Ω) => G p.1 p.2) =
                  slice_func ∘ (fun p => Function.update p.2 k p.1) := by
        ext p
        simp only [slice_func, G, Function.comp_apply]
        congr 1 with j
        by_cases hj_lt : j.val < k.val
        · simp only [hj_lt, ↓reduceIte]
        · simp only [hj_lt, ↓reduceIte]
          by_cases hj_eq : j = k
          · rw [hj_eq, if_pos rfl, Function.update_self]
          · simp only [if_neg hj_eq, Function.update_of_ne hj_eq]
      rw [h_eq]
      -- slice_func is integrable on μˢ by hslice
      have hslice' : Integrable slice_func μˢ := hslice
      -- Use measure-preserving to transfer integrability
      exact (hmp.integrable_comp hslice'.aestronglyMeasurable).mpr hslice'

  -- Step 1: LHS integral equals product integral via measure-preserving
  have h1 : ∫ y, G (y k) y ∂μˢ = ∫ p, G p.1 (Function.update p.2 k p.1) ∂((μs k).prod μˢ) := by
    have hG_slice_meas : Measurable (fun y => G (y k) y) :=
      hG_meas.comp (Measurable.prodMk (measurable_pi_apply k) measurable_id)
    -- Use measure-preserving and integral_map
    calc ∫ y, G (y k) y ∂μˢ
        = ∫ y, G (y k) y ∂(Measure.map (fun p => Function.update p.2 k p.1) ((μs k).prod μˢ)) := by
            rw [hmp.map_eq]
      _ = ∫ p, G ((Function.update p.2 k p.1) k) (Function.update p.2 k p.1) ∂((μs k).prod μˢ) := by
            rw [integral_map hmp.aemeasurable hG_slice_meas.aestronglyMeasurable]
      _ = ∫ p, G p.1 (Function.update p.2 k p.1) ∂((μs k).prod μˢ) := by
            apply integral_congr_ae
            filter_upwards with p
            simp only [Function.update_self]

  -- Step 2: Simplify using hG_update
  have h2 : ∫ p, G p.1 (Function.update p.2 k p.1) ∂((μs k).prod μˢ) =
            ∫ p, G p.1 p.2 ∂((μs k).prod μˢ) := by
    apply integral_congr_ae
    filter_upwards with p
    exact hG_update p.1 p.2

  -- Step 3: Apply Fubini
  have h3 : ∫ p, G p.1 p.2 ∂((μs k).prod μˢ) = ∫ z, ∫ w, G z w ∂μˢ ∂(μs k) := by
    exact integral_prod (fun p : Ω × (Fin n → Ω) => G p.1 p.2) hG_int_prod

  rw [h1, h2, h3]
end SubAddEnt
