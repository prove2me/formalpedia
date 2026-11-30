-- Prove2me | solution 1 for condExpExceptCoord_comm_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:22.169903+00:00
-- url     : https://prove2.me/submissions/8ea8d5c7-ef5c-4305-81e9-2e236d077fd1

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution {i j : Fin n} (hij : i ≠ j) (f : (Fin n → Ω) → ℝ)
    (hf : Integrable f μˢ) :
    condExpExceptCoord (μs := μs) i (condExpExceptCoord (μs := μs) j f) =ᶠ[ae μˢ]
    condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) i f) := by
  -- Both sides don't depend on coordinates i and j
  -- For the a.e. equality, we use Fubini to swap integration orders
  unfold condExpExceptCoord
  -- The key is that updates on different coordinates commute
  have hcomm : ∀ x y z, f (Function.update (Function.update x i y) j z) =
      f (Function.update (Function.update x j z) i y) := by
    intros x y z
    rw [Function.update_comm hij]
  -- Define the map φ : μˢ × μ × μ → μˢ that updates coordinates i and j
  -- The function (x, y, z) ↦ f(update (update x i y) j z) is integrable on μˢ × μ × μ
  -- by measure-preserving composition
  have hmp : MeasurePreserving
      (fun p : (Fin n → Ω) × Ω × Ω => Function.update (Function.update p.1 i p.2.1) j p.2.2)
      (μˢ.prod ((μs i).prod (μs j))) μˢ := by
    constructor
    · -- Measurability: compose update operations
      have h1 : Measurable (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) := measurable_update' (a := i)
      have h2 : Measurable (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) := measurable_update' (a := j)
      have h3 : Measurable (fun p : (Fin n → Ω) × Ω × Ω => (p.1, p.2.1)) :=
        Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)
      have h4 : Measurable (fun p : (Fin n → Ω) × Ω × Ω => (Function.update p.1 i p.2.1, p.2.2)) :=
        Measurable.prodMk (h1.comp h3) (measurable_snd.comp measurable_snd)
      exact h2.comp h4
    · -- The map is measure-preserving since it's a product structure
      -- Use Measure.pi_eq to prove equality via rectangle sets
      symm
      apply Measure.pi_eq
      intro s hs
      rw [Measure.map_apply]
      · -- Compute preimage of rectangle set
        -- Preimage of ∏ₖ s(k) under (x, (y, z)) ↦ update (update x i y) j z
        -- The result at coord k is: if k = j then z, else if k = i then y, else x(k)
        -- So preimage is {(x, (y, z)) : z ∈ s j, y ∈ s i, ∀ k ≠ i,j, x(k) ∈ s(k)}
        have preimage_eq : (fun p : (Fin n → Ω) × Ω × Ω =>
            Function.update (Function.update p.1 i p.2.1) j p.2.2) ⁻¹' (Set.univ.pi s) =
            (Set.univ.pi (fun k => if k = i ∨ k = j then Set.univ else s k)) ×ˢ ((s i) ×ˢ (s j)) := by
          ext ⟨x, y, z⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
          constructor
          · intro h
            constructor
            · intro k
              by_cases hki : k = i
              · simp [hki]
              · by_cases hkj : k = j
                · simp [hkj]
                · have := h k
                  simp only [Function.update_of_ne hkj, Function.update_of_ne hki] at this
                  simp [hki, hkj, this]
            · constructor
              · have := h i
                rw [Function.update_of_ne hij, Function.update_self] at this
                exact this
              · have := h j
                rw [Function.update_self] at this
                exact this
          · intro ⟨hx, hy, hz⟩ k
            by_cases hkj : k = j
            · subst hkj; simp only [Function.update_self]; exact hz
            · by_cases hki : k = i
              · subst hki; rw [Function.update_of_ne hij, Function.update_self]; exact hy
              · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]
                have := hx k; simp only [hki, hkj, or_self, ↓reduceIte] at this; exact this
        rw [preimage_eq]
        -- Measure of product set
        rw [Measure.prod_prod, Measure.prod_prod]
        -- Compute the pi measure factor
        have pi_eq : μˢ (Set.univ.pi (fun k => if k = i ∨ k = j then Set.univ else s k)) =
            ∏ k : Fin n, (if k = i ∨ k = j then 1 else (μs k) (s k)) := by
          rw [Measure.pi_pi]
          congr 1 with k
          by_cases hki : k = i
          · simp [hki]
          · by_cases hkj : k = j
            · simp [hkj]
            · simp [hki, hkj]
        rw [pi_eq]
        -- Goal: (∏ k, if k=i∨k=j then 1 else μ(s k)) * (μ(s i) * μ(s j)) = ∏ k, μ(s k)
        -- Extract i and j from the product
        have h1 : ∏ k : Fin n, (if k = i ∨ k = j then (1 : ENNReal) else (μs k) (s k)) =
                  ∏ k ∈ (Finset.univ.erase i).erase j, (μs k) (s k) := by
          rw [← Fintype.prod_extend_by_one ((Finset.univ.erase i).erase j) (fun k => (μs k) (s k))]
          congr 1 with k
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
          by_cases hki : k = i
          · simp [hki]
          · by_cases hkj : k = j
            · simp [hkj]
            · simp [hki, hkj]
        rw [h1]
        -- Now: (∏_{k≠i,j} μ(s k)) * μ(s i) * μ(s j) = ∏_k μ(s k)
        have hmemi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hmemj : j ∈ Finset.univ := Finset.mem_univ j
        calc (∏ k ∈ (Finset.univ.erase i).erase j, (μs k) (s k)) * ((μs i) (s i) * (μs j) (s j))
          _ = (∏ k ∈ (Finset.univ.erase i).erase j, (μs k) (s k)) * (μs i) (s i) * (μs j) (s j) := by ring
          _ = (∏ k ∈ Finset.univ.erase j, (μs k) (s k)) * (μs j) (s j) := by
              have : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j :=
                Finset.erase_right_comm
              rw [← this, Finset.prod_erase_mul _ _ hmemi]
          _ = ∏ k, (μs k) (s k) := Finset.prod_erase_mul _ _ hmemj
      · -- Measurability of the map
        have h1 : Measurable (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) := measurable_update' (a := i)
        have h2 : Measurable (fun p : (Fin n → Ω) × Ω => Function.update p.1 j p.2) := measurable_update' (a := j)
        have h3 : Measurable (fun p : (Fin n → Ω) × Ω × Ω => (p.1, p.2.1)) :=
          Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)
        have h4 : Measurable (fun p : (Fin n → Ω) × Ω × Ω => (Function.update p.1 i p.2.1, p.2.2)) :=
          Measurable.prodMk (h1.comp h3) (measurable_snd.comp measurable_snd)
        exact h2.comp h4
      · exact MeasurableSet.univ_pi (fun k => hs k)
  have hint : Integrable (fun p : (Fin n → Ω) × Ω × Ω =>
      f (Function.update (Function.update p.1 i p.2.1) j p.2.2)) (μˢ.prod ((μs i).prod (μs j))) :=
    hmp.integrable_comp hf.aestronglyMeasurable |>.mpr hf
  -- Get a.e. slice integrability on the outer variable
  have hslice_ae : ∀ᵐ x ∂μˢ, Integrable (fun p : Ω × Ω =>
      f (Function.update (Function.update x i p.1) j p.2)) ((μs i).prod (μs j)) := by
    have := hint.prod_right_ae
    filter_upwards [this] with x hx
    simpa [Function.uncurry] using hx
  filter_upwards [hslice_ae] with x hx_int
  -- Now we can apply Fubini since we have integrability
  have hfub : ∫ y, ∫ z, f (Function.update (Function.update x i y) j z) ∂(μs j) ∂(μs i) =
              ∫ z, ∫ y, f (Function.update (Function.update x i y) j z) ∂(μs i) ∂(μs j) := by
    rw [integral_integral_swap]
    change Integrable (fun p : Ω × Ω =>
      f (Function.update (Function.update x i p.1) j p.2)) ((μs i).prod (μs j))
    exact hx_int
  rw [hfub]
  simp_rw [hcomm]
