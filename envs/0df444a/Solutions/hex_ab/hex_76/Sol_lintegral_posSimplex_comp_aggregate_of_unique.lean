-- Prove2me | solution 1 for lintegral_posSimplex_comp_aggregate_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:37.935168+00:00
-- url     : https://prove2.me/submissions/e6bb1197-9a13-4ec2-bb7d-daf6193562b4

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
public import Theorems.hex_57.hex_c2.Thm_lintegral_posSimplex_comp_sum


set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution
    {α β : Type*} [Fintype α] [Fintype β] [Unique β]
    (f : α → β) (hf : Function.Surjective f) (r : ℝ) (hr : 0 ≤ r)
    (g : (β → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (FunOnFinite.linearMap ℝ ℝ f x) =
      ∫⁻ z in posSimplex β r, g z * posSimplexAggregateDensity f z := by
  let _ : Nonempty α := ⟨Classical.choose (hf default)⟩
  let e := MeasurableEquiv.piUnique (fun _ : β => ℝ)
  have hmp := volume_preserving_piUnique (fun _ : β => ℝ)
  have he_symm (s : ℝ) : e.symm s = fun _ : β => s := by
    funext j
    exact congrArg (e.symm s) (Subsingleton.elim j default)
  have hsimplex : e ⁻¹' Set.Icc (0 : ℝ) r = posSimplex β r := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Icc]
    change (0 ≤ z default ∧ z default ≤ r) ↔
      (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ r
    constructor
    · rintro ⟨h0, hr⟩
      exact ⟨fun j => by simpa [Subsingleton.elim j default] using h0, by simpa using hr⟩
    · rintro ⟨h0, hr⟩
      exact ⟨h0 default, by simpa using hr⟩
  have hagg (x : α → ℝ) :
      FunOnFinite.linearMap ℝ ℝ f x = fun _ : β => ∑ i, x i := by
    funext k
    rw [FunOnFinite.linearMap_apply_apply]
    congr 1
    ext i
    simp [Subsingleton.elim (f i) k]
  rw [show (fun x => g (FunOnFinite.linearMap ℝ ℝ f x)) =
      (fun x => g (fun _ : β => ∑ i, x i)) by funext x; rw [hagg]]
  have hg' : Measurable (fun s : ℝ => g (fun _ : β => s)) := by
    exact hg.comp (by fun_prop)
  rw [lintegral_posSimplex_comp_sum r hr (fun s => g (fun _ : β => s)) hg']
  have hfiber : Fintype.card {i : α // f i = default} = Fintype.card α := by
    apply Fintype.card_congr
    exact
      { toFun := Subtype.val
        invFun := fun i => ⟨i, Subsingleton.elim (f i) default⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun _ => rfl }
  calc
    (∫⁻ s in Set.Icc (0 : ℝ) r,
        (g fun _ : β => s) *
          (ENNReal.ofReal s ^ (Fintype.card α - 1) /
            Nat.factorial (Fintype.card α - 1))) =
        ∫⁻ s in Set.Icc (0 : ℝ) r,
          g (e.symm s) * posSimplexAggregateDensity f (e.symm s) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro s _
      change (g fun _ : β => s) * _ = g (e.symm s) * _
      rw [he_symm]
      congr 1
      simp only [posSimplexAggregateDensity]
      rw [Fintype.prod_unique, hfiber]
    _ = ∫⁻ z in e ⁻¹' Set.Icc (0 : ℝ) r,
        g z * posSimplexAggregateDensity f z := by
      have hchange := (hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun s => g (e.symm s) * posSimplexAggregateDensity f (e.symm s))
        (Set.Icc (0 : ℝ) r)).symm
      calc
        _ = ∫⁻ z in e ⁻¹' Set.Icc (0 : ℝ) r,
              g (e.symm (e z)) * posSimplexAggregateDensity f (e.symm (e z)) := hchange
        _ = _ := by
          apply setLIntegral_congr_fun (measurableSet_Icc.preimage e.measurable)
          intro z _
          change g (e.symm (e z)) * posSimplexAggregateDensity f (e.symm (e z)) = _
          rw [e.symm_apply_apply]
    _ = ∫⁻ z in posSimplex β r, g z * posSimplexAggregateDensity f z := by rw [hsimplex]
