-- Prove2me | solution 1 for LevyStochCalc.Driver.indep_comap_levyCellProfileStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:31:38.995134+00:00
-- url     : https://prove2.me/submissions/95bf0d06-c403-48c5-8f88-5136c43d2692

import Definitions.hex_07.hex_8e.Def_LevyStochCalc_Driver_CellProfileStep_F000
import Theorems.hex_70.hex_57.Thm_LevyStochCalc_Driver_LevyDriver_indep_stepSigma
import Theorems.hex_42.hex_47.Thm_LevyStochCalc_Probability_indep_comap_of_tendsto_ae
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace LevyStochCalc.Driver
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d q : ℕ}
theorem _root_.solution (D : LevyDriver.{u, v, w} P d ν) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) {ζ : Fin q → E → ℝ} (hζm : ∀ r, MemLp (ζ r) 2 ν) :
    Indep (MeasurableSpace.comap (levyCellProfileStep D s t ζ) inferInstance)
      (D.filtration s) P := by
  classical
  obtain ⟨G, ns, hae⟩ := exists_seq_tendsto_ae_stepIntegral_family D.N hζm hs hst.le
  set X : ℕ → Ω → Fin (d + q) → ℝ := fun i ω =>
    Fin.append (fun j => (D.W.W j).W t ω - (D.W.W j).W s ω)
      (fun r => (G r (ns i)).stepIntegral D.N s t ω) with hXdef
  have hXcast : ∀ i ω (j : Fin d), X i ω (Fin.castAdd q j)
      = (D.W.W j).W t ω - (D.W.W j).W s ω := by
    intro i ω j
    simp [hXdef]
  have hXnat : ∀ i ω (r : Fin q), X i ω (Fin.natAdd d r)
      = (G r (ns i)).stepIntegral D.N s t ω := by
    intro i ω r
    simp [hXdef]
  have hXm : ∀ i, Measurable (X i) := by
    intro i
    refine measurable_pi_lambda _ fun k => ?_
    refine Fin.addCases ?_ ?_ k
    · intro j
      simp only [hXcast]
      exact ((D.W.W j).measurable_eval t).sub ((D.W.W j).measurable_eval s)
    · intro r
      simp only [hXnat]
      exact D.measurable_stepIntegral (G r (ns i)) s t
  have hind : ∀ i, Indep (D.filtration s) (MeasurableSpace.comap (X i) inferInstance) P := by
    intro i
    obtain ⟨e⟩ : Nonempty ((Σ r : Fin q, Fin ((G r (ns i)).K))
        ≃ Fin (Fintype.card (Σ r : Fin q, Fin ((G r (ns i)).K)))) := ⟨Fintype.equivFin _⟩
    obtain ⟨B, hB⟩ : ∃ B : (Σ r : Fin q, Fin ((G r (ns i)).K)) → Set E,
        ∀ (r : Fin q) (l : Fin ((G r (ns i)).K)), B ⟨r, l⟩ = (G r (ns i)).B l :=
      ⟨fun x => (G x.1 (ns i)).B x.2, fun _ _ => rfl⟩
    have hBm : ∀ x, MeasurableSet (B x) := by
      rintro ⟨r, l⟩
      rw [hB]
      exact (G r (ns i)).B_measurable l
    refine (indep_of_indep_of_le_left (D.indep_stepSigma
        (fun k => Set.Ioc s t ×ˢ B (e.symm k))
        (fun k => measurableSet_Ioc.prod (hBm (e.symm k)))
        hs hst (fun _ => Set.prod_mono Set.Ioc_subset_Ioi_self (Set.subset_univ _))) ?_).symm
    rw [show MeasurableSpace.comap (X i) inferInstance
        = ⨆ k, MeasurableSpace.comap (fun ω => X i ω k) inferInstance from
      Probability.comap_pi_eq_iSup fun k ω => X i ω k]
    refine iSup_le fun k => ?_
    refine Fin.addCases ?_ ?_ k
    · intro j
      simp only [funext fun ω => hXcast i ω j]
      exact le_sup_of_le_left (le_iSup (fun j => D.incrementSigma j s t) j)
    · intro r
      simp only [funext fun ω => hXnat i ω r]
      refine (D.comap_stepIntegral_le (G r (ns i)) s t).trans (iSup_le fun l => ?_)
      refine le_sup_of_le_right (le_iSup_of_le (e ⟨r, l⟩) (le_of_eq ?_))
      simp only [Equiv.symm_apply_apply, hB]
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun i => X i ω) atTop (nhds (levyCellProfileStep D s t ζ ω)) := by
    filter_upwards [hae, ae_all_iff.2 fun r : Fin q =>
      Poisson.compensatedProfileRepr_ae_eq (D.filtration t) D.N (ζ r) s t] with ω hω hrepr
    refine tendsto_pi_nhds.2 fun k => ?_
    refine Fin.addCases ?_ ?_ k
    · intro j
      simp only [hXcast, levyCellProfileStep_castAdd]
      exact tendsto_const_nhds
    · intro r
      simp only [hXnat, levyCellProfileStep_natAdd, hrepr r]
      exact hω r
  exact (Probability.indep_comap_of_tendsto_ae (D.filtration.le s) hXm
    (measurable_levyCellProfileStep D s t ζ) hind hlim).symm
end LevyStochCalc.Driver
