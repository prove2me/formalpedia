-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cpt_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:14.350838+00:00
-- url     : https://prove2.me/submissions/d3c3a821-9047-4540-bd3b-cfe6ffaccaf6

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_40.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_symm_mem
import Theorems.hex_29.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_compact
import Theorems.hex_bd.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_subset
import Theorems.hex_fb.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_aesm
import Theorems.hex_25.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_abs_max
import Theorems.hex_f4.hex_7b.Thm_ReciprocityTheory_AnForm_M_chi_le_one
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution [CompactSpace X] (A : FinHolAtlas e X) (P : ChartPartition A)
    (Φ : Fin e → LocPot X) {K U : Set X} (hK : IsClosed K) (hKU : K ⊆ U) (j : Fin A.n)
    (hc : ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {G : X → ℝ} (hG : Measurable G) {B : ℝ} (hB : ∀ x ∈ K, |G x| ≤ B) :
    IntegrableOn (fun y => G ((A.chart j).symm y) * max (cptW A P Φ j y) 0) (cptSet A P K j) := by
  have hCc := cptSet_compact A P hK j
  obtain ⟨L, hL⟩ := hCc.exists_bound_of_continuousOn
    (hc.mono (cptSet_subset A P hKU j))
  haveI : IsFiniteMeasure (volume.restrict (cptSet A P K j)) :=
    ⟨by simpa using hCc.measure_lt_top⟩
  refine Integrable.of_bound (cpt_aesm A P Φ hK hKU j hc hG) (B * L)
    (ae_restrict_of_forall_mem hCc.measurableSet fun y hy => ?_)
  have hx := cptSet_symm_mem A P K j hy
  have a2 : |max (cptW A P Φ j y) 0| ≤ L :=
    cpt_abs_max (P.nonneg j _) (chi_le_one P j _) (by simpa [Real.norm_eq_abs] using hL y hy)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB _ hx) a2 (abs_nonneg _) ((abs_nonneg _).trans (hB _ hx))
end GlobalTheory.CompanionTheory.Ar.Giv
