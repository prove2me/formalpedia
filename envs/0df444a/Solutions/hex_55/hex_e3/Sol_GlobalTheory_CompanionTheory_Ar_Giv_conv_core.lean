-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.conv_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:23:45.921015+00:00
-- url     : https://prove2.me/submissions/301691c1-4fcb-446a-bd2c-4b222597d732

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_tail_split
import Theorems.hex_ee.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_tail_enorm
import Theorems.hex_b3.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_null_of_log_div
import Theorems.hex_6c.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_aesm
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_limit_props
import Theorems.hex_60.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Giv_compact_part_integrals_tendsto
import Theorems.hex_bf.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isCompact_rW_sublevel
import Theorems.hex_34.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Giv_locDens_add_ofFun_continuousOn
import Theorems.hex_d0.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailBound_holds
import Theorems.hex_ca.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tail_uniform
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_T_mixed_energy_regularization_bound
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry
import Theorems.hex_7a.hex_8b.Thm_ReciprocityTheory_AnForm_P_bdry_null
import Theorems.hex_ed.hex_52.Thm_ReciprocityTheory_AnForm_P_conv_dens
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
import Theorems.hex_7c.hex_b2.Thm_ReciprocityTheory_AnForm_P_rW_open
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
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ}
    (m : Fin n → ℕ) (W : Fin n → Set X) (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ)
    (hL : IsPotential A L) (hS : IsSection A L s) (hSNC : IsSNC A L s m W)
    (hnorm : ∀ y, logNormSec L s y ≤ 0)
    (th : Fin e → LocPot X) (ph : Fin e → X → ℝ) (phT : Fin e → ℝ → X → ℝ) (C₅ C t₀ : ℝ)
    (hW : ∀ i, IsSingWeight A L s (th i) (ph i) C₅)
    (hR : ∀ i, IsRegFamily A Θ L s (th i) (ph i) (phT i) C t₀)
    (hC2 : ∀ i, IsRegFamilyC2 A s (ph i) (phT i))
    (g : X → ℝ) (gT : ℝ → X → ℝ) (C₆ : ℝ) (hgc : ∀ t, ContinuousOn (gT t) (bdry s)ᶜ)
    (hgb : ∀ t y, y ∉ bdry s → |gT t y| ≤ C₆ * Real.log (rW L s y))
    (hgl : TendstoLocallyUniformlyOn gT g (𝓝[>] 0) (bdry s)ᶜ) :
    Integrable g (maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ)) ∧
    (∀ᶠ t in 𝓝[>] 0, Integrable (gT t) (maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ))) ∧
    Tendsto (fun t => ∫ y, gT t y ∂maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ))
      (𝓝[>] 0) (𝓝 (∫ y, g y ∂maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ))) := by
  obtain ⟨-, K₁, hK₁⟩ := GlobalTheory.T.mixed_energy_regularization_bound tailBound_holds A Θ L s m W hΘ hpos hL hS hSNC hnorm
    th ph phT C₅ C t₀ hW hR hC2
  obtain ⟨K₂, t₁, ht₁, ht₁₀, hU⟩ := tail_uniform tailBound_holds A Θ L s m W hΘ hpos hL hS hSNC
    hnorm th ph phT C₅ C t₀ hW hR
  have hB : IsClosed (bdry s) := LeviFormBoundaryTopology.isClosed_bdry hS
  have hUo : IsOpen (bdry s)ᶜ := hB.isOpen_compl
  have hlog : ∀ y, 0 ≤ Real.log (rW L s y) := fun y =>
    Real.log_nonneg (by linarith [rW_ge L s hnorm y, Real.add_one_le_exp (1 : ℝ)])
  obtain ⟨hgcont, hgbd⟩ := conv_limit_props (bdry s)ᶜ g gT (fun y => C₆ * Real.log (rW L s y))
    hgc (fun t y hy => hgb t y hy) hgl
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ t₁ := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht₁] with t ht ht'
    exact ⟨ht, ht'.2.le⟩
  have hpot : ∀ t, 0 < t ∧ t ≤ t₁ → ∀ i, IsPotential A (th i + LocPot.ofFun (phT i t) + Θ) ∧
      IsPsh A (th i + LocPot.ofFun (phT i t) + Θ) := fun t ht => (hU (fun _ => t) (fun _ => ht)).1
  have htail : ∀ t, 0 < t ∧ t ≤ t₁ → ∀ R, Real.exp 1 ≤ R →
      ∫⁻ y in (bdry s)ᶜ ∩ {y | R ≤ rW L s y}, ENNReal.ofReal (Real.log (rW L s y))
        ∂maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ) ≤
        ENNReal.ofReal (K₂ * Real.log R ^ 2 / R) := fun t ht R hR =>
    ((hU (fun _ => t) (fun _ => ht)).2 R hR).2
  have hμT0 : ∀ t, 0 < t ∧ t ≤ t₁ →
      maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ) (bdry s) = 0 := fun t ht =>
    bdry_null A L s m W hL hS hSNC _ (fun i => (hpot t ht i).1)
  have hμTfin : ∀ t, 0 < t ∧ t ≤ t₁ →
      IsFiniteMeasure (maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ)) := fun t ht =>
    (maMeasure_thm A _ (fun i => (hpot t ht i).1) (fun i => (hpot t ht i).2)).1
  have hμ0 : maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ) (bdry s) = 0 :=
    conv_null_of_log_div _ _ K₁ fun R hR => (measure_mono Set.subset_union_left).trans (hK₁ R hR).1
  have hsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, A.Smooth (phT i t) := by
    rw [eventually_all]
    intro i
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (hR i).1] with t ht ht'
    exact ((hR i).2.2 t ht ht'.2.le).1
  set Kc : ℝ → Set X := fun R => {y | y ∉ bdry s ∧ rW L s y ≤ R} with hKc
  have hKcpt : ∀ R, IsCompact (Kc R) := fun R => isCompact_rW_sublevel A L s hL hS R
  have hKm : ∀ R, MeasurableSet (Kc R) := fun R => (hKcpt R).isClosed.measurableSet
  have hKU : ∀ R, Kc R ⊆ (bdry s)ᶜ := fun R y hy => hy.1
  have hSm : ∀ R : ℝ, MeasurableSet ((bdry s)ᶜ ∩ {y | R ≤ rW L s y}) := by
    intro R
    have : (bdry s)ᶜ ∩ {y | R ≤ rW L s y} = (bdry s)ᶜ \ {y | y ∉ bdry s ∧ rW L s y < R} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_diff, not_and,
        not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun _ => h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 h1⟩
    rw [this]
    exact hUo.measurableSet.diff ((rW_open A L s hL hS).2 R).measurableSet
  have hcp := fun R => compact_part_integrals_tendsto A (bdry s)ᶜ
    (fun i => th i + LocPot.ofFun (ph i) + Θ) (fun t i => th i + LocPot.ofFun (phT i t) + Θ) hUo
    (fun j => locDens_add_ofFun_continuousOn A (bdry s)ᶜ th ph Θ hUo (fun i => (hW i).1) hΘ
      (fun i => (hW i).2.1) j)
    (hsm.mono fun t ht i => isPotentialAdd A _ _ (isPotentialAdd A _ _ (hW i).1
      (isPotential_ofFun A _ (ht i))) hΘ)
    (conv_dens A Θ s th ph phT hB hΘ (fun i => (hW i).1) (fun i => (hW i).2.1) hsm hC2)
    g gT hgc hgl (Kc R) (Kc R) (hKcpt R) (hKU R) (hKm R) subset_rfl
  set K := max K₁ K₂ with hK
  set b : ℝ → ℝ := fun R => |C₆| * (K * Real.log R ^ 2 / R) with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul K).const_mul |C₆|
    simp only [one_mul, add_zero, mul_zero] at h1
    refine h1.congr fun R => ?_
    simp only [hbdef]
    ring
  refine conv_tail_split (fun t => maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ)) _ gT g Kc b hb hKm
    (conv_aesm _ hB hμ0 hgcont) (hev.mono fun t ht => conv_aesm _ hB (hμT0 t ht) (hgc t)) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with R hR
  have hRpos : 0 ≤ Real.log R ^ 2 / R := div_nonneg (sq_nonneg _) ((Real.exp_pos 1).le.trans hR)
  have hKb : ∀ K', K' ≤ K → ENNReal.ofReal (K' * Real.log R ^ 2 / R) ≤
      ENNReal.ofReal (K * Real.log R ^ 2 / R) := fun K' hK' =>
    ENNReal.ofReal_le_ofReal (by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hK' hRpos)
  refine ⟨(hcp R).2.1, ?_, ?_, (hcp R).2.2⟩
  · exact conv_tail_enorm _ (bdry s) (rW L s) g C₆ R (K * Real.log R ^ 2 / R) (hSm R) hμ0
      (fun y hy => hgbd y hy) (fun y _ => hlog y)
      (((hK₁ R hR).2).trans (hKb K₁ (le_max_left _ _)))
  · filter_upwards [hev] with t ht
    haveI := hμTfin t ht
    refine ⟨ContinuousOn.integrableOn_compact (hKcpt R) ((hgc t).mono (hKU R)), ?_⟩
    exact conv_tail_enorm _ (bdry s) (rW L s) (gT t) C₆ R _ (hSm R) (hμT0 t ht) (fun y hy => hgb t y hy)
      (fun y _ => hlog y) ((htail t ht R hR).trans (hKb K₂ (le_max_right _ _)))
end GlobalTheory.CompanionTheory.Ar.Giv
