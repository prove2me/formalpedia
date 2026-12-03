-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_aeval_flagProjPt_eq_zero_bbb716689723
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:32:23.943335+00:00
-- url     : https://prove2.me/submissions/ecf869ef-fa72-4367-8414-e55199a73197

import Mathlib
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
import Theorems.hex_00.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_flagClosurePt_eq_aeval_cdbc714a5670
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
import Theorems.hex_ef.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_aeval_eq_zero_of_mem_938035ac7e4d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
theorem _root_.solution {K' : Type} (j : K' ↪ Option (Option K)) (y : (Σ k, ι k) → Ω)
    (w e : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E)
    {t : Fin N → Φ} (ht : AlgebraicIndependent Ω t) (k : ℕ)
    {q : MRing (fun o => bundleIdx (bundleIdx ι M) M' (j o)) O}
    (hq : q ∈ pointIdeal O (flagProjPt j y w e φ φ' t k)) (t' : Fin N → Φ) :
    aeval (flagProjPt j y w e φ φ' t' k) q = 0 := by
  let G : (Σ o, bundleIdx (bundleIdx ι M) M' (j o)) → MvPolynomial (Fin N) Ω :=
    fun p => genPoly y w e φ φ' k (FieldNumbers.blockIncl j (bundleIdx (bundleIdx ι M) M') p)
  have key : ∀ s : Fin N → Φ, aeval (flagProjPt j y w e φ φ' s k) q = aeval s (aeval G q) := by
    intro s
    have h := congrArg (fun F => F q) (MvPolynomial.comp_aeval (R := O) (f := G) ((aeval s).restrictScalars O))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
    rw [h]
    refine congrArg (fun z => aeval z q) (funext fun p => ?_)
    exact flagClosurePt_eq_aeval y w e φ φ' s k _
  have h0 : aeval G q = 0 := ht (by rw [map_zero, ← key t]; exact aeval_eq_zero_of_mem hq)
  rw [key t', h0, map_zero]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
