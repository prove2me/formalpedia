-- Prove2me | solution 1 for GlobalTheory.ExtChar.locallyIntegrable_extChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:25.113949+00:00
-- url     : https://prove2.me/submissions/40d84f0f-5b88-4e59-a121-36e40f4742b1

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableExtChar
import Theorems.hex_11.hex_44.Thm_GlobalTheory_ExtChar_integrableOn_avgChar
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_5c.hex_df.Thm_GlobalTheory_ExtChar_extChar_scalarMul
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_SqIntSU_continuous_scalarMul
import Theorems.hex_94.hex_93.Thm_GlobalTheory_SqIntSU_scalarMul_proper
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
open GlobalTheory GlobalTheory.ExtChar
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special
namespace GlobalTheory.ExtChar
theorem _root_.solution : ∀ (n : ℕ) [NeZero n] (ε : Fin n → Bool) (μ' : Measure (SUJ ε)) [μ'.IsHaarMeasure] (m : ℤ) (Θ' : SUJ ε → ℂ), LocallyIntegrable Θ' μ' → AEStronglyMeasurable (GlobalTheory.ExtChar.extChar ε m Θ') (letI := GlobalTheory.SqIntSU.circleBorelMS; Measure.map (scalarMul ε) (circleHaar.prod μ')) → LocallyIntegrable (GlobalTheory.ExtChar.extChar ε m Θ') (letI := GlobalTheory.SqIntSU.circleBorelMS; Measure.map (scalarMul ε) (circleHaar.prod μ')) := by
  intro n _ ε μ' _ m Θ' h hm
  have hsc : Continuous (scalarMul ε) := GlobalTheory.SqIntSU.continuous_scalarMul ε
  rw [locallyIntegrable_iff]
  intro K hK
  have hP : IsCompact (scalarMul ε ⁻¹' K) := by
    have := (isProperMap_iff_tendsto_cocompact.2 ⟨hsc, GlobalTheory.SqIntSU.scalarMul_proper ε⟩)
    exact this.isCompact_preimage hK
  have hK' : IsCompact (Prod.snd '' (scalarMul ε ⁻¹' K)) := hP.image continuous_snd
  have hmr := hm.restrict (s := K)
  rw [IntegrableOn]
  rw [Measure.restrict_map hsc.measurable hK.measurableSet] at hmr ⊢
  rw [integrable_map_measure hmr hsc.measurable.aemeasurable]
  have hz : Integrable (fun z : Circle => (z : ℂ) ^ m) circleHaar := by
    have hc : Continuous (fun z : Circle => (z : ℂ) ^ m) :=
      (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).zpow₀ m fun z => Or.inl (Circle.coe_ne_zero z)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := hz.mul_prod (integrableOn_avgChar ε μ' m Θ' h hK')
  have h2 : IntegrableOn (fun p : Circle × SUJ ε => (p.1 : ℂ) ^ m * avgChar ε m Θ' p.2)
      (Set.univ ×ˢ (Prod.snd '' (scalarMul ε ⁻¹' K))) (circleHaar.prod μ') := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact h1
  have h3 := h2.mono_set (t := _) (s := scalarMul ε ⁻¹' K) fun p hp => ⟨trivial, p, hp, rfl⟩
  have e : extChar ε m Θ' ∘ scalarMul ε = fun p : Circle × SUJ ε => (p.1 : ℂ) ^ m * avgChar ε m Θ' p.2 := by
    funext p
    exact extChar_scalarMul ε m Θ' p.1 p.2
  rw [e]
  exact h3
end GlobalTheory.ExtChar
