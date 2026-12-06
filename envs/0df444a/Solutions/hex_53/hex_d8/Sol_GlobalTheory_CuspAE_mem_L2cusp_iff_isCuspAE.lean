-- Prove2me | solution 1 for GlobalTheory.CuspAE.mem_L2cusp_iff_isCuspAE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:26:39.425648+00:00
-- url     : https://prove2.me/submissions/d1a283cd-363a-4e67-a84a-556dd916a6b8

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemExtSubSpanDepth
import Definitions.hex_3b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstantTermAlongFlagEqZeroOfCuspidalStatement
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Theorems.hex_4d.hex_de.Thm_GlobalTheory_CuspAE_constTermOn_convR
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_CuspAE_locallyIntegrable_lift
import Theorems.hex_50.hex_91.Thm_GlobalTheory_CuspAE_constTermOn_ae_eq_zero
import Theorems.hex_86.hex_07.Thm_GlobalTheory_CuspAE_mem_of_forall_Rop_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_de.hex_a7.Thm_GlobalTheory_AutomorphicL2Local_continuous_convR_lift
import Theorems.hex_88.hex_d1.Thm_GlobalTheory_AutomorphicL2Pointwise_lift_Rop_eq_convR
import Theorems.hex_e8.hex_1f.Thm_GlobalTheory_Cusp_cocompact_flag
import Theorems.hex_6e.hex_45.Thm_GlobalTheory_Cusp_isCuspFun_of_forall_flag
import Theorems.hex_cb.hex_f1.Thm_GlobalTheory_Cusp_mem_L2cusp_of_ae_eq
import Theorems.hex_a1.hex_e3.Thm_GlobalTheory_T_constantTermAlongFlag_eq_zero_of_cuspidal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CuspAE
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CuspAE
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (F : DividedPowerChartLift V μ), F ∈ L2cusp V μ ↔ IsCuspAE V μ F := by
  intro D V μ _ _ F
  refine ⟨fun h 𝔉 h𝔉 => constTermOn_ae_eq_zero (cocompact_flag D V 𝔉) (closure_mono ?_ h), fun h => ?_⟩
  · rintro F' ⟨φ, hφ, e⟩
    exact ⟨φ, hφ.1, hφ.2.1, T.constantTermAlongFlag_eq_zero_of_cuspidal D V φ hφ 𝔉 h𝔉, e⟩
  · refine mem_of_forall_Rop_mem (isSubrep_L2cusp V μ).1 fun f hf hs => ?_
    have hl := (leftInv_lift (Γ := GQ V) F).convR (μ := μ) f
    refine mem_L2cusp_of_ae_eq ⟨(AutomorphicL2Local.continuous_convR_lift _ _ μ f hf hs F).2, hl,
      isCuspFun_of_forall_flag hl fun 𝔉 h𝔉 => funext fun x => ?_⟩
      (AutomorphicL2Pointwise.lift_Rop_eq_convR _ _ μ f (hf.integrable_of_hasCompactSupport hs) F).2
    refine (constTermOn_convR (cocompact_flag D V 𝔉) (leftInv_lift _)
      ((Lp.stronglyMeasurable F).comp_measurable measurable_mk) (locallyIntegrable_lift F) hf hs x).trans ?_
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [(measurePreserving_mul_left μ x).quasiMeasurePreserving.ae (h 𝔉 h𝔉)] with y hy
    exact mul_eq_zero_of_right _ hy
end GlobalTheory.CuspAE
