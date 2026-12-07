-- Prove2me | solution 1 for GroundTheory.Global.valued_eq_exp_neg_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:56:51.800873+00:00
-- url     : https://prove2.me/submissions/57a94696-65e7-40fc-bd78-e2aa4221c540

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_dd.hex_eb.Thm_GroundTheory_Global_residueCard_adicCompletion
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_43.hex_4d.Thm_GroundTheory_Global_norm_eq_absNorm_zpow_neg_ord
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_normalizedAbv_apply
import Theorems.hex_d8.hex_1c.Thm_GroundTheory_Global_normalizedAbv_eq_zpow
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar continuous_localChar)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {v : HeightOneSpectrum (𝓞 K)}
namespace GroundTheory.Global
theorem _root_.solution {x : v.adicCompletion K} (hx : x ≠ 0) :
    Valued.v x = exp (-ord x) := by
  have h1 := norm_eq_absNorm_zpow_neg_ord v hx
  have h2 := normalizedAbv_eq_zpow v hx
  rw [normalizedAbv_apply] at h2
  have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    rw [← residueCard_adicCompletion]
    exact_mod_cast one_lt_residueCard (K := v.adicCompletion K)
  have h := zpow_right_injective₀ (a := (Ideal.absNorm v.asIdeal : ℝ)) (by linarith) hN.ne'
    (h2.symm.trans h1)
  rw [← exp_log ((Valued.v).ne_zero_iff.2 hx)]
  exact congrArg exp h
end GroundTheory.Global
