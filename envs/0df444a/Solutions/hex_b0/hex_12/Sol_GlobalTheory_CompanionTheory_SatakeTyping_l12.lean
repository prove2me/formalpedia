-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeTyping.l12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:53.778305+00:00
-- url     : https://prove2.me/submissions/4eaeec85-b7b8-4457-ba31-58511b5183a7

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
import Theorems.hex_7d.hex_16.Thm_GlobalTheory_CompanionTheory_SatakeTyping_minusculeSet_eq_doubleCoset
import Theorems.hex_b9.hex_b7.Thm_GlobalTheory_CompanionTheory_SatakeTyping_integer_eq
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_CompanionTheory_SatakeTyping_integralGL_eq_KGL
import Theorems.hex_33.hex_7f.Thm_GlobalTheory_CompanionTheory_SatakeTyping_isUnifV_uniformizer
import Theorems.hex_f0.hex_90.Thm_GlobalTheory_CompanionTheory_SatakeTyping_esymm_eq_evalAt
import Theorems.hex_e9.hex_30.Thm_GlobalTheory_CompanionTheory_SatakeTyping_cpow_eq_sqrt_pow
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a9.hex_5a.Thm_GlobalTheory_LFun_SatBoundGL_resCard_completion
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeTyping
namespace GlobalTheory.CompanionTheory.SatakeTyping
theorem _root_.solution : lift_levelP_alt₂ := by
  intro E _ _ w
  have hq : qF (w.adicCompletion E) = Ideal.absNorm w.asIdeal := GlobalTheory.LFun.SatBoundGL.resCard_completion w
  refine ⟨hq, ?_⟩
  intro n V _ _ ρ v z h
  obtain ⟨-, hfix, -, hT⟩ := h
  have hK := integralGL_eq_KGL w n
  refine ⟨fun g hg => GlobalTheory.LGrp.mem_fixed.1 hfix g (hK ▸ hg), fun r hr => ?_⟩
  have h1 := hT _ (isUnifV_uniformizer w) r hr
  have hS : satEig (Formalism.UG.qV E w) n (Finset.univ.val.map z) r =
      sqrtQ (w.adicCompletion E) ^ (r * (n - r)) * evalAt z (esymmL n r) := by
    rw [satEig, esymm_eq_evalAt, cpow_eq_sqrt_pow _ hr, sqrtQ, hq]
    rfl
  have hTj : Formalism.UG.Tj ℂ n (Formalism.UG.Ov E w) (uniformizer (w.adicCompletion E) : w.adicCompletion E) r =
      (minusculeSet (w.adicCompletion E) n r).indicator fun _ => (1 : ℂ) := by
    rw [Formalism.UG.Tj, ← integer_eq w, minusculeSet_eq_doubleCoset hr]
    rfl
  rw [hS, hTj, heckeVec] at h1
  rw [← h1, hK]
end GlobalTheory.CompanionTheory.SatakeTyping
