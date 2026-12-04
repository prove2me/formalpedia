-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.good_cofinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:54:54.143326+00:00
-- url     : https://prove2.me/submissions/fc0e2450-d06c-4193-80b4-2b07a56c1323

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_31.hex_b9.Thm_Formalism_L2_SG_Pf_LocModel_LM_differentUnit_almost_all
import Theorems.hex_77.hex_2c.Thm_Formalism_L2_SG_Pf_LocModel_LM_iotaIntegral_almost_all
import Theorems.hex_33.hex_ba.Thm_P2M_Formalism_L2_SG_Pf_LocModel_unitAt_mem__031b8e40f900
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_16.hex_4e.Thm_PI_UnitaryGroupMassFormula_CntFormula_local_models_split_cofinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocModel
theorem _root_.solution (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ p, Agree δ M p) (X : Finset D.host.E) :
    ∀ᶠ p in Filter.cofinite, (M p).split = none ∧
      (δ p ∈ 𝒪[(D.s.atP p).Fp] ∧ (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]) ∧
      ((D.s.atP p).ιE (uP p : D.host.E) ∈ (D.s.atP p).O ∧
        (D.s.atP p).ιE ((uP p : D.host.E)⁻¹) ∈ (D.s.atP p).O) ∧
      ∀ t ∈ X, ∀ k : Fin 3, t + ((k : ℕ) : D.host.E) ≠ 0 →
        (D.s.atP p).ιE (t + ((k : ℕ) : D.host.E)) ∈ (D.s.atP p).O ∧
          (D.s.atP p).ιE ((t + ((k : ℕ) : D.host.E))⁻¹) ∈ (D.s.atP p).O := by
  set S : Finset ℚ := {((D.host.g 0 : ℕ) : ℚ) / (Lat.gS D : ℚ), ((D.host.g 1 : ℕ) : ℚ) / (Lat.gS D : ℚ),
      1 / (Lat.gS D : ℚ)} with hS
  have hU : ∀ᶠ p in Filter.cofinite, ∀ c ∈ S, (D.s.atP p).ιE (c : D.host.E) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE ((c : D.host.E)⁻¹) ∈ (D.s.atP p).O := by
    rw [Filter.eventually_all_finset]
    intro c _
    exact (LM.iotaIntegral_almost_all D _).and (LM.iotaIntegral_almost_all D _)
  have hN : ∀ᶠ p in Filter.cofinite, ∀ t ∈ X, ∀ k : Fin 3, t + ((k : ℕ) : D.host.E) ≠ 0 →
        (D.s.atP p).ιE (t + ((k : ℕ) : D.host.E)) ∈ (D.s.atP p).O ∧
          (D.s.atP p).ιE ((t + ((k : ℕ) : D.host.E))⁻¹) ∈ (D.s.atP p).O := by
    rw [Filter.eventually_all_finset]
    intro t _
    rw [Filter.eventually_all]
    intro k
    by_cases h0 : t + ((k : ℕ) : D.host.E) = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd h0 h
    · exact ((LM.iotaIntegral_almost_all D _).and (LM.iotaIntegral_almost_all D _)).mono fun _ hp _ => hp
  filter_upwards [PI.UnitaryGroupMassFormula.CntFormula.local_models_split_cofinite D δ M hA, LM.differentUnit_almost_all D δ M hA, hU, hN]
    with p h1 h2 h3 h4
  exact ⟨h1, h2, h3 _ (unitAt_mem₂ p), h4⟩
end Formalism.L2.SG.Pf.LocModel
