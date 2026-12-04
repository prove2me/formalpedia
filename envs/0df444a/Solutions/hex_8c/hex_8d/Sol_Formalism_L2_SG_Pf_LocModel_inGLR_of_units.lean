-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.inGLR_of_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:26:21.875354+00:00
-- url     : https://prove2.me/submissions/3f408ad0-dcd9-4699-ba0c-bc392f7453ff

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
import Theorems.hex_6f.hex_40.Thm_Formalism_L2_SG_Pf_LocModel_det_mem_of
import Theorems.hex_40.hex_96.Thm_Formalism_L2_SG_Pf_LocModel_getD_unitIn
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_bf.Thm_Formalism_FourierDecayAlt_P_A5x6_pt_det_isUnit
import Theorems.hex_b4.hex_0a.Thm_Formalism_FourierDecayAlt_P_A5x7_pt_inv
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_47.hex_0b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_det_eq
import Theorems.hex_11.hex_06.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mat_eq
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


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
theorem _root_.solution {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
    [TopologicalSpace E] [MeasurableSpace E] (M : Loc.Model F E) {n : ℕ} (a : Loc.Pt E n)
    (ha : ∀ b ∈ a.blocks, UnitIn M.R (b.1 : E) ∧ UnitIn M.R (((b.1)⁻¹ : Eˣ) : E)) : M.InGLR a := by
  have ht : ∀ i, (((Formalism.MainNotions.LocalModelPeriodLattices.tr a).2 i : Eˣ) : E) ∈ M.R ∧
      ((((Formalism.MainNotions.LocalModelPeriodLattices.tr a).2 i)⁻¹ : Eˣ) : E) ∈ M.R := fun i => getD_unitIn M.R a.blocks ha i
  set s := (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1
  set t := (Formalism.MainNotions.LocalModelPeriodLattices.tr a).2
  have hP : ∀ i j, Formalism.DoubleCosetMeasures.pt s t i j ∈ M.R := by
    intro i j
    unfold Formalism.DoubleCosetMeasures.pt
    split_ifs
    · exact (ht _).1
    · exact M.R.zero_mem
  have hPi : ∀ i j, (Formalism.DoubleCosetMeasures.pt s t)⁻¹ i j ∈ M.R := by
    intro i j
    rw [Formalism.FourierDecayAlt.P.A5x7.pt_inv (s, t)]
    unfold Formalism.DoubleCosetMeasures.P.Phase.ptI Formalism.DoubleCosetMeasures.P.Phase.mono
    split_ifs
    · exact (ht _).2
    · exact M.R.zero_mem
  refine ⟨fun i j => ?_, (Formalism.DoubleCosetMeasures.pt s t)⁻¹.det, det_mem_of M.R _ hPi, ?_⟩
  · rw [Formalism.MainNotions.LocalModelPeriodLattices.mat_eq]
    exact hP _ _
  · rw [Formalism.MainNotions.LocalModelPeriodLattices.det_eq, ← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (Formalism.FourierDecayAlt.P.A5x6.pt_det_isUnit (s, t)), Matrix.det_one]
end Formalism.L2.SG.Pf.LocModel
