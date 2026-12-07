-- Prove2me | solution 1 for GlobalTheory.RowReal.map_mul_right_of_finE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:57:07.353497+00:00
-- url     : https://prove2.me/submissions/67eb1623-2edc-4183-a3e0-6cf896d273ed

import Mathlib
import Definitions.hex_71.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowSizesNR
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPermOfCardFalse
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitVacuumStandardLatticesDefinitePair
import Definitions.hex_6f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefNodeIsV
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_3f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealMeasureUniformInTupleOfThetaLiftScalar
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ba.hex_9a.Thm_GlobalTheory_Mass_Levels_measure_comap_finE
import Theorems.hex_f9.hex_0e.Thm_GlobalTheory_RealMeasOne_ginfC_facts
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7}
namespace GlobalTheory.RowReal
theorem _root_.solution {V : HSp D} {K : Subgroup (GL (Fin V.rank) (Lev.EAf D))} {μ : Measure (GA D V)}
    (hμ : Lev.IsMeasLevDef V K μ) {k : GA D V} (hk : Lev.finE V k ∈ K) : μ.map (fun g => g * k) = μ := by
  obtain ⟨i1, i2, i3, i4, i5, -, -, -⟩ := GlobalTheory.RealMeasOne.ginfC_facts V
  haveI := hμ.1
  have h := Measure.map_right_mul_eq_modularCharacterFun_smul μ k
  have hT : μ (K.comap (Lev.finE V) : Set (GA D V)) = 1 := GlobalTheory.Mass.Levels.measure_comap_finE hμ
  have hkT : k ∈ K.comap (Lev.finE V) := hk
  have e1 : μ.map (fun g => g * k) (K.comap (Lev.finE V) : Set (GA D V)) = 1 := by
    rw [show (fun g : GA D V => g * k) = ⇑(MeasurableEquiv.mulRight k) from rfl, MeasurableEquiv.map_apply,
      show ⇑(MeasurableEquiv.mulRight k) ⁻¹' (K.comap (Lev.finE V) : Set (GA D V)) = K.comap (Lev.finE V) from
        Set.ext fun x => (K.comap (Lev.finE V)).mul_mem_cancel_right hkT]
    exact hT
  rw [h, Measure.coe_nnreal_smul_apply, hT, mul_one] at e1
  have h1 : Measure.modularCharacterFun k = 1 := by exact_mod_cast e1
  rw [h, h1, one_smul]
end GlobalTheory.RowReal
