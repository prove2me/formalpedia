-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.layerM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:30.648396+00:00
-- url     : https://prove2.me/submissions/767a3737-b651-448b-a1a9-bb9faeca238d

import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurve
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_64.hex_a8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PushLocalStatement
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Theorems.hex_70.hex_42.Thm_ReciprocityTheory_AnForm_M_analyticNull
import Theorems.hex_81.hex_2a.Thm_ReciprocityTheory_AnForm_M_byPartsNonpos
import Theorems.hex_6f.hex_18.Thm_ReciprocityTheory_AnForm_M_byPartsSymm
import Theorems.hex_8d.hex_52.Thm_ReciprocityTheory_AnForm_M_degreeFormula
import Theorems.hex_c4.hex_62.Thm_ReciprocityTheory_AnForm_M_degreeFormulaInt
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_a3.hex_ff.Thm_ReciprocityTheory_AnForm_M_integralWithIndep
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_39.hex_03.Thm_ReciprocityTheory_AnForm_M_isPotentialZsmul
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_05.hex_8d.Thm_ReciprocityTheory_AnForm_M_locDensBase
import Theorems.hex_d9.hex_96.Thm_ReciprocityTheory_AnForm_M_locDensChart
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_2f.hex_8e.Thm_ReciprocityTheory_AnForm_M_locDensPos
import Theorems.hex_d2.hex_a7.Thm_ReciprocityTheory_AnForm_M_locDensPullback
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_c9.hex_b6.Thm_ReciprocityTheory_AnForm_M_mIntAtlasIndep
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull
import Theorems.hex_78.hex_c8.Thm_ReciprocityTheory_AnForm_M_mIntEq
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_46.hex_0d.Thm_ReciprocityTheory_AnForm_M_mIntMeasure
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_03.hex_d1.Thm_ReciprocityTheory_AnForm_M_mIntZsmul
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_f9.hex_76.Thm_ReciprocityTheory_AnForm_M_plCurve
import Theorems.hex_45.hex_f3.Thm_ReciprocityTheory_AnForm_M_poincareLelong
import Theorems.hex_d2.hex_b8.Thm_ReciprocityTheory_AnForm_M_pshShift
import Theorems.hex_da.hex_8e.Thm_ReciprocityTheory_AnForm_M_pushForward
import Theorems.hex_3a.hex_d4.Thm_ReciprocityTheory_AnForm_M_rankDrop
import Theorems.hex_14.hex_b2.Thm_ReciprocityTheory_AnForm_M_regularAtlas
import Theorems.hex_63.hex_90.Thm_ReciprocityTheory_AnForm_M_sncInducedAtlas
import Theorems.hex_a5.hex_90.Thm_ReciprocityTheory_AnForm_M_stokes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.AnForm.M
theorem _root_.solution :
    IsPotentialAddStatement ∧
    IsPotentialZsmulStatement ∧
    IsPotentialRsmulStatement ∧
    IsPotentialPullbackStatement ∧
    IsPshAddStatement ∧
    IsPshRsmulStatement ∧
    PshShiftStatement ∧
    RegularAtlasStatement ∧
    SNCInducedAtlasStatement ∧
    ExistsPartitionStatement ∧
    LocDensBaseStatement ∧
    LocDensContStatement ∧
    LocDensChartStatement ∧
    IntegralWithIndepStatement ∧
    MIntEqStatement ∧
    MIntAtlasIndepStatement ∧
    MIntegrableContStatement ∧
    MIntSymmStatement ∧
    MIntAddStatement ∧
    MIntZsmulStatement ∧
    MIntRsmulStatement ∧
    MIntLinearStatement ∧
    MIntNonnegStatement ∧
    MIntMeasureStatement ∧
    MaMeasureStatement ∧
    MaMeasureMonoStatement ∧
    LocDensPosStatement ∧
    AnalyticNullStatement ∧
    MIntCongrNullStatement ∧
    StokesStatement ∧
    ByPartsSymmStatement ∧
    ByPartsNonposStatement ∧
    MassIndepStatement ∧
    LogNormIntegrableStatement ∧
    PoincareLelongCurveStatement ∧
    PoincareLelongStatement ∧
    PushForwardStatement ∧
    LocDensPullbackStatement ∧
    RankDropStatement ∧
    DegreeFormulaStatement ∧
    DegreeFormulaIntStatement :=
  ⟨isPotentialAdd,
   isPotentialZsmul,
   isPotentialRsmul,
   isPotentialPullback,
   isPshAdd,
   isPshRsmul,
   pshShift,
   regularAtlas,
   sncInducedAtlas,
   existsPartition,
   locDensBase,
   locDensCont,
   locDensChart,
   integralWithIndep,
   mIntEq,
   mIntAtlasIndep,
   mIntegrableCont,
   mIntSymm,
   mIntAdd,
   mIntZsmul,
   mIntRsmul,
   mIntLinear,
   mIntNonneg,
   mIntMeasure,
   maMeasure_thm,
   maMeasureMono,
   locDensPos,
   analyticNull,
   mIntCongrNull,
   stokes,
   byPartsSymm,
   byPartsNonpos,
   massIndep,
   logNormIntegrable,
   plCurve,
   poincareLelong,
   pushForward,
   locDensPullback,
   rankDrop,
   degreeFormula,
   degreeFormulaInt⟩
end ReciprocityTheory.AnForm.M
