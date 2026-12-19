-- Prove2me | solution 1 for UpperTheory.V.Th.Db.galKL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T16:06:23.68428+00:00
-- url     : https://prove2.me/submissions/6d69fb57-2bd9-4654-89e5-c19a7323d946

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_22.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_MatrixIrreducibility_IrrOfMatIrr
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm
import Theorems.hex_22.hex_62.Thm_Formalism_FG_FormalGroupCoefficients_comm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
open scoped Matrix
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open UpperTheory UpperTheory.V UpperTheory.V.Th UpperTheory.V.Th.Db
namespace UpperTheory.V.Th.Db
theorem _root_.solution (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (h : IsAbelianGalois ℚ L) :
    IsGalois K L ∧ IsSolvable (L ≃ₐ[K] L) := by
  haveI : IsGalois ℚ L := h.toIsGalois
  refine ⟨IsGalois.tower_top_of_isGalois ℚ K L, ?_⟩
  haveI : Group.IsSolvable (L ≃ₐ[ℚ] L) :=
    isSolvable_of_comm fun a b => h.toIsMulCommutative.is_comm.comm a b
  let f : (L ≃ₐ[K] L) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun σ => σ.restrictScalars ℚ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact solvable_of_solvable_injective (f := f) fun a b hab =>
    AlgEquiv.ext fun x => DFunLike.congr_fun hab x
end UpperTheory.V.Th.Db
