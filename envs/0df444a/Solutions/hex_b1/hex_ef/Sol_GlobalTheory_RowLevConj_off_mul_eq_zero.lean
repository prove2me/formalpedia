-- Prove2me | solution 1 for GlobalTheory.RowLevConj.off_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:32:28.129319+00:00
-- url     : https://prove2.me/submissions/04510b3f-113e-4398-97d0-33a37e302183

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_1d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesConjOfAdm
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesInjective
import Definitions.hex_8a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryConjugatorOfSplitIdempotents
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles
import Definitions.hex_e0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceProjectionEqZeroOfPlaceComponentEqZero
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelesCmFieldEqZeroOfComponents
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_60.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldFiniteAdeleTensorEquivMemIntegralAdeles
import Definitions.hex_4a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRectangularConjInstanceMatrixStandardPsi
import Definitions.hex_a8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactOfTrivialOffSplitPair
import Definitions.hex_7f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ResidueCmFieldFiniteAdeleTensorEquivEqNatCast
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Definitions.hex_3b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowsAtLevelsFixedPrincipalCongruenceTypePlaces
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_RowLevConj_compAt_sub_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_88.hex_19.Thm_Formalism_FourierDecayAlt_P_Ux1_AL
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_f9.hex_4d.Thm_Formalism_NormUnitaryCountingLemmas_NU_sub_sub
import Theorems.hex_f9.hex_de.Thm_GlobalTheory_AL_eq_zero_of_compAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowLevConj
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.RowLevConj
theorem _root_.solution {n : ℕ} (s : SplitPlace L) {ε : AL L} (hε : compAt L s.v (ε + conjAL L ε) = 1) {x : GA L n}
    (hx : TrivOutside {s.v} x) (a b : Fin n) : (1 - ε - conjAL L ε) * (x.1.1 - 1) a b = 0 := by
  refine GlobalTheory.AL_eq_zero_of_compAt L _ fun v => ?_
  rw [map_mul]
  by_cases hv : v = s.v
  · subst hv
    rw [sub_sub, map_sub, hε, map_one, sub_self, zero_mul]
  · rw [compAt_sub_one hx hv, mul_zero]
end GlobalTheory.RowLevConj
