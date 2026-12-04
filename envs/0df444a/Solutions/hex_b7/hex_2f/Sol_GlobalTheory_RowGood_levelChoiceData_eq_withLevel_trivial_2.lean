-- Prove2me | solution 2 for GlobalTheory.RowGood.levelChoiceData_eq_withLevel_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:53.239312+00:00
-- url     : https://prove2.me/submissions/5134ee6e-6b37-4fe2-9c75-3af435957592

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorEqGoodIdempotentTypePlaces
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open GlobalTheory GlobalTheory.RowGood
namespace GlobalTheory.RowGood
theorem _root_.solution {D : D7} {T : Type} (C : LevCh D T) (P : LevelP C.Pg D.R.r ℂ) : C.dat0 P = withP (C.dat0 C.triv) P := rfl
end GlobalTheory.RowGood
