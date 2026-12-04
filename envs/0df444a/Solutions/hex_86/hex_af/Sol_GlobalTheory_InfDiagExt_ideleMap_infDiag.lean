-- Prove2me | solution 1 for GlobalTheory.InfDiagExt.ideleMap_infDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:38:24.584914+00:00
-- url     : https://prove2.me/submissions/da61bdbb-a1da-4c44-9b2e-3e84be49cb4b

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
import Definitions.hex_b0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyIdeleMapInfIdeleNegOne
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdeleMapInfDiagMaxRealSubfieldCm
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_InfDiagExt_ideleMap_infDiag_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Published GlobalTheory.TheRec GlobalTheory.ContraPair
open GlobalTheory.CuspRep.InfType GlobalTheory.CuspRep.AlgExpo
noncomputable section
open GlobalTheory GlobalTheory.InfDiagExt
namespace GlobalTheory.InfDiagExt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (x : (maximalRealSubfield E)ˣ), GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap (maximalRealSubfield E) E (infDiag x) = infDiag (Units.map (algebraMap (maximalRealSubfield E) E).toMonoidHom x) :=
  fun E _ _ _ x => ideleMap_infDiag_gen (maximalRealSubfield E) E x
end GlobalTheory.InfDiagExt
