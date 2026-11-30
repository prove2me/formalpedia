-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.sub_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:38.023167+00:00
-- url     : https://prove2.me/submissions/8559baa9-144c-4f69-911c-0f609937d912

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution {E : Spc} {N : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) :
    (x.res g).sub j l h = (x.sub j l h).res g :=
  (ConcreteCategory.congr_hom ((E.map (SimplexCategory.subinterval j l h).op).naturality g.op) x)
end UpperTheory.MayerVietorisKummerChernClass
