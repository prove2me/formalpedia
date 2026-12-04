-- Prove2me | solution 1 for GlobalTheory.Mem.SJ.KernelJoin.heq_of_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:38:21.046046+00:00
-- url     : https://prove2.me/submissions/5448ae1f-94c5-4c60-8183-3328bdbaaa25

import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_21.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SpOfRwRange
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinPinned
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_fb.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainTieAndV0Onto
import Definitions.hex_67.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColNormExistsImNeZero
import Definitions.hex_15.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CxFactsOfPrims
import Definitions.hex_06.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMapReferenceTupleGoodPartOntoRows
import Definitions.hex_8c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReadOfDivDef3
import Definitions.hex_51.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImNeZeroOfTotallyComplex
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ICCptEq
import Definitions.hex_a8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CastGAMemGFset
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeamExLinCpt
import Definitions.hex_98.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerEqIntegralOfAe
import Definitions.hex_9b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodOperatorSpectrumStatement
import Definitions.hex_c1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelJoinOnV0Three
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.Lev Formalism.L2.Theta NumberField MeasureTheory GlobalTheory.Mem.SJ Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ GlobalTheory.Mem.SJ.KernelJoin
namespace GlobalTheory.Mem.SJ.KernelJoin
theorem _root_.solution {K W Mem : Type} [Field K] (a : Mem → ℕ) {V : W → Type} [∀ u, AddCommGroup (V u)]
    [∀ u, Module K (V u)] {Z : Mem → Type} {Y : W → Type} (b : ∀ x, Fin (a x) → Z x) (g : ∀ u, V u → Y u)
    (w w' : W → Mem) (ν : ∀ u, (Fin (a (w u)) → K) ≃ₗ[K] V u) (ν' : ∀ u, (Fin (a (w' u)) → K) ≃ₗ[K] V u)
    (hw : w = w') (hν : HEq ν ν') (h : ∀ u i, HEq (b (w' u) i) (g u (ν' u (Pi.single i 1)))) :
    ∀ u i, HEq (b (w u) i) (g u (ν u (Pi.single i 1))) := by
  subst hw
  cases hν
  exact h
end GlobalTheory.Mem.SJ.KernelJoin
