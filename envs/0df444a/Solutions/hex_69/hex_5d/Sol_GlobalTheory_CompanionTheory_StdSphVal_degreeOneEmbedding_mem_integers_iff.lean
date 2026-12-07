-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdSphVal.degreeOneEmbedding_mem_integers_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:17:04.211803+00:00
-- url     : https://prove2.me/submissions/526f210d-451b-46bf-a216-791cb9cc11b1

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_cf.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_be.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedMaxCompactVector
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
import Definitions.hex_db.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilMaxCompactFixedVector
import Definitions.hex_75.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilMaxCompactFixedVector
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedUnramifiedHypothesis
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Theorems.hex_51.hex_db.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_algebraMap_bijective
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_1d.hex_57.Thm_GroundTheory_LocalField_algebraMap_mem_integer_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open GroundTheory.Global.AdicLiesOver
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdSphVal
namespace GlobalTheory.CompanionTheory.StdSphVal
theorem _root_.solution {K : Type} [Field K] [NumberField K] (v : Pl) (w : PlK K)
    [w.asIdeal.LiesOver v.asIdeal] (h1 : Module.finrank (Qv v) (Kv K w) = 1) (ξ : K) :
    dg1 v w ξ ∈ 𝒪[Qv v] ↔ algebraMap K (Kv K w) ξ ∈ 𝒪[Kv K w] := by
  have hb := GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.algebraMap_bijective v w h1
  have e : algebraMap (Qv v) (Kv K w) (dg1 v w ξ) = algebraMap K (Kv K w) ξ :=
    Function.rightInverse_invFun hb.2 _
  rw [← e]
  exact (algebraMap_mem_integer_iff (Qv v) (Kv K w) (dg1 v w ξ)).symm
end GlobalTheory.CompanionTheory.StdSphVal
