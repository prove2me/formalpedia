-- Prove2me | solution 1 for GlobalTheory.LiftPoint.ptV_of_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:36:19.637501+00:00
-- url     : https://prove2.me/submissions/d174f6bd-801a-4d63-85c8-4d8f33d4eb91

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_5f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffMonicPolySum
import Definitions.hex_34.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexHeckeEigenvectorDescendsToCoefficientFiel
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevelStatement
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalHeckeScalarOnTypeSpacesAllPlacesStatement
import Definitions.hex_10.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrthKerEqRangeAdjoint
import Definitions.hex_a6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftHasPointAtLocalisationSamePlace
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b1.hex_03.Thm_GlobalTheory_EtaJoin_TypeSum_map_eqvMt_self
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.LiftPoint
namespace GlobalTheory.LiftPoint
theorem _root_.solution {D : D7} {M : MtFam D} (A : AVTied D M) (i' : D.nd.Loc) (P' : D.naut.AV i')
    (x' : D.nd.X i') {μ : D.what₂.Tup} {j : ℕ} (hμ : μ = D.nd.mu i') (hj : j = D.nd.j i') (h1 : 1 ≤ j)
    (h2 : j ≤ D.R.m) (V : Submodule ℂ (D.what₂.Mt μ j))
    (hV : V.map (GlobalTheory.EtaJoin.TypeSum.eqvMt hμ hj).toLinearMap = D.naut.typeV i' P')
    (hev : ∀ (w : PlE D.host) (k : ℕ) (s : SplitPlace D.host.E)
      (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)), SplitOut D.nd i' w → IsConjPl D.host w s.w →
      IsUnif D.host.E s.v ϖ → 1 ≤ k → k ≤ D.R.nV → ∀ y ∈ V,
      NG.tN (M μ j h1 h2).J s ϖ k ((M μ j h1 h2).real y) =
        iotaOC D i' ((D.nd.hT i' w k : D.nd.X i' → D.nd.O i') x') • (M μ j h1 h2).real y) :
    D.naut.ptV i' P' = some x' := by
  subst hμ; subst hj
  rw [GlobalTheory.EtaJoin.TypeSum.map_eqvMt_self] at hV
  subst hV
  exact (A.ptV i' P' x').2 hev
end GlobalTheory.LiftPoint
