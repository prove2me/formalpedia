-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlobalWhittakerPsi.LM_W_sph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:16:53.528492+00:00
-- url     : https://prove2.me/submissions/38c302cd-8e29-4a38-9a56-0ac93d6e0741

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
import Definitions.hex_5c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitAdditiveCharacterHypothesis
import Definitions.hex_2b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaSpherical
import Definitions.hex_22.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialGaloisPlaceDegreeTwo
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_70.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SummableUnitBounds_SBoundOf
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Theorems.hex_aa.hex_f1.Thm_GlobalTheory_CompanionTheory_StdSph_stdTh_sphN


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
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlobalWhittakerPsi
namespace GlobalTheory.CompanionTheory.GlobalWhittakerPsi
theorem _root_.solution {K : Type} [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2)
    {c : HeckeCharacter K} {v : Pl} (M : LM c v) (hok : M.ok) (hU : Unr c v) (hs : M.std) :
    SphN M.W := by
  refine GlobalTheory.CompanionTheory.StdSph.stdTh_sphN K h2 c v hU _ ?_
  cases M with
  | @sp w₁ w₂ i₁ i₂ Φ =>
    obtain rfl : Φ = _ := hs
    exact Or.inl ⟨w₁, w₂, i₁, i₂, hok.1, rfl⟩
  | @ns w i σ η Φ =>
    obtain rfl : Φ = _ := hs
    exact Or.inr ⟨w, i, hok.1, σ, η, hok.2.1, hok.2.2.1, rfl⟩
end GlobalTheory.CompanionTheory.GlobalWhittakerPsi
