-- Prove2me | solution 2 for GlobalTheory.SphPar.lab_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:24.585653+00:00
-- url     : https://prove2.me/submissions/be4b57ab-115e-47fe-92d4-20a823a55d80

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_83.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceOffLevelSetProperties
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRepresentativesOfSupportStatement
import Definitions.hex_9f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRankStatement
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymmStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabelStatement
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabelStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_8c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiserStatement
import Definitions.hex_ce.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularWeightsOfGapTwo
import Definitions.hex_55.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetRowOfGaloisRow
import Theorems.hex_ad.hex_63.Thm_GlobalTheory_T_coset_representatives_of_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem GlobalTheory.HeckeParts
open Formalism.IndefR.Bridge (SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphPar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V V' : HSp D} {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} {P : HeightOneSpectrum (𝓞 D.host.E)}
  {d : List ℤ}
namespace GlobalTheory.SphPar
theorem _root_.solution {J : Subgroup (GA D V)} {χ : GA D V → ℂ} (h : SphAt J χ P) (hS : OffS D S P) {e f : Formalism.L2.Theta.AE D}
    (hef : IsPrimeIdem P e f) {ϖ : 𝓞 D.host.E} (h1 : ϖ ∈ P.asIdeal) (h2 : ϖ ∉ P.asIdeal ^ 2)
    (hd : d.Pairwise (fun a b => b ≤ a)) {α : GA D V} (hα : SuppF V f α) (hdiv : DivAt V e (ϖ : D.host.E) d α) :
    Lab V (J : Set (GA D V)) χ S P d := by
  obtain ⟨R, hR, hc⟩ := GlobalTheory.T.coset_representatives_of_support V P e f α hef hα
  refine ⟨R, e, f, ϖ, α, hS, hef, h1, h2, hd, (h e f hef).1, (h e f hef).2.1, hα, hdiv, hR, ?_⟩
  have : {k | k ∈ (J : Set (GA D V)) ∧ SuppF V f k} = {k | k ∈ KsphC V ∅ ∧ SuppF V f k} :=
    Set.ext fun k => and_congr_left fun hk => (h e f hef).1 k hk
  rwa [this]
end GlobalTheory.SphPar
