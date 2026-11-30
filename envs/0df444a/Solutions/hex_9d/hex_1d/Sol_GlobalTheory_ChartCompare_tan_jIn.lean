-- Prove2me | solution 1 for GlobalTheory.ChartCompare.tan_jIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:55:08.353158+00:00
-- url     : https://prove2.me/submissions/0819e13f-ac22-484e-ad4f-6fe61d6bdd4e

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_0b.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_JetChartLaws_jetVec_X
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S]
variable {d : ℕ}
namespace GlobalTheory.ChartCompare
theorem _root_.solution (j : Fin d) :
    (jetTan ((0 : Fin 1), j) : Jet S (Fin 1 × Fin d) (0 + 1) →ₐ[S] DualNumber S).comp (jIn S d 1) =
      jetVec (Pi.single j 1) :=
  jext fun i => by
    rw [AlgHom.comp_apply, jetVec_X]
    refine (congrArg _ (jet_inclusion_z 1 i)).trans ?_
    show MvPolynomial.aeval (fun i => if i = ((0 : Fin 1), j) then (DualNumber.eps : DualNumber S) else 0)
      (MvPolynomial.X ((0 : Fin 1), i)) = _
    rw [MvPolynomial.aeval_X]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun h => hij (Prod.ext_iff.1 h).2), Pi.single_eq_of_ne hij, zero_smul]
end GlobalTheory.ChartCompare
