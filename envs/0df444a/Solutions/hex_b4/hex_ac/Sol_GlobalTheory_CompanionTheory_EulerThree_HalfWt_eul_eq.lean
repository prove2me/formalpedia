-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.HalfWt.eul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:20.317738+00:00
-- url     : https://prove2.me/submissions/b93a436f-7445-4926-a3b0-d34db6c7894e

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
import Theorems.hex_34.hex_81.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_local_l_factor_rank_three_unramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree.HalfWt
theorem _root_.solution (hE : faceMap_comp_succAbove_castSucc) {D : Dat} {c : HeckeCharacter ℚ} {δ : Bool} {S : Finset Pl}
    (hA : admitted D c δ S) {T : Finset Pl} (hST : S ⊆ T) (s : ℂ) :
    eul D c T s = ∏' v : {v : Pl // v ∉ T},
      cubicFactor (pOf v.1) (parA D c v.1) (parB c v.1) (parC D c v.1) s := by
  unfold eul
  exact tprod_congr fun v => local_l_factor_rank_three_unramified hE hA (fun h => v.2 (hST h)) s
end GlobalTheory.CompanionTheory.EulerThree.HalfWt
