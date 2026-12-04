-- Prove2me | solution 1 for P2M_GlobalTheory_PerfdLat_LieTwist_red_of___eq_379d564ea4a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:51:56.147479+00:00
-- url     : https://prove2.me/submissions/01fb30b9-cf0b-4c23-ac17-600db82e7d39

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Theorems.hex_3e.hex_e4.Thm_GlobalTheory_PerfdLat_CycElem_phiInv_iterate_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.LieTwist
theorem _root_.solution (n : ℕ) {f m : D.Cov G} (h : D.φ S G.dual f = frobenius (xi S.ε) • m) :
    red D c n f = fontaineTheta S.R p (xiN S n) • red D c (n + 1) m := by
  funext j
  have h1 := congrFun (coord_φ D c f) j
  rw [h, map_smul, piMap_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : coord D c f j = xi S.ε * phiInv p S.R (coord D c m j) := Dieudonne.frobenius_injective (by
    rw [map_mul, Dieudonne.frobenius_phiInv, h1])
  change thetaPhiInv S n (coord D c f j) = _ * thetaPhiInv S (n + 1) (coord D c m j)
  rw [h2, map_mul, thetaPhiInv_apply, thetaPhiInv_apply, thetaPhiInv_apply, CycElem.phiInv_iterate_xi,
    Function.iterate_succ_apply]
end GlobalTheory.PerfdLat.LieTwist
