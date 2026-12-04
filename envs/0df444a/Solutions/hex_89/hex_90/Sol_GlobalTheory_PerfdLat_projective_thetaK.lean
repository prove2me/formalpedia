-- Prove2me | solution 1 for GlobalTheory.PerfdLat.projective_thetaK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:08.95992+00:00
-- url     : https://prove2.me/submissions/f47ea1e8-9586-4c63-be42-6714810775e9

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Theorems.hex_71.hex_9e.Thm_GlobalTheory_PerfdLat_projective_range_of_comp_eq_smul
import Theorems.hex_d3.hex_d1.Thm_GlobalTheory_PerfdLat_thetaPhiInv_mu
import Theorems.hex_97.hex_5c.Thm_GlobalTheory_PerfdLat_thetaK_eq_range
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one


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
open CategoryTheory WittVector TensorProduct
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat
theorem _root_.solution (n : ℕ) :
    Module.Projective S.R (thetaK D c (n + 1)) ∧ Module.Finite S.R (thetaK D c (n + 1)) := by
  rw [thetaK_eq_range]
  exact projective_range_of_comp_eq_smul (D.rank_eq S G.dual) (inj D c) (coord D c) _
    (by rw [thetaPhiInv_mu]; exact isSMulRegular_zeta_sub_one S n) (coord_inj D c)
end GlobalTheory.PerfdLat
