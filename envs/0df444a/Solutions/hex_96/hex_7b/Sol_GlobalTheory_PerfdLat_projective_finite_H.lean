-- Prove2me | solution 1 for GlobalTheory.PerfdLat.projective_finite_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:48:50.39566+00:00
-- url     : https://prove2.me/submissions/632b381e-ce88-4406-ab02-f630143d45b9

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Theorems.hex_89.hex_90.Thm_GlobalTheory_PerfdLat_projective_thetaK
import Theorems.hex_db.hex_db.Thm_GlobalTheory_PerfdLat_H_eq_map_thetaK
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one
import Theorems.hex_a6.hex_7b.Thm_GlobalTheory_PerfdLat_zeta_sub_one_dvd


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
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G) (n : ℕ) : Module.Projective S.R (H D c n) ∧ Module.Finite S.R (H D c n) := by
  obtain ⟨v, hv⟩ := zeta_sub_one_dvd S n
  have hr : IsSMulRegular S.R v := IsSMulRegular.of_mul (a := zeta S.ε (n + 1) - 1) (hv ▸ isSMulRegular_zeta_sub_one S 0)
  obtain ⟨h1, h2⟩ := projective_thetaK D c n
  have e := Submodule.equivMapOfInjective (LinearMap.lsmul S.R (Fin G.height → S.R) v)
    (fun x y h => funext fun j => hr (congrFun h j)) (thetaK D c (n + 1))
  rw [H_eq_map_thetaK D c n hv]
  exact ⟨.of_equiv e, .equiv e⟩
end GlobalTheory.PerfdLat
