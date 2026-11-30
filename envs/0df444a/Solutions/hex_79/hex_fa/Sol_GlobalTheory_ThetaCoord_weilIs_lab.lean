-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.weilIs_lab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:46:06.160303+00:00
-- url     : https://prove2.me/submissions/ce4682a9-08fc-4b2f-a4d8-503e2fa9812a

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_0b.hex_d6.Thm_GlobalTheory_ThetaCoord_lab_single
import Theorems.hex_79.hex_5d.Thm_GlobalTheory_ThetaCoord_char_ext
import Theorems.hex_a7.hex_ca.Thm_GlobalTheory_ThetaCoord_pow_val_add
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CommPairing_weilIs_symm
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_f8.hex_11.Thm_GlobalTheory_weilIs_mul_left
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (hG : GlobalFnsSt) (P : PolAV S) {g M : ℕ} [NeZero M] {pt : Fin (2 * g) → (T ⟶ P.A)}
    (h : ∀ i, pt i ^ M = 1) {ze : Γ(T.left, ⊤)ˣ} (hze : ze ^ M = 1)
    (hp : ∀ i j, WeilIs P.A P.L M (pt i) (pt j) (ze ^ stdSymp g i j))
    (hex : ∀ a b : Fin (2 * g) → ZMod M, ∃ c, WeilIs P.A P.L M (lab pt a) (lab pt b) c)
    (a b : Fin (2 * g) → ZMod M) : WeilIs P.A P.L M (lab pt a) (lab pt b) (ze ^ (labelSymp a b).val) := by
  have := P.isAb.comm
  choose c hc using hex
  have un : ∀ {x y : T ⟶ P.A} {c c'}, WeilIs P.A P.L M x y c → WeilIs P.A P.L M x y c' → c = c' := fun H H' =>
    CommutatorPairing.weilIs_unique hG P.isAb P.isLB H H'
  have h₁ : ∀ a a' b, c (a + a') b = c a b * c a' b := fun a a' b =>
    un (hc _ _) (by rw [lab_add h]; exact weilIs_mul_left hG S P M T _ _ _ _ _ (hc a b) (hc a' b))
  have h₂ : ∀ a b, c a b = (c b a)⁻¹ := fun a b => un (hc _ _) (weilIs_symm P.isLB (hc b a))
  rw [← char_ext (fun a => c a b) (fun a => ze ^ (labelSymp a b).val) (fun _ _ => h₁ _ _ _)
    (fun a a' => by
      rw [← pow_val_add hze]; simp only [labelSymp, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun i => char_ext (fun b => c (Pi.single i 1) b) (fun b => ze ^ (labelSymp (Pi.single i 1) b).val)
      (fun b b' => by rw [h₂, h₁, mul_inv, ← h₂, ← h₂])
      (fun a a' => by
        rw [← pow_val_add hze]; simp only [labelSymp, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
      (fun j => ?_) b) a]
  · exact hc a b
  have e : labelSymp (Pi.single i (1 : ZMod M)) (Pi.single j 1) = (stdSymp g i j : ℤ) := by
    simp [labelSymp, Pi.single_apply]
  have := hc (Pi.single i 1) (Pi.single j 1)
  rw [lab_single h, lab_single h] at this
  rw [un this (hp i j), e, ← zpow_natCast, ZMod.val_intCast]
  exact zpow_eq_zpow_emod _ (by rw [zpow_natCast, hze])
end GlobalTheory.ThetaCoord
