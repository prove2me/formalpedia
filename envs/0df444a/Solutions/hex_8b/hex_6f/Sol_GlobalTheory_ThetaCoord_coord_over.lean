-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.coord_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:00:44.118823+00:00
-- url     : https://prove2.me/submissions/6b29d58f-e4ee-4b27-8550-fdf3293b182e

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_ThetaCoord_lab_nsmul
import Theorems.hex_cf.hex_6e.Thm_GlobalTheory_ThetaCoord_lab_pow
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_ThetaCoord_pow_val_mul
import Theorems.hex_79.hex_fa.Thm_GlobalTheory_ThetaCoord_weilIs_lab
import Theorems.hex_e0.hex_63.Thm_GlobalTheory_CommutatorPairing_exists_commIsOf
import Theorems.hex_db.hex_af.Thm_GlobalTheory_GlobalLift_weilIs_of_commIsOf
import Theorems.hex_a0.hex_fa.Thm_GlobalTheory_ThetaCoord_exists_unit_isValueAt
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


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
theorem _root_.solution (hG : GlobalFnsSt) (P : PolAV S) {g m r N N' : ℕ} (hN : N = m ^ 2) (hN' : N' = r * m) (ho : Odd N')
    {pt : Fin (2 * g) → (T ⟶ P.A)} (h : ∀ i, pt i ^ (N' ^ 2) = 1) {ze : Γ(T.left, ⊤)ˣ} (hze : ze ^ (N' ^ 2) = 1)
    (hp : ∀ i j, WeilIs P.A P.L (N' ^ 2 : ℕ) (pt i) (pt j) (ze ^ stdSymp g i j))
    {v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ(T.left, ⊤)} (hv : IsThetaPtOver P N' (lab pt) v) :
    ∃ th', IsGenSec P.A P.L 1 th' ∧ ∀ th t (ρ : Γ(T.left, ⊤)), SecM.ofSec P.A th = ρ • SecM.ofSec P.A th' →
      IsThetaFamily P N m (fun a : Fin (2 * g) → ZMod (N' ^ 2) => lab pt a ^ r ^ 2) th t →
      ∀ (c : Fin (2 * g) → ZMod (N' ^ 2))
        (τ : LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => (lab pt c ^ N').left) (fun _ => (N : ℤ)))),
        τ.IsGen → ∃ u : Γ(T.left, ⊤)ˣ, ∀ a, IsValueAt P.A P.L N (t a) (lab pt c ^ N') τ
          (ρ * u * (ze ^ thetaCoordExp m r a c : Γ(T.left, ⊤)ˣ) * v (thetaCoordIdx m r a c)) := by
  have := P.isAb.comm
  have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
  obtain ⟨th', s', α', τ₀, W, t', w, u₀, hth, hα', hτ₀, hs', hW, ht', hw, hvw⟩ := hv
  refine ⟨th', hth, fun th t ρ hρ ⟨s, α, U, hα, hs, hU, ht⟩ c τ hτ => ?_⟩
  have hc := weilIs_lab hG P h hze hp fun a b => by
    obtain ⟨c, hc⟩ := CommutatorPairing.exists_commIsOf hG P.isAb P.isLB (W a) (W b)
    have := weilIs_of_commIsOf hG P.isAb P.isLB hc
    rw [(hW a).pt_eq, (hW b).pt_eq, ← Nat.cast_pow] at this
    exact ⟨c, this⟩
  rw [Nat.cast_pow] at hc
  obtain ⟨u, hu⟩ := exists_unit_isValueAt hG P.isAb P.isLB hN' (q := N) (q' := N' ^ 2)
    ⟨r ^ 2, by rw [hN, hN']; ring⟩ ho.pow hρ hα hα' hs hs' hτ₀ (Z := lab pt (m • c)) (h := lab pt c ^ N')
    (by rw [lab_nsmul h, ← pow_mul, Nat.mul_comm m r, ← hN']) (hW _) hτ
  refine ⟨u * u₀⁻¹, fun a => ?_⟩
  have := hu (lab pt (r • a)) (U a) (t a) (W (r • a + m • c)) (t' _) (w _) _ (lab_pow h _)
    (by rw [lab_nsmul h, ← pow_mul, ← sq]; exact hU a) (ht a) (by rw [← lab_add h]; exact hW _) (ht' _) (hw _)
    (hc _ _)
  convert this using 1
  rw [thetaCoordExp, pow_val_mul hze, thetaCoordIdx, hvw, Units.val_mul]
  linear_combination (ρ * u * (((ze ^ (labelSymp (m • c) (r • a)).val) ^ ((N' ^ 2 + 1) / 2) : Γ(T.left, ⊤)ˣ) :
    Γ(T.left, ⊤)) * w (r • a + m • c)) * u₀.inv_mul
end GlobalTheory.ThetaCoord
