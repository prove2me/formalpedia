-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:40:17.560185+00:00
-- url     : https://prove2.me/submissions/bc0f2785-0e79-4186-b3eb-6c2be9657577

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_46.hex_44.Thm_GlobalTheory_VVRank_ofSec_eq_zero_of_twist
import Theorems.hex_87.hex_d1.Thm_GlobalTheory_VVRank_span_translates_eq_top
import Theorems.hex_70.hex_52.Thm_GlobalTheory_VVRank_surjective_mulT
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_e7.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_genPull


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
theorem _root_.solution (hLaw : Laws) {K : Type} [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) {m N : ℕ}
    (hN : N = m ^ 2) (hK : (N : K) ≠ 0) {I : Type} {x : I → (baseOver _ ⟶ P.A)}
    (hx : ∀ y : baseOver _ ⟶ P.A, y ^ N = 1 → ∃ i, x i = y) {th t} (hth : IsGenSec P.A P.L 1 th)
    (H : IsThetaFamily P N m x th t) :
    Submodule.span Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) (Set.range fun i => SecM.ofSec P.A (t i)) = ⊤ := by
  obtain ⟨s, α, U, hα, hs, hU, ht⟩ := H
  have hN0 : N ≠ 0 := fun h => hK (by rw [h, Nat.cast_zero])
  have hm0 : m ≠ 0 := fun h => hN0 (by rw [hN, h]; rfl)
  have hk : N = 1 ∨ 4 ≤ N := by
    rcases Nat.lt_or_ge m 2 with h | h
    · left; rw [hN, show m = 1 by omega]; rfl
    · right; nlinarith
  have : Nonempty I := ⟨(hx 1 (one_pow _)).choose⟩
  obtain ⟨ρ, k₁, -, k₃, k₄⟩ := thetaGrp_acts_linearly hLaw.globalFns _ P N (baseOver _)
  simp only [← fun i => (k₁ _ _ _).1 (ht i)]
  refine span_translates_eq_top P.A (hLaw.irred K P N hk hK) ρ k₁ k₃ k₄ U (fun θ => ?_) _ fun h0 => ?_
  · obtain ⟨i, hi⟩ := hx θ.pt ((hLaw.kerPow _ P N (by omega) _ θ.pt).1 fun _ =>
      ⟨⊤, trivial, _, LB.isGen_genPull _ θ.φ θ.isGen _⟩)
    exact ⟨i, (hU i).pt_eq.trans hi⟩
  · have hint : IsIntegral (baseOver _ ⊗ P.A).left :=
      (forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ P.A.hom P.isAb.smooth
        P.isAb.geomConnected).geometrically_isIntegral (𝟙 _) _ _ (IsPullback.of_hasPullback (𝟙 _) P.A.hom).flip
    have hz := ofSec_eq_zero_of_twist P.A P.isLB
      (surjective_mulT P.A m (hLaw.mulN _ P m (by omega)).2.2.1 _) hs h0
    have : Subsingleton (SecM P.A P.L (1 : ℕ) (baseOver (Spec (CommRingCat.of K)))) :=
      subsingleton_of_forall_eq 0 fun y => by
        obtain ⟨r, hr⟩ := hth (SecM.toSec P.A y)
        have e : y = r • SecM.ofSec P.A th := Subtype.ext (funext hr)
        exact e.trans ((congrArg (r • ·) hz).trans (smul_zero r))
    have hnt : Nontrivial Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.domain_nontrivial
    have := hLaw.globalSectionsRank K P 1 le_rfl
    rw [Module.finrank_zero_of_subsingleton, one_pow] at this
    exact zero_ne_one this
end GlobalTheory.ThetaCoord
