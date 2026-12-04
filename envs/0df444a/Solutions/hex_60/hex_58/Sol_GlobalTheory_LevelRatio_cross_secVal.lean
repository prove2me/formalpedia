-- Prove2me | solution 1 for GlobalTheory.LevelRatio.cross_secVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:54:48.216892+00:00
-- url     : https://prove2.me/submissions/f87cf132-593b-401c-9dfb-6cfb00431123

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Theorems.hex_e8.hex_58.Thm_GlobalTheory_LevelRatio_exists_expandsF
import Theorems.hex_1e.hex_14.Thm_GlobalTheory_LevelRatio_exists_ptsEquiv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_30.hex_da.Thm_GlobalTheory_values_at_translate
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LevelRatio
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : Unif I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.LevelRatio
theorem _root_.solution (hG : GlobalFnsSt) (hK : KerPowSt) (hk : 1 ≤ k) (p : QkPt D.toPre F k)
    (x : TFK (R := R) F ⟶ A.A) (xG : TF (R := R) F ⟶ G) (hx : QkToAkU U.toUnifPre F k p x)
    (hxG : x.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = xG.left) : xG ^ k = 1 ∧
    ∀ (v : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))), v.IsGen →
      ∀ (σ₁ σ₂ σ₁' σ₂' : H0 U.LG.L k) (f₁ f₂ f₁' f₂' : ∀ x, SecBMod D.toPre k x) (s₁ s₂ s₁' s₂' : Fam D.toPre F k)
        (e₁ e₂ e₁' e₂' : F), (∀ n, U.toUnifPre.ExpandsAt n k σ₁ f₁) → (∀ n, U.toUnifPre.ExpandsAt n k σ₂ f₂) →
        (∀ n, U.toUnifPre.ExpandsAt n k σ₁' f₁') → (∀ n, U.toUnifPre.ExpandsAt n k σ₂' f₂') →
        (∀ x, famComp D.toPre F k x s₁ = e₁ • resF D.toPre F k x (f₁ x)) →
        (∀ x, famComp D.toPre F k x s₂ = e₂ • resF D.toPre F k x (f₂ x)) →
        (∀ x, famComp D.toPre F k x s₁' = e₁' • resF D.toPre F k x (f₁' x)) →
        (∀ x, famComp D.toPre F k x s₂' = e₂' • resF D.toPre F k x (f₂' x)) →
        PhiRel D.toPre F k p v s₁ s₁' → PhiRel D.toPre F k p v s₂ s₂' →
        ∀ (z : TF (R := R) F ⟶ G) (j j' : U.LG.L.ι), ⊤ ≤ (z * xG).left ⁻¹ᵁ U.LG.L.U j → ⊤ ≤ z.left ⁻¹ᵁ U.LG.L.U j' →
          e₁ * FormalValue.secVal (S := F) U.toUnifPre σ₁ (z * xG).left j *
              (e₂' * FormalValue.secVal (S := F) U.toUnifPre σ₂' z.left j') =
            e₂ * FormalValue.secVal (S := F) U.toUnifPre σ₂ (z * xG).left j *
              (e₁' * FormalValue.secVal (S := F) U.toUnifPre σ₁' z.left j') := by
  obtain ⟨w, hw⟩ := U.ext
  obtain ⟨Φ, hΦ⟩ := exists_ptsEquiv U.toUnifPre F
  obtain rfl : Φ x = xG := Over.OverMorphism.ext ((hΦ x).trans hxG)
  refine ⟨by rw [← map_pow, (hx w hw).1, map_one], fun v hv σ₁ σ₂ σ₁' σ₂' f₁ f₂ f₁' f₂' s₁ s₂ s₁' s₂' e₁ e₂ e₁' e₂'
    a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' c₁ c₂ z j j' hj hj' => ?_⟩
  obtain ⟨z, rfl⟩ := Φ.surjective z
  rw [← map_mul] at hj ⊢
  obtain ⟨nu, hnu⟩ := exists_expandsF U.toUnifPre F (k := k) w hw
  obtain ⟨t₁, d₁, v₁⟩ := hnu σ₁ f₁ s₁ e₁ a₁ b₁
  obtain ⟨t₂, d₂, v₂⟩ := hnu σ₂ f₂ s₂ e₂ a₂ b₂
  obtain ⟨t₁', d₁', v₁'⟩ := hnu σ₁' f₁' s₁' e₁' a₁' b₁'
  obtain ⟨t₂', d₂', v₂'⟩ := hnu σ₂' f₂' s₂' e₂' a₂' b₂'
  let y : Sp F := IsLocalRing.closedPoint F
  have ch : ∀ u : TFK (R := R) F ⟶ A.A, ∃ i, ⊤ ≤ u.left ⁻¹ᵁ A.L.U i ∧
      ⊤ ≤ (ptSecT A.A u).left ⁻¹ᵁ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U (fun _ => i) := fun u => by
    obtain ⟨i, hi⟩ := exists_chart A.isLB (u.left y)
    refine ⟨i, (top_le_iff_mem (F := F) u.left _ y).2 hi, (top_le_iff_mem (F := F) _ _ y).2 (mem_wchart.2 fun _ => ?_)⟩
    have : (ptSecT A.A u).left ≫ (snd (TFK (R := R) F) A.A).left = u.left :=
      congrArg (fun q => q.left) (lift_snd _ _ : ptSecT A.A u ≫ snd _ _ = _)
    have h' : ((ptSecT A.A u).left ≫ (snd (TFK (R := R) F) A.A).left) y ∈ A.L.U i := this.symm ▸ hi
    exact h'
  obtain ⟨i, hi, gi⟩ := ch (z * x)
  obtain ⟨i', hi', gi'⟩ := ch z
  have key := (values_at_translate hG hK U F hk p x hx w hw v hv).2.2 t₁ t₂ t₁' t₂' s₁ s₂ s₁' s₂' d₁ d₂ c₁ c₂ d₁' d₂'
    z _ _ gi gi'
  rw [v₁ _ _ i j (hΦ _).symm hi hj, v₂ _ _ i j (hΦ _).symm hi hj, v₁' _ _ i' j' (hΦ _).symm hi' hj',
    v₂' _ _ i' j' (hΦ _).symm hi' hj']
  linear_combination (nu (z * x) i j * nu z i' j') * key
end GlobalTheory.LevelRatio
