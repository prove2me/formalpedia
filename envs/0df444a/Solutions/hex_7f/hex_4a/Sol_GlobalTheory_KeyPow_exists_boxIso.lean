-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_boxIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:07:32.30017+00:00
-- url     : https://prove2.me/submissions/48f58f29-1f36-4a1e-b7f1-3e1d01626f2c

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Theorems.hex_39.hex_97.Thm_GlobalTheory_KeyPow_mem_wchart_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
variable {X X' Y Y' : Scheme.{0}} {J : Type} [Fintype J] {L : LB X} {L' : LB X'} {φ : X' ⟶ X} {ψ : Y' ⟶ Y}
  {p : J → (Y ⟶ X)} {p' : J → (Y' ⟶ X')}
namespace GlobalTheory.KeyPow
theorem _root_.solution (hc : ∀ i, p' i ≫ φ = ψ ≫ p i) (w : LB.Iso L' (L.pull φ)) (hw : PGen w) :
    ∃ u : LB.Iso (LB.LinComb L' p' (fun _ => 1)) ((LB.LinComb L p (fun _ => 1)).pull ψ), PGen u ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (jj : J → L.ι) (jj' : J → L'.ι), ψ (r z) ∈ LB.wchart L p jj →
        r z ∈ LB.wchart L' p' jj' → gw u r z jj jj' = ∏ i, gw w (r ≫ p' i) z (jj i) (jj' i) := by
  have le : ∀ (q : (PUnit → J → L.ι) × (J → L'.ι)) (i : J),
      ((LB.LinComb L p (fun _ => 1)).pull ψ).U q.1 ⊓ LB.wchart L' p' q.2 ≤
        p' i ⁻¹ᵁ ((L.pull φ).U (fun _ => q.1 PUnit.unit i) ⊓ L'.U (q.2 i)) := fun q i y hy =>
    ⟨mem_pull.2 (by
      have := mem_wchart_iff.1 (mem_pull.1 hy.1) i
      rw [pt_eq hc] at this; exact this), mem_wchart_iff.1 hy.2 i⟩
  let u : LB.Iso (LB.LinComb L' p' (fun _ => 1)) ((LB.LinComb L p (fun _ => 1)).pull ψ) :=
    ⟨fun q => ∏ i, res (le q i) (pullU (p' i) _ (w.s (fun _ => q.1 PUnit.unit i, q.2 i)))⟩
  have hu : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (jj : J → L.ι) (jj' : J → L'.ι), ψ (r z) ∈ LB.wchart L p jj →
      r z ∈ LB.wchart L' p' jj' → gw u r z jj jj' = ∏ i, gw w (r ≫ p' i) z (jj i) (jj' i) := by
    intro Z r z jj jj' h₁ h₂
    have hm : r z ∈ ((LB.LinComb L p (fun _ => 1)).pull ψ).U (fun _ => jj) ⊓ LB.wchart L' p' jj' := ⟨mem_pull.2 h₁, h₂⟩
    exact (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ =>
      (gm_res r z (le (fun _ => jj, jj') i) hm _).trans (gm_pull r (p' i) z _ (le (fun _ => jj, jj') i hm) _))
  refine ⟨u, fun Z r z a a' b b' ha ha' hb hb' => ?_, hu⟩
  have m : ∀ (c : J → L.ι), ψ (r z) ∈ LB.wchart L p c → ∀ i, φ ((r ≫ p' i) z) ∈ L.U (c i) := fun c h i => by
    have := mem_wchart_iff.1 h i
    rw [pt_eq hc] at this; exact this
  rw [hu Z r z a b ha hb, hu Z r z a' b' ha' hb']
  refine Eq.trans ?_ (congrArg₂ (fun s t => s * t⁻¹ * _) (gm_linComb L p _ (r ≫ ψ) z a a' ha ha')
    (gm_linComb L' p' _ r z b b' hb hb')).symm
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hw Z (r ≫ p' i) z (a i) (a' i) (b i) (b' i) (m a ha i) (m a' ha' i) (mem_wchart_iff.1 hb i)
    (mem_wchart_iff.1 hb' i), zpow_one, zpow_one, Category.assoc, Category.assoc, hc]
end GlobalTheory.KeyPow
