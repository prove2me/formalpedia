-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC.famBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:30:49.50034+00:00
-- url     : https://prove2.me/submissions/c533e426-8531-4bdf-bb4a-4c429f1c33aa

import Definitions.hex_f2.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamEqZero
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_7d.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RegUnifC
import Theorems.hex_a5.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_rhoK_jFK
import Theorems.hex_58.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_bcA_fst
import Theorems.hex_19.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_bcA_snd
import Theorems.hex_7b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_bcA_tr
import Theorems.hex_27.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_formBC
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_ba.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_famMult
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.UUA
open ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {R : Type} [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra (FractionRing R) F]
variable (D : DegPre R)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
theorem _root_.solution (hG : GlobalFnsSt) (k : ℕ) (s : Fam D (FractionRing R) k) :
    ∃ s' : Fam D F k, ∀ α (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D F).left) (z : Z) J, Good D.P.L z J →
      sval (s'.s α) r z J = sval (s.s α) (r ≫ (bcA F D).left) z J := by
  have hL := D.P.isLB
  choose t ht using fun α => exists_sec hL (formBC F D k α)
    (pullSec D.P.L (DegPre.famφ D (FractionRing R) α) (DegPre.famε k) (s.s α) (bcA F D).left)
  have ht' : ∀ α (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D F).left) (z : Z) J, Good D.P.L z J →
      sval (t α) r z J = sval (s.s α) (r ≫ (bcA F D).left) z J := fun α Z r z J hJ =>
    (ht α Z r z J hJ).trans (sval_pullSec _ _ _ _ _ _ hJ)
  have fe : DegPre.FamFE D F k t := by
    intro mu α u hu hc
    refine (secRel_iff hL _ _ _ _ _ _ _ _ _ u).2 fun y J hJ => ?_
    obtain ⟨⟨uK, huK, hcK⟩, -⟩ := gen_fe (D := D) (F := FractionRing R) hG k mu α
    have rK := (secRel_iff hL _ _ _ _ _ _ _ _ _ uK).1 (s.fe mu α uK huK hcK) _ (bcA F D).left y J hJ
    have vF := (gen_fe (D := D) (F := F) hG k mu α).2 u hu hc _ (𝟙 _) y J hJ
    have vK := (gen_fe (D := D) (F := FractionRing R) hG k mu α).2 uK huK hcK _ (bcA F D) y J hJ
    rw [Over.id_left] at vF
    rw [ht' _ _ _ y J hJ, ht' _ _ _ y J hJ]
    simp only [Category.id_comp]
    rw [rK, ← Over.comp_left, bcA_tr, Over.comp_left, vF, vK]
    have e1 : bcA F D ≫ fst _ _ ≫ cP D (TF (R := R) (FractionRing R)) mu = cP D _ mu := by
      rw [← Category.assoc, comp_cP]
    have e2 : 𝟙 (DegPre.BF D F) ≫ fst _ _ ≫ cP D (TF (R := R) F) mu = cP D _ mu := by
      rw [Category.id_comp, comp_cP]
    have e3 : bcA F D ≫ DegPre.prB D (FractionRing R) = DegPre.prB D F := bcA_snd F D
    have e4 : 𝟙 (DegPre.BF D F) ≫ DegPre.prB D F = DegPre.prB D F := Category.id_comp _
    have e5 : ((bcA F D ≫ fst _ _).left ≫ jFK (R := R) (FractionRing R)) =
        (𝟙 _ ≫ fst (TF (R := R) F) D.P.A).left ≫ jFK (R := R) F := by
      rw [bcA_fst, Over.comp_left, Category.assoc, rhoK_jFK, Category.id_comp]
    unfold uVal
    rw [e1, e2, e3, e4]
    congr 1
    rw [val_famMult _ hJ, val_famMult _ hJ, e5]
  exact ⟨⟨t, fe⟩, ht'⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
