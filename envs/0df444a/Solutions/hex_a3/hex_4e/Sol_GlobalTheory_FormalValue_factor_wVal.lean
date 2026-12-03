-- Prove2me | solution 1 for GlobalTheory.FormalValue.factor_wVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:06:51.142196+00:00
-- url     : https://prove2.me/submissions/cf636c29-9576-46c0-b8a5-29f10c8656ce

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_FormalValue_fstG_mono
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_33.hex_2a.Thm_GlobalTheory_FormalValue_HasCoords_top_le_chart
import Theorems.hex_e8.hex_6c.Thm_GlobalTheory_FormalValue_HasCoords_toStkA_wVal
import Theorems.hex_68.hex_4e.Thm_GlobalTheory_FormalValue_wv_comp_thickMap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_60.hex_42.Thm_GlobalTheory_ne_top_of_isHausdorff
import Theorems.hex_d6.hex_a5.Thm_GlobalTheory_thickMap_comp_fGl
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
variable {J : Ideal S} [IsLocalRing S] [IsAdicComplete J S] {jL jL' : U.LG.L.ι} {jM jM' : D.toPre.P.L.ι}
namespace GlobalTheory.FormalValue
theorem _root_.solution {e : ℕ} {y : Sp (S ⧸ J ^ (e + 1)) ⟶ (thickObj R I e G).left}
    {y' : Sp (S ⧸ J ^ (e + 1 + 1)) ⟶ (thickObj R I (e + 1) G).left} (hy : HasCoords U g x e (thick S J e) y)
    (hy' : HasCoords U g x (e + 1) (thick S J (e + 1)) y') (hL : ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL)
    (hM : ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1))) (wVal U (e + 1) y' jL jM) =
      wVal U e y jL jM := by
  have := isLocalRing_quotient_pow (ne_top_of_isHausdorff J) e
  have := fstG_mono (I := I) (G := G) (e + 1)
  have ht := hy.top_le_chart hL hM (show cpt (S ⧸ J ^ (e + 1)) ∈ (⊤ : (Sp (S ⧸ J ^ (e + 1))).Opens) from trivial)
  have e₁ : thickTrans S J e ≫ y' = y ≫ thickMap R I e G := by
    rw [← cancel_mono (fstG I (e + 1) G).left, Category.assoc, Category.assoc, hy'.1,
      show thickMap R I e G ≫ (fstG I (e + 1) G).left = (fstG I e G).left from thickMap_comp_fGl I e G, hy.1,
      ← Category.assoc, thickTrans_comp]
  have e₂ : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1))) (wVal U (e + 1) y' jL jM) =
      wVal U (e + 1) (thickTrans S J e ≫ y') jL jM := (valR_spMap _ y' _ (hy'.top_le_chart hL hM) _).symm
  apply toStkA_injective
  rw [e₂, (hy'.comp (thickTrans S J e)).toStkA_wVal hL hM, hy.toStkA_wVal hL hM, e₁,
    wv_comp_thickMap e y _ jM jL (mem_pull.1 ht.1) (mem_pull.1 ht.2)]
end GlobalTheory.FormalValue
