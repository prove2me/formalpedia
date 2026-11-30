-- Prove2me | solution 1 for GlobalTheory.ChartPush.cub_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:57:58.433859+00:00
-- url     : https://prove2.me/submissions/7bafb557-ed7f-439b-8749-7540fb0d8f1a

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_d1.hex_09.Thm_GlobalTheory_DegPull_pmaps_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hom_ext_triple
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_74.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_psum_single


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
variable {Z : Scheme.{0}} {z : Z} {J : (Z ⟶ t.G.left) → t.PP.L.ι} {J' : (Z ⟶ t'.G.left) → t'.PP.L.ι}
  (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J')
include hJ hJ'
namespace GlobalTheory.ChartPush
theorem _root_.solution (hc : LB.Gen.Maps (LB.linCombIso w (thφ t'.G (x3 t'.G)) thε) t'.cub.t (ν.cm.thetaPull t.PP.L t.cub.t))
    {Y : Scheme.{0}} {g : Y ⟶ X} {g' : Y ⟶ X'} {a' b' c' : Over.mk g' ⟶ t'.G} {a b c : Over.mk g ⟶ t.G}
    (ha : a'.left ≫ ν.φ = a.left) (hb : b'.left ≫ ν.φ = b.left) (hc' : c'.left ≫ ν.φ = c.left) (r : Z ⟶ Y) :
    val (L := t.PP.L) (φ := thφ t.G (x3 t.G)) (ε := thε) t.cub.t (r ≫ (lift a (lift b c)).left) z J =
      lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) (a' * b') c' *
        (lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) a' c')⁻¹ *
        (lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) b' c')⁻¹ *
        val (L := t'.PP.L) (φ := thφ t'.G (x3 t'.G)) (ε := thε) t'.cub.t (r ≫ (lift a' (lift b' c')).left) z J' := by
  have pm := (maps_iff w (thφ t'.G (x3 t'.G)) (thφ t.G (x3 t.G)) thε t'.cub.t t.cub.t ν.cm.F3
    (ν.cm.thetaPull t.PP.L t.cub.t) (ν.cm.theta_le t.PP.L) (fun _ => rfl)).1 hc
  have e := DegPull.pmaps_val (φ' := thφ t'.G (x3 t'.G)) (φ := thφ t.G (x3 t.G)) (ε := thε)
    (fun I => ν.cm.psum_comm I.down) pm (r ≫ (lift a' (lift b' c')).left) z hJ hJ'
  have q : (lift a' (lift b' c')).left ≫ ν.cm.F3 = (lift a (lift b c)).left := hom_ext_triple _ fun i => by
    have := ν.cm.psum_comm {i}
    rw [psum_single, psum_single] at this
    rw [Category.assoc, ← this, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
    fin_cases i
    · simpa [x3] using ha
    · simpa [x3] using hb
    · simpa [x3] using hc'
  rw [Category.assoc r, q] at e
  refine e.trans (congrArg₂ (· * ·) ?_ rfl)
  have p := prod_cub a' b' c' (fun q => om w z J J' (r ≫ q))
  refine Eq.trans (Finset.prod_congr rfl fun I _ => ?_) (p.trans ?_)
  · exact congrArg (fun q => om w z J J' q ^ thε I) (Category.assoc _ _ _)
  · apply Additive.ofMul.injective
    simp only [lam, ofMul_mul, ofMul_inv]
    abel
end GlobalTheory.ChartPush
