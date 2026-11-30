-- Prove2me | solution 1 for GlobalTheory.SimilPull.exists_gen_similitude_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:08:20.058265+00:00
-- url     : https://prove2.me/submissions/77c6b972-2c36-46bc-8043-39ddca341da8

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_15.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsGenSimilitudePull
import Theorems.hex_b2.hex_5b.Thm_GlobalTheory_SimilPull_prod_quad_rows_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8d.hex_ca.Thm_GlobalTheory_PrimNorm_hasGen_iff
import Theorems.hex_12.hex_90.Thm_P2M_GlobalTheory_PrimNorm_diff__ptCls_d2e2402d09ba
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilPull
open GlobalTheory.PrimNorm GlobalTheory.MulPull
namespace GlobalTheory.SimilPull
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : KeyIn R) (m : ℕ) (al : Matrix (Fin 4) (Fin 4) ℤ) (ξ : Fin 4 → Pt x), al.transpose * al = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) → (∀ c, (List.ofFn fun r : Fin 4 => ξ r ^ al r c).prod = 1) → ∃ w : LB.Gen (LB.LinComb x.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun r => (alMap x al r (ξ r)).left) (fun c => (Out.powPr x.P.A c).left)) (Sum.elim (fun _ => 1) (fun _ => -(m : ℤ)))), w.IsGen := by
  intro laws R _ _ _ x m al ξ hal hk
  have hL := x.P.isLB
  let T := Out.powObj x.P.A 4
  obtain ⟨⟨cub⟩, -⟩ := laws.cube _ x.P ⟨x.P.L, x.rig, hL, x.rig_gen⟩ rfl
  have hconst : ∀ z : Pt x, ptCls x.P.L T (toUnit T ≫ z) = 1 := fun z => by
    have h : HasGen x.P.L (K := PUnit) (fun _ => z.left) (fun _ => 1) :=
      DVR.exists_gen_of_local (V := R) x.P.L hL (K := PUnit) (fun _ => z.left) (fun _ => 1)
    have e := (hasGen_iff hL _ _).1 (h.pull (toUnit T).left)
    rw [Fintype.prod_unique, zpow_one] at e
    exact e
  have h2 : ∀ y : T ⟶ x.P.A, ptCls x.P.L T (y ^ 2) = ptCls x.P.L T y ^ 4 := fun y => by
    have h : HasGen x.P.L (K := Fin 2) ![𝟙 x.P.A.left, (Out.mulA x.P.A 2).left] ![((2 : ℕ) : ℤ) ^ 2, -1] :=
      laws.mulPull _ x.P 2
    have e := (hasGen_iff hL _ _).1 (h.pull y.left)
    have e₂ : y ≫ Out.mulA x.P.A 2 = y ^ 2 := by rw [Out.mulA, MonObj.comp_pow, Category.comp_id]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id,
      ← Over.comp_left, e₂, zpow_neg, zpow_one, mul_inv_eq_one] at e
    refine e.symm.trans ?_
    norm_num
  have key := prod_quad_rows_mul (q := ptCls x.P.L T) (diff₃_ptCls hL ⟨cub.t, cub.isGen⟩)
    (by simpa only [MonObj.comp_one] using hconst 1) h2 (fun r c => al r c) (m : ℤ)
    (fun c c' => by
      have := congrFun (congrFun hal c) c'
      simpa [Matrix.mul_apply, Matrix.one_apply] using this)
    (fun c => Out.powPr x.P.A c) (fun r => toUnit T ≫ ξ r) (fun r => hconst _) (fun c => by
      have e := congrArg (fun z : Pt x => toUnit T ≫ z) (hk c)
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, MonObj.comp_mul, GrpObj.comp_zpow,
        MonObj.comp_one] at e
      simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero] using e)
  refine (hasGen_iff hL _ _).2 ?_
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_one, zpow_neg, Finset.prod_inv_distrib,
    mul_inv_eq_one, Finset.prod_zpow]
  refine Eq.trans (Finset.prod_congr rfl fun r _ => ?_) key
  rw [alMap, List.prod_ofFn]
end GlobalTheory.SimilPull
