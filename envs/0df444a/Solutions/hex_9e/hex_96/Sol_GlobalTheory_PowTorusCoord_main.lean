-- Prove2me | solution 1 for GlobalTheory.PowTorusCoord.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:05:05.05636+00:00
-- url     : https://prove2.me/submissions/e943b37f-acde-4a0b-86eb-37709de5d92d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPowGrpBaseChange
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsMonHomOfComm
import Definitions.hex_89.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowExt
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPow
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GmCharPow
import Theorems.hex_9e.hex_7b.Thm_GlobalTheory_PowTorusCoord_mul_box
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_PowTorusCoord_unit_box
import Theorems.hex_ab.hex_d4.Thm_GlobalTheory_PowTorusCoord_weight_box
import Theorems.hex_38.hex_17.Thm_GlobalTheory_BoxQk_exists_box_maps
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_isPowGrp_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PowTorusCoord
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoordPull GlobalTheory.PowLevelCompat GlobalTheory.SplitTorusPow
namespace GlobalTheory.PowTorusCoord
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (j : ℕ) (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre D.toPre j) (pA : IsPowPolAV A' A j) (pG : IsPowGrp G' G j) (e : ℕ) (g : GtCoord I D.toPre e G), ∃ g' : GtCoord I D'.toPre e G', (∀ (i : Fin j), g'.q ≫ (Over.pullback (thick R I e)).map (pD.pw.pr i) = (Over.pullback (thick R I e)).map (pG.pr i) ≫ g.q) ∧ (∀ (x : D'.toPre.X), ∃ hψ : ∀ (i : Fin j) (k : Fin 4), D'.toPre.Oφ ((Over.map (thick R I e)).map g'.q ≫ D'.toPre.prBe I e) x k ≫ (pD.pw.pr i).left = ((Over.pullback (thick R I e)).map (pG.pr i)).left ≫ D.toPre.Oφ ((Over.map (thick R I e)).map g.q ≫ D.toPre.prBe I e) (pD.xe x i) k, LB.Gen.Maps (LB.linCombIso pD.w _ Oinvε) (g'.t x) (GeneratorPullback.boxGen D.toPre.P.L (fun i => (pD.pw.pr i).left) _ Oinvε (fun i => GeneratorPullback.pullAlong D.toPre.P.L (pD.pw.pr i).left ((Over.pullback (thick R I e)).map (pG.pr i)).left _ Oinvε _ (hψ i) (g.t (pD.xe x i))))) := by
  intro hG R _ _ I j D D' A A' G G' _ _ _ _ pD _ pG e g
  obtain ⟨pGe, hGe⟩ := isPowGrp_baseChange _ _ (thick R I e) G' G j pG
  obtain ⟨pBe, hBe⟩ := isPowGrp_baseChange _ _ (thick R I e) D'.toPre.P.A D.toPre.P.A j pD.pw
  obtain ⟨q', hq, q_hom, q_flat, q_surj, -, q_aff⟩ := PowMap.main _ _ _ _ _ j pGe pBe g.q
  obtain ⟨i', hi, i_hom, -⟩ := PowMap.main _ _ _ _ _ j (isPowGrp _ pD.xe) pGe g.i
  have hker := PowKernel.main _ _ _ _ _ _ _ j (isPowGrp _ pD.xe) pGe pBe g.i g.q i' q' hi hq g.isKernel
  replace q_hom := q_hom g.q_hom
  simp only [hGe, hBe] at hq hi
  have hσ : ∀ i, IsMonHom ((Over.pullback (thick R I e)).map (pG.pr i)) := fun i => hGe i ▸ pGe.hom i
  have hp : ∀ i, ((Over.map (thick R I e)).map q' ≫ D'.toPre.prBe I e) ≫ pD.pw.pr i =
      (Over.map (thick R I e)).map ((Over.pullback (thick R I e)).map (pG.pr i)) ≫ g.pG := fun i => by
    have b : D'.toPre.prBe I e ≫ pD.pw.pr i =
        (Over.map (thick R I e)).map ((Over.pullback (thick R I e)).map (pD.pw.pr i)) ≫ D.toPre.prBe I e :=
      Over.OverMorphism.ext (pullback.lift_fst _ _ _).symm
    rw [Category.assoc, b, ← Category.assoc, ← Functor.map_comp, hq, Functor.map_comp, Category.assoc]
  have hO := Oφ_proj pD g.pG ((Over.map (thick R I e)).map q' ≫ D'.toPre.prBe I e) _ hp
  choose a ha H using fun x : D'.toPre.X => BoxQk.exists_box_maps pD.w pD.w_gen D.toPre.P.isLB D'.toPre.P.isLB _ (hO x)
    (fun i => g.t (pD.xe x i)) (fun i => g.t_gen _)
  have e₂ : (Over.map (thick R I e)).map η[thickObj R I e G'] ≫
      ((Over.map (thick R I e)).map q' ≫ D'.toPre.prBe I e) = 1 := by
    rw [← Category.assoc, ← Functor.map_comp, IsMonHom.one_hom]
    refine Over.OverMorphism.ext ((cubeMapOf (isGrpPullback_pullback D'.toPre.P.A (thick R I e))).e_comm.trans ?_)
    show thick R I e ≫ η[D'.toPre.P.A].left = (𝟙 _ ≫ thick R I e) ≫ η[D'.toPre.P.A].left
    rw [Category.id_comp]
  have aq : ((fst (splitTorus _ D'.toPre.X) (thickObj R I e G') ≫ i') * snd _ _) ≫ q' = snd _ _ ≫ q' := by
    rw [MonObj.mul_comp, Category.assoc, hker.w, ← Category.assoc, comp_toUnit, ← Hom.one_def, _root_.one_mul]
  have aO : (Over.map (thick R I e)).map (lift (fst (splitTorus _ D'.toPre.X) (thickObj R I e G') ≫ i') (snd _ _) ≫
        μ[thickObj R I e G']) ≫ ((Over.map (thick R I e)).map q' ≫ D'.toPre.prBe I e) =
      (Over.map (thick R I e)).map (snd (splitTorus _ D'.toPre.X) (thickObj R I e G')) ≫
        ((Over.map (thick R I e)).map q' ≫ D'.toPre.prBe I e) := by
    rw [← Category.assoc, ← Functor.map_comp, ← Hom.mul_def, aq, Functor.map_comp, Category.assoc]
  exact ⟨⟨q', q_hom, q_flat g.q_flat, q_surj g.q_surj, q_aff g.q_affine, i', i_hom g.i_hom, hker, a, ha,
    mul_box pD g.pG _ _ hp hG g.t a H g.t_mul,
    fun χ => unit_box pD g.pG _ _ hσ hp (H χ) e₂ (fun i => g.t_unit _),
    fun χ => weight_box pD g.pG _ _ hσ hp (H χ) g.i i' hi aO (fun i => g.t_weight _)⟩,
    hq, fun x => ⟨hO x, H x⟩⟩
end GlobalTheory.PowTorusCoord
