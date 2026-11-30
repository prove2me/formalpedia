-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.expandsAt_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:19.92824+00:00
-- url     : https://prove2.me/submissions/dcec9ac0-2859-411d-b735-decba92d3bbd

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_69.hex_a4.Thm_GlobalTheory_TorsionTranslate_mono_fst
import Theorems.hex_7b.hex_93.Thm_GlobalTheory_TorsionTranslate_comp_pt
import Theorems.hex_88.hex_51.Thm_GlobalTheory_TorsionTranslate_translate_val
import Theorems.hex_2c.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_of_val
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
open TorusInvariance TorusCoord
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution (hGF : GlobalFnsSt) (k e : ℕ) (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ G)
    (gp : GtPt D.toPre (𝟙_ (Over (Spec (CommRingCat.of R))))) (hx : x ^ k = 1)
    (xe : Over.mk (thick R I e) ⟶ (Over.map (thick R I e)).obj (thickObj R I e G))
    (h₁ : xe ≫ fstG I e G = toUnit _ ≫ x) (h₂ : xe ≫ (U.gt e).pG = toUnit _ ≫ gp.b)
    (h₃ : ∀ χ, LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ ((U.gt e).t χ) xe.left)
      (LB.pullGen D.toPre.P.L _ _ (gp.s χ) (toUnit (Over.mk (thick R I e))).left))
    (ν : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 2) ![eSec D.toPre.P.A, gp.b.left] (DegPre.lineε k)))
    (ν' : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![eSec G, x.left] (DegPre.lineε k)))
    (hν : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (z : Z) (J) (N),
        Good D.toPre.P.L z J → Good U.LG.L z N →
        val ν (r ≫ thick R I e) z J = val ν' (r ≫ thick R I e) z N *
          (wVal U e z J N (r ≫ eSec (thickObj R I e G)) ^ (k : ℤ) * wVal U e z J N (r ≫ xe.left) ^ (-(k : ℤ))))
    (uL : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![𝟙 G.left, (𝟙 G * (toUnit G ≫ x)).left] ![(k : ℤ), -(k : ℤ)]))
    (vL : ∀ (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ G) (z : T.left) (J), Good U.LG.L z J →
        val uL ρ.left z J = cubN (cubV U.cubG z J) k 1 (toUnit T ≫ x) ρ * val ν' (toUnit T).left z J)
    (uM : ∀ α, LB.Gen (LB.LinComb D.toPre.P.L (Sum.elim (D.toPre.famφB α)
      (fun i => (𝟙 D.toPre.P.A * (toUnit D.toPre.P.A ≫ gp.b)).left ≫ D.toPre.famφB α i)) (DegPre.deltaε k)))
    (vM : ∀ α (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ D.toPre.P.A) (z : T.left) (J), Good D.toPre.P.L z J →
        val (uM α) ρ.left z J = cubN (cubV D.toPre.cub z J) k 1 (toUnit T ≫ gp.b) ρ * val ν (toUnit T).left z J *
          (cubV D.toPre.cub z J (DVR.cP D.toPre T α) ρ (toUnit T ≫ gp.b))⁻¹ * val (gp.s α) (toUnit T).left z J)
    (σ σ' : H0 U.LG.L k) (f f' : ∀ α, D.toPre.SecB k α)
    (hσ : GeneratorPullback.SecRel U.LG.L _ _ σ' _ _ σ (𝟙 G * (toUnit G ≫ x)).left _ _ uL)
    (hf : ∀ α, GeneratorPullback.SecRel D.toPre.P.L _ _ (f' α) _ _ (f α) (𝟙 D.toPre.P.A * (toUnit D.toPre.P.A ≫ gp.b)).left _ _ (uM α))
    (hE : U.ExpandsAt e k σ f) : U.ExpandsAt e k σ' f' := by
  have : IsClosedImmersion (thick R I e) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have := mono_fst (I := I) e G
  have hxe : xe.left ≫ (thickObj R I e G).hom = 𝟙 _ := by
    rw [← cancel_mono (thick R I e), Category.assoc, Category.id_comp]
    exact Over.w xe
  obtain ⟨ξ, hξ⟩ : ∃ ξ : thickObj R I e G ⟶ thickObj R I e G, ξ.left = (thickObj R I e G).hom ≫ xe.left :=
    ⟨Over.homMk ((thickObj R I e G).hom ≫ xe.left) ((Category.assoc _ _ _).trans
      ((congrArg ((thickObj R I e G).hom ≫ ·) hxe).trans (Category.comp_id _))), rfl⟩
  have u₀ : (toUnit ((Over.map (thick R I e)).obj (thickObj R I e G))).left =
      (thickObj R I e G).hom ≫ thick R I e := rfl
  have gξ : toG I G e _ ξ = toUnit _ ≫ x := Over.OverMorphism.ext (by
    show ξ.left ≫ (fstG I e G).left = ((thickObj R I e G).hom ≫ thick R I e) ≫ x.left
    rw [hξ, Category.assoc, Category.assoc]
    exact congrArg (fun q => (thickObj R I e G).hom ≫ q.left) h₁)
  have bξ : toB U e _ ξ = toUnit _ ≫ gp.b := Over.OverMorphism.ext (by
    show ξ.left ≫ (U.gt e).pG.left = ((thickObj R I e G).hom ≫ thick R I e) ≫ gp.b.left
    rw [hξ, Category.assoc, Category.assoc]
    exact congrArg (fun q => (thickObj R I e G).hom ≫ q.left) h₂)
  have g₁ : toG I G e _ (𝟙 (thickObj R I e G)) = fstG I e G := Over.OverMorphism.ext (Category.id_comp _)
  have b₁ : toB U e _ (𝟙 (thickObj R I e G)) = (U.gt e).pG := Over.OverMorphism.ext (Category.id_comp _)
  have hk : ξ ^ k = 1 := by
    have : toG I G e _ (ξ ^ k) = toG I G e _ 1 := by
      rw [map_pow, map_one, gξ]
      exact (map_pow (preHom (toUnit _)) x k).symm.trans ((congrArg _ hx).trans (map_one (preHom (toUnit _))))
    exact Over.OverMorphism.ext ((cancel_mono (fstG I e G).left).1 (congrArg (fun q => q.left) this))
  have tg : (𝟙 (thickObj R I e G) * ξ).left ≫ DVR.fGl I G e = DVR.fGl I G e ≫ (𝟙 G * (toUnit G ≫ x)).left := by
    have : toG I G e _ (𝟙 (thickObj R I e G) * ξ) = fstG I e G ≫ (𝟙 G * (toUnit G ≫ x)) := by
      rw [map_mul, g₁, gξ, MonObj.comp_mul, comp_pt, Category.comp_id]
    exact congrArg (fun q => q.left) this
  have tb : (𝟙 (thickObj R I e G) * ξ).left ≫ DVR.pGl U e =
      DVR.pGl U e ≫ (𝟙 D.toPre.P.A * (toUnit D.toPre.P.A ≫ gp.b)).left := by
    have : toB U e _ (𝟙 (thickObj R I e G) * ξ) = (U.gt e).pG ≫ (𝟙 _ * (toUnit D.toPre.P.A ≫ gp.b)) := by
      rw [map_mul, b₁, bξ, MonObj.comp_mul, comp_pt, Category.comp_id]
    exact congrArg (fun q => q.left) this
  obtain ⟨S, hS⟩ := DVR.expandsAt_val U e k σ f hE
  refine DVR.expandsAt_of_val U e k σ' f' S fun z J hJ => ?_
  obtain ⟨S₀, S₁⟩ := hS _ (𝟙 (thickObj R I e G) * ξ).left z J hJ
  have F : ∀ α, sval (f' α) (DVR.pGl U e) z J = sval (f α) ((𝟙 (thickObj R I e G) * ξ).left ≫ DVR.pGl U e) z J *
      (val (uM α) (DVR.pGl U e) z J).val := fun α => by
    rw [tb]
    exact (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ _).1 (hf α) _ _ z J hJ
  refine ⟨fun α hα => by rw [F, S₀ α hα, zero_mul], fun jL hL => ?_⟩
  obtain ⟨N, hN, eN⟩ := exists_good U.LG.L U.LG.isLB z (K := PUnit) (fun _ => DVR.fGl I G e) (fun _ => jL)
    (fun _ _ _ => rfl) (fun _ => hL)
  obtain rfl : N (DVR.fGl I G e) = jL := eN PUnit.unit
  have sv : ∀ (s : H0 U.LG.L k) (q : (thickObj R I e G).left ⟶ G.left), DVR.sv U k s q z (N q) = sval s q z N :=
    fun s q => (sval_of s q z N (fun _ => N q) (fun _ => congrArg N (Category.comp_id _))).symm
  have sL : sval σ' (DVR.fGl I G e) z N = sval σ ((𝟙 (thickObj R I e G) * ξ).left ≫ DVR.fGl I G e) z N *
      (val uL (DVR.fGl I G e) z N).val := by
    rw [tg]
    exact (secRel_iff U.LG.isLB _ _ _ _ _ _ _ _ _ _).1 hσ _ _ z N hN
  have E := S₁ (N ((𝟙 (thickObj R I e G) * ξ).left ≫ DVR.fGl I G e)) (hN _)
  rw [sv] at E
  have w₁ : DVR.wv U e (𝟙 _) z (J (DVR.pGl U e)) (N (DVR.fGl I G e)) = wVal U e z J N (𝟙 (thickObj R I e G) :).left := by
    rw [wVal, Over.id_left, Category.id_comp, Category.id_comp]; rfl
  have key : ∀ α, DVR.wv U e (𝟙 _) z (J (DVR.pGl U e)) (N (DVR.fGl I G e)) ^ k * val uL (DVR.fGl I G e) z N *
      val (DVR.tG U e α) (𝟙 (thickObj R I e G) * ξ).left z J =
      wVal U e z J N (𝟙 (thickObj R I e G) * ξ).left ^ k * val (uM α) (DVR.pGl U e) z J *
        val (DVR.tG U e α) (𝟙 _) z J := fun α => by
    have a := translate_val U hGF k (𝟙 (thickObj R I e G)) ξ hk hJ hN
      ((hν _ (thickObj R I e G).hom z J N hJ hN).trans (by rw [hξ]; rfl)) α
    have t : val ((U.gt e).t α) ξ.left z J = val (gp.s α) ((thickObj R I e G).hom ≫ thick R I e) z J := by
      rw [hξ]
      exact (val_pull hJ _ _ _).symm.trans ((val_corr hJ (h₃ α) _).trans (val_pull hJ _ _ _))
    rw [g₁, b₁, gξ, bξ, t] at a
    rw [w₁, vL _ (fstG I e G) z N hN, vM α _ (U.gt e).pG z J hJ]
    exact a
  refine (wVal U e z J N (𝟙 (thickObj R I e G) * ξ).left ^ k).mul_right_inj.1 ?_
  rw [sv, sL, mul_left_comm, ← _root_.mul_assoc (wVal U e z J N (𝟙 (thickObj R I e G) * ξ).left ^ k).val]
  refine (congrArg (fun q => _ * (q * _)) E).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have := congrArg Units.val (key α)
  simp only [Units.val_mul] at this
  rw [F]
  linear_combination sval (f α) ((𝟙 (thickObj R I e G) * ξ).left ≫ DVR.pGl U e) z J * this
end GlobalTheory.TorsionTranslate
