-- Prove2me | solution 1 for GlobalTheory.GermRatio.val_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:09:25.858839+00:00
-- url     : https://prove2.me/submissions/d6e2959b-7621-4b8b-b1a8-e01254ed4bdd

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCongr
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Definitions.hex_ee.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCastProdAlong
import Theorems.hex_52.hex_d4.Thm_GlobalTheory_GermRatio_clause_along
import Theorems.hex_cf.hex_21.Thm_GlobalTheory_GermRatio_val_cast_prod_along
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_e8.Thm_GlobalTheory_BoxFamily_mapsAt_val
import Theorems.hex_d3.hex_6c.Thm_GlobalTheory_PowGerm_FrameN_corr_genCast
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GCorCut Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermRatio
open GlobalTheory.BoxFamily GlobalTheory.PowGerm.FrameN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V]
variable [IsDomain V] {I : Ideal V} {t : SAB H (Sp V)} {P : PELUnif I t} {d : ℕ}
  {xT : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {act : 𝓞 E → Fin d → PS V 1 d} {eT : ∀ m, FrTyG t (𝟙 (Sp V)) d xT m} {wPT : PrimTyG t}
  {n : ℕ} {D' : DegData V I} {A' : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G' : Over (Sp V)}
  [GrpObj G'] [IsCommMonObj G'] {pD : IsPowDeg D'.toPre P.D.toPre n} {pA : IsPowPolAV A' P.A n} {pG : IsPowGrp G' t.G n}
  {U' : Unif I D' A' G'} {PU : UnifPowOf pD pA pG U' P.U}
  {F : Type} [Field F] [Algebra (FractionRing V) F] [Algebra V F] {q : ℕ} {σ' : U'.toUnifPre.SecGF F q} {f : PS F n d}
namespace GlobalTheory.GermRatio
theorem _root_.solution (h : IsGermN P xT act eT wPT pG PU F q σ' f) (m : ℕ) :
    ∃ z : Sp (Jet F (Fin n × Fin d) m) ⟶ (UnifPre.GF (R := V) (G := G') F).left,
      z ≫ (CartesianMonoidalCategory.fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left =
        spMap (algebraMap F (Jet F (Fin n × Fin d) m)) ∧
      (∀ i, z ≫ UnifPre.gFK (R := V) (G := G') F ≫ (pG.pr i).left = jptN xT F n m i) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp (Jet F (Fin n × Fin d) m)) (y : Z) (J J'), Good P.U.LG.L y J → Good U'.LG.L y J' →
        (om (pr := fun i => (pG.pr i).left) PU.wL y J J' ((r ≫ z) ≫ UnifPre.gFK (R := V) (G := G') F) ^ q).val *
          sval σ' (r ≫ z) y J' =
          cst r y (psJet m f) * (∏ i, val (genCast (congrArg RigLB.L P.bundle).symm _ _
            (eLG t (𝟙 (Sp V)) d xT act eT wPT m)) (r ≫ jcN V F d n m i) y J ^ q).val := by
  obtain ⟨z, τ, b, h₀, h₁, h₂, h₃, h₄⟩ := h m
  refine ⟨z, h₀, h₁, fun Z r y J J' hJ hJ' => ?_⟩
  have e₁ := mapsAt_val (pr := fun i => (pG.pr i).left) PU.wL _ _ τ b h₂ r y hJ hJ'
  have e₂ := (val_corr hJ ((corr_genCast _ _ _).1 h₃) r).trans (val_cast_prod_along t _ _ _ _ _ q _ r y J hJ)
  rw [clause_along _ z _ σ' _ τ h₄ r y J' hJ', mul_left_comm, e₂.symm.trans e₁, Category.assoc, zpow_natCast,
    Units.val_mul]
  rfl
end GlobalTheory.GermRatio
