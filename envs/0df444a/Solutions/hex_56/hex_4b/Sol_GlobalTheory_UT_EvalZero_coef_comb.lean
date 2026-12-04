-- Prove2me | solution 1 for GlobalTheory.UT.EvalZero.coef_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:50:17.356154+00:00
-- url     : https://prove2.me/submissions/4ba42b04-cd6d-4b05-b051-4debeb41d681

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Theorems.hex_f1.hex_16.Thm_GlobalTheory_UT_EvalZero_cst_base
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_BoxExpansion_secLin_val
import Theorems.hex_4f.hex_39.Thm_GlobalTheory_UT_CoefBasic_coef_eq
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_b5.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_prB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.EvalZero
open GlobalTheory.UT.CoefBasic GlobalTheory.ExpansionValueZero GlobalTheory.BoxExpansion
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UT.EvalZero
theorem _root_.solution {D : DegPre R} {k n : ℕ} (s : Fam D F k) (c : Fin n → F) (f : Fin n → ∀ α : D.X, D.SecB k α) (α : D.X)
    (hs : GeneratorPullback.SecLin D.P.L (DegPre.famφ D F α) (DegPre.famε k) (s.s α)
        (D.famφB α) (DegPre.famε k) (fun i => f i α) (DegPre.prB D F).left
        (fun i => scal (fst (TF (R := R) F) D.P.A).left (c i)))
    (a : Fin n → R) (ha : ∀ i (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (J), Good D.P.L z J →
      sval (f i α) (r ≫ eSec D.P.A) z J = Geo.Tor.cst r z (a i) * (val (L := D.P.L) D.rig r z J ^ k).val)
    (g : GtPtF D F) (w : Frm D F k g.b) (hg : g.IsZero) (hw : FrmOne w) :
    coef s g w α = ∑ i, c i * algebraMap (FractionRing R) F (algebraMap R _ (a i)) := by
  obtain ⟨hb, hv⟩ := (isZero_iff g).1 hg
  refine coef_eq fun z J hJ => ?_
  have e₁ : lift (𝟙 (TF (R := R) F)) g.b = lift (𝟙 (TF (R := R) F)) 1 := by rw [hb]
  have e₂ : (lift (𝟙 (TF (R := R) F)) (1 : _ ⟶ D.P.A)).left ≫ (DegPre.prB D F).left =
      (jFK (R := R) F ≫ jK R) ≫ eSec D.P.A := GC.zF_prB D F
  have e₃ : (lift (𝟙 (TF (R := R) F)) (1 : _ ⟶ D.P.A)).left ≫ (fst (TF (R := R) F) D.P.A).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_fst]; rfl
  rw [hw.2 z J hJ, hv α z J hJ, e₁, secLin_val hs _ z hJ, e₂, Units.val_one, _root_.mul_one, _root_.mul_one, cst_eq,
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have b : gs (lift (𝟙 (TF (R := R) F)) (1 : _ ⟶ D.P.A)).left z ⊤ (scal (fst (TF (R := R) F) D.P.A).left (c i)) =
      cstH z (c i) := ((gs_pull _ _ z ⊤ trivial _).trans (by rw [e₃]; rfl)).trans (cst_eq z _)
  rw [b, map_mul, _root_.mul_assoc, ← cst_base]
  exact congrArg _ (ha i _ _ z J hJ).symm
end GlobalTheory.UT.EvalZero
