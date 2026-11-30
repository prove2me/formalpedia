-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.pullGen_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:14:33.33803+00:00
-- url     : https://prove2.me/submissions/68a42fb8-2064-45b1-ab24-3b5dae2bede5

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_d8.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_pullGenB
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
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
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F]
    {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] (oa : D.toPre.OAct O) (w0 : O) (hw : TraceFormTwistIso D.toPre oa w0)
    (a : O) (N : ℕ) (hN : 1 ≤ N) (haa : star a * a = (N : O)) (k : ℕ) (χ : D.toPre.X)
    (u : LB.Gen (LB.LinComb D.toPre.P.L (pullφ D F oa a χ) (pullε k N))) (hu : u.IsGen)
    (hc : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (DegPre.zF D.toPre F).left)
      (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N - 1))) (jFK (R := V) F))) :
    ∃ (m : ℕ) (ψ : Fin m → (D.toPre.P.A.left ⟶ D.toPre.P.A.left)) (δ : Fin m → ℤ)
      (eB : LB.Gen (LB.LinComb D.toPre.P.L ψ δ)), eB.IsGen ∧
      FormEq (Sum.elim (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i) ψ)
        (Sum.elim (DegPre.famε k) δ) (D.toPre.famφB (star a • χ)) (DegPre.famε (k * N)) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D.toPre F).left) (z : Z) (J), Good D.toPre.P.L z J →
        val u r z J = val eB (r ≫ (DegPre.prB D.toPre F).left) z J := by
  obtain ⟨e, he, ve⟩ := exists_pullGenB hG oa w0 hw a N hN haa k χ
  refine ⟨8, _, _, e, he, fun U _ h => ?_, fun Z r y J hJ => ?_⟩
  · rw [Fintype.prod_sum_type, Fin.prod_univ_eight, Fin.prod_univ_four, Fin.prod_univ_four]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow, Sum.elim_inl, Sum.elim_inr, DegPre.famε, Matrix.cons_val]
    module
  · have z₁ : DegPre.zF D.toPre F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
    have z₂ : DegPre.zF D.toPre F ≫ DegPre.prB D.toPre F = 1 := lift_snd _ _
    have fb : ∀ α i, (DegPre.prB D.toPre F).left ≫ D.toPre.famφB α i = DegPre.famφ D.toPre F α i := fun α i => by
      fin_cases i
      · exact Category.comp_id _
      · exact congrArg (fun q => q.left) ((MonObj.comp_mul (DegPre.prB D.toPre F) (𝟙 _) (cP D.toPre _ α)).trans
          (congrArg₂ (· * ·) (Category.comp_id _) (comp_cP D.toPre _ α)))
      · exact congrArg (fun q => q.left) (comp_cP D.toPre (DegPre.prB D.toPre F) α)
      · exact congrArg (fun q : DegPre.BF D.toPre F ⟶ D.toPre.P.A => q.left)
          (MonObj.comp_one (M := D.toPre.P.A) (DegPre.prB D.toPre F))
    have fa : ∀ i, (DegPre.prB D.toPre F).left ≫ (oa.onB.act a).left ≫ D.toPre.famφB χ i =
        (aF D F oa a).left ≫ DegPre.famφ D.toPre F χ i := fun i => by
      have : (aF D F oa a).left ≫ (DegPre.prB D.toPre F).left = (DegPre.prB D.toPre F).left ≫ (oa.onB.act a).left :=
        congrArg (fun q => q.left) (lift_snd (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
      rw [← fb, ← Category.assoc, ← this, Category.assoc]
    have key := gen_unique' D.toPre.P.isLB (fun U _ h => by
        rw [pullφ, pullε, Fintype.prod_sum_type, Fin.prod_univ_eight, Fin.prod_univ_four, Fin.prod_univ_four]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, fb, fa, DegPre.famε, neg_neg, _root_.mul_assoc])
      (fst (TF (R := V) F) D.toPre.P.A).left (DegPre.zF D.toPre F).left (congrArg (fun q => q.left) z₁)
      (surj_appTop D.toPre F hG) hu (pullGen_isGen _ _ _ _ he (DegPre.prB D.toPre F).left) (fun y I hI => by
        have a := val_corr hI hc (𝟙 _)
        rw [val_pull hI, Category.id_comp] at a
        rw [a, val_pull hI, val_pull hI, ← Over.comp_left, z₂, ve _ y I hI, Category.id_comp]
        exact (val_pow _ _ _ _ _).trans (congrArg (· ^ (k * (N - 1))) (val_pull hI _ _ _))) _ r y J hJ
    rw [key, val_pull hJ]
end ReciprocityTheory.ChartRestriction.G.DVR
