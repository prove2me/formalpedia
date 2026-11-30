-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.exists_theta_of_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:09:01.054248+00:00
-- url     : https://prove2.me/submissions/140e7935-63a1-44ff-bbc0-69703fc96d53

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_89.hex_b9.Thm_GlobalTheory_DescendedPrincipal_exists_gen_of_chart
import Theorems.hex_20.hex_8d.Thm_GlobalTheory_PrimCocycle_prod_lam
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution [IsCommMonObj A] {Q : LB A.left} (hQ : Q.IsLB)
    (t : LB.Gen (LB.LinComb Q (PrimCocycle.lamφ A) PrimCocycle.lamε)) (ht : t.IsGen) {T : Over S} (x : T ⟶ A)
    {i i₀ : Q.ι} (hx : ∀ p, x.left p ∈ Q.U i) (h₀ : ∀ p, (1 : T ⟶ A).left p ∈ Q.U i₀) :
    ∃ θ : ThetaGrp A Q 1 T, θ.pt = x ∧ ∀ (Z : Over S) (τ : Z ⟶ T) (z : Z.left) (J), Good Q z J →
      ∃ σ, ∀ a : Z ⟶ A, thetaVal θ τ a z J = (val₂ t z J (τ ≫ x) a)⁻¹ * σ := by
  obtain ⟨s, hs⟩ := exists_gen_of_chart (DVR.linComb_isLB Q hQ (K := Fin 2) ![x.left, (1 : T ⟶ A).left] ![-1, 1])
    ![i, i₀] (fun p => Set.mem_iInter.2 fun k => by fin_cases k; exacts [hx p, h₀ p])
  obtain ⟨u, hu, hv⟩ := exists_gen hQ (K' := Fin 2) (φ' := ![(snd T A).left, (translPt A x).left])
    (ε' := ![1, -1]) (fun U _ h => by
      refine (DVR.prod_sum₂ (K := ULift.{0} (Finset (Fin 2))) (K' := Fin 2) (U := U) _
        (DVR.prod_neg _ _ (PrimCocycle.prod_lam (fst T A ≫ x) (snd T A) h))
        (c' := h (fst T A ≫ x).left ^ (-1 : ℤ) * h (fst T A ≫ (1 : T ⟶ A)).left ^ (1 : ℤ))
        (Fin.prod_univ_two _)).trans ?_
      rw [Fin.prod_univ_two, MonObj.comp_one]
      show _ = h (snd T A).left ^ (1 : ℤ) * h ((fst T A ≫ x) * snd T A).left ^ (-1 : ℤ)
      simp only [zpow_neg, zpow_one]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
    (LB.mulGen Q _ _ _ _ (LB.invGen Q _ _ (LB.pullGen Q _ _ t (lift (fst T A ≫ x) (snd T A)).left))
      (LB.pullGen Q _ _ s (fst T A).left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ ht _))
      (DVR.pullGen_isGen _ _ _ _ hs _))
  refine ⟨⟨x, u, hu⟩, rfl, fun Z τ z J hJ => ⟨val s τ.left z J, fun a => ?_⟩⟩
  refine (hv _ (lift τ a).left z J hJ).trans ?_
  rw [val_mul hJ, val_inv, val_pull hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left, comp_lift, lift_fst_assoc,
    lift_snd, lift_fst]
  rfl
end GlobalTheory.DescendedPrincipal
