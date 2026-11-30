-- Prove2me | solution 1 for GlobalTheory.PhiBase.b_eq_of_phiRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:36.483773+00:00
-- url     : https://prove2.me/submissions/808894c4-a349-47f1-a8b7-281b21d52922

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOfIsGenTransl
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DegPreAbelianPartIsIntegralAndIsIntegrallyClosed
import Definitions.hex_da.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaPow
import Definitions.hex_33.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfStalks
import Definitions.hex_bc.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartEqOfThetaOperatorEq
import Theorems.hex_dd.hex_26.Thm_GlobalTheory_PhiBase_exists_pull_sec
import Theorems.hex_3a.hex_09.Thm_GlobalTheory_PhiBase_trPt_inv_comp
import Theorems.hex_77.hex_f4.Thm_GlobalTheory_PhiBase_prod_comp_fam_zero
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_FamFree_exists_fam_single
import Theorems.hex_34.hex_53.Thm_GlobalTheory_RootUnit_exists_gen_of_pow
import Theorems.hex_20.hex_18.Thm_GlobalTheory_ThetaPow_exists_theta_pow
import Theorems.hex_d3.hex_db.Thm_GlobalTheory_degPre_abelianPart_isIntegral_and_isIntegrallyClosed_stalk
import Theorems.hex_a1.hex_ce.Thm_GlobalTheory_eq_of_isGen_transl
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_5d.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_sval_zero_of
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiBase
namespace GlobalTheory.PhiBase
theorem _root_.solution : GlobalFnsSt → SecTwistSt → ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R), D.TauBimult → ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (n : ℕ), 1 ≤ n → ∀ (p p' : QkPt D F n) (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε n))) (w' : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p'.g.b) (DegPre.lineε n))), w.IsGen → w'.IsGen → (∀ s : Fam D F n, ∃ s' : Fam D F n, PhiRel D F n p w s s' ∧ PhiRel D F n p' w' s s') → p'.y = p.y → p.g.b = p'.g.b := by
  intro hG hT R _ _ D hB F _ _ n hn p p' w w' hw hw' H hy
  have hL := D.P.isLB
  obtain ⟨θ, σ, hθ, hσ⟩ := ThetaPow.exists_theta_pow hT R D F n hn
  obtain ⟨s, hs, -⟩ := FamFree.exists_fam_single hG hB hn 0 σ
  obtain ⟨s', h₁, h₂⟩ := H s
  have v₁ := (DVR.phiRel_iff hG p w hw s s').1 h₁ 0 p.y (zero_add _) _ (𝟙 _)
  have v₂ := (DVR.phiRel_iff hG p' w' hw' s s').1 h₂ 0 p.y ((zero_add _).trans hy) _ (𝟙 _)
  obtain ⟨⟨u, hu, hc⟩, hv⟩ := DVR.gen_phi hG p w hw 0
  obtain ⟨⟨u', hu', hc'⟩, hv'⟩ := DVR.gen_phi hG p' w' hw' 0
  obtain ⟨θ₁, hθ₁⟩ := exists_pull_sec hL (DegPre.prB D F).left (DegPre.trPt D F p.g.b).left
    (DegPre.trPt D F p.g.b ≫ DegPre.prB D F).left rfl θ
  obtain ⟨θ₂, hθ₂⟩ := exists_pull_sec hL (DegPre.prB D F).left (DegPre.trPt D F p'.g.b).left
    (DegPre.trPt D F p'.g.b ≫ DegPre.prB D F).left rfl θ
  obtain ⟨v, hvg, hvv⟩ := exists_gen hL (K' := Fin 2)
    (φ' := ![(DegPre.trPt D F p.g.b ≫ DegPre.prB D F).left, (DegPre.trPt D F p'.g.b ≫ DegPre.prB D F).left])
    (ε' := ![(n : ℤ), -(n : ℤ)]) (fun U _ h => by
      have a := prod_comp_fam_zero D F n (DegPre.trPt D F p.g.b) h
      have a' := prod_comp_fam_zero D F n (DegPre.trPt D F p'.g.b) h
      have c : ∏ i, h (DegPre.famφ D F (0 + p'.y) i) ^ DegPre.famε n i =
        ∏ i, h (DegPre.famφ D F (0 + p.y) i) ^ DegPre.famε n i := by rw [hy]
      refine Eq.trans (DVR.prod_sum₂ (K := Fin 4 ⊕ Fin 4) (K' := Fin 4 ⊕ Fin 4) (U := U) _
        (DVR.prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ c (DVR.prod_neg _ _ a'))
        (DVR.prod_neg _ _ (DVR.prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _
          (c := ∏ i, h (DegPre.famφ D F (0 + p.y) i) ^ DegPre.famε n i) rfl (DVR.prod_neg _ _ a)))) ?_
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_natCast]
      rw [mul_inv, inv_inv, _root_.mul_mul_mul_comm, mul_inv_cancel, _root_.one_mul, _root_.mul_comm])
    (LB.mulGen D.P.L _ _ _ _ u' (LB.invGen D.P.L _ _ u))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hu' (DVR.invGen_isGen _ _ _ _ hu))
  obtain ⟨hI, hN⟩ := degPre_abelianPart_isIntegral_and_isIntegrallyClosed_stalk R D F
  have hne : ∃ j, θ₂.f j ≠ 0 := by
    by_contra h0
    have h0' : ∀ j, θ₂.f j = 0 := fun j => by_contra fun hj => h0 ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hθ
    refine hj (sec_ext_val (L := D.P.L) (φ := fun _ : PUnit => (DegPre.prB D F).left) (ε := fun _ => 1) (s := θ)
      (s' := DVR.SecOps.secZero) hL (fun y J hJ => ?_) j)
    have e := hθ₂ _ (DegPre.trPt D F p'.g.b⁻¹).left y J hJ
    rw [← Over.comp_left, trPt_inv_comp, Over.id_left] at e
    rw [← e, DVR.UUA.sval_zero_of h0' _ y J (hJ.mem _ _),
      DVR.UUA.sval_zero_of (s := DVR.SecOps.secZero) (fun _ => rfl) _ y J (hJ.mem _ _)]
  obtain ⟨r, hr, -⟩ := RootUnit.exists_gen_of_pow _ _ hN D.P.L hL _ _ n hn θ₁ θ₂ v hvg hne (fun y J hJ => by
    have e₁ := v₁ y J hJ
    have e₂ := v₂ y J hJ
    rw [← hv u hu hc _ (𝟙 _) y J hJ, hs, hσ _ _ y J hJ] at e₁
    rw [← hv' u' hu' hc' _ (𝟙 _) y J hJ, hs, hσ _ _ y J hJ] at e₂
    have e := e₁.symm.trans e₂
    have f₁ := hθ₁ _ (𝟙 _) y J hJ
    have f₂ := hθ₂ _ (𝟙 _) y J hJ
    simp only [Category.id_comp, Over.id_left] at e f₁ f₂
    rw [← f₁, ← f₂] at e
    rw [hvv _ _ y J hJ, val_mul hJ, val_inv, Units.val_mul, mul_right_comm, _root_.mul_comm (Units.val _)]
    exact ((Units.eq_mul_inv_iff_mul_eq _).2 e))
  exact eq_of_isGen_transl R D F _ _ r hr
end GlobalTheory.PhiBase
