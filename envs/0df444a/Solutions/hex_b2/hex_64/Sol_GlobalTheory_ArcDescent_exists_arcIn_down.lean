-- Prove2me | solution 1 for GlobalTheory.ArcDescent.exists_arcIn_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:47:02.408483+00:00
-- url     : https://prove2.me/submissions/f9aef619-a778-444b-9ce2-fb5bdb19f35a

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalIffOfIsPullDegTauBimult
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PsiUnitOnNearOfTauCan
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_6e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiRelationDescendsFieldExtension
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_2b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibres
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDataDescendsPrincipalIdealSubring
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_ArcDescent_exists_oAct_down
import Theorems.hex_af.hex_10.Thm_GlobalTheory_ArcDescent_psiRelation_descends_field_to_subring
import Theorems.hex_b0.hex_2b.Thm_GlobalTheory_ArcDescent_geom_down
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_a3.hex_77.Thm_GlobalTheory_ArcCM_psiUnitOn_of_tauCan
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_f7.hex_9a.Thm_GlobalTheory_TauCanPull_tauCan_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_47.hex_d5.Thm_GlobalTheory_psiEven_tauBimult_of_isPullDeg_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
namespace GlobalTheory.ArcDescent
theorem _root_.solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (R R' : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] [Field R'] (f : R →+* R') (b : O →+* R) (b' : O →+* R') (a' : ArcIn Dw l β R' b') (D₀ : Out.DegPre R) (p : Out.IsPullDeg f D₀ a'.D₀) (n : ℕ), letI := H.starRing; ∀ oB : D₀.P.OAct (𝓞 E), Function.Injective f → b' = f.comp b → 0 < n → TauCan a'.D₀ n → (∀ x, (a'.oa.onB.act x).left ≫ prj p = prj p ≫ (oB.act x).left) → (∀ v, ∃ q, GlobalTheory.ArcPull.IsPullQk p q (a'.eta v)) → (∀ v, ∃ q, GlobalTheory.ArcPull.IsPullQk p q (a'.etaA v)) → ∃ (a : ArcIn Dw l β R b) (p' : Out.IsPullDeg f a.D₀ a'.D₀), a.D₀ = D₀ ∧ HEq p' p ∧ InBC f a a' p' ∧ TauCan a.D₀ n := by
  intro hK E _ _ _ H Dw l c O _ β R R' _ _ _ _ _ _ f b b' a' D₀ p n oB hφ hb hn hτ ho h₁ h₂
  subst hb
  let _ := H.starRing
  have hG := hK.laws.globalFns
  let _ : Module (𝓞 E) D₀.X := p.xe.symm.module (𝓞 E)
  have hx : ∀ (a : 𝓞 E) y, p.xe (a • y) = a • p.xe y := fun a y => by
    show _ = p.xe (a • p.xe.symm (p.xe y))
    rw [AddEquiv.symm_apply_apply]
  have hx' : ∀ (a : 𝓞 E) y, p.xe.symm (a • y) = a • p.xe.symm y := fun a y => p.xe.symm_apply_apply _
  obtain ⟨oa, rfl⟩ := exists_oAct_down p hG hφ oB a'.oa hx ho
  obtain ⟨he, hB⟩ := psiEven_tauBimult_of_isPullDeg_injective hG R R' f hφ D₀ a'.D₀ p
  have he := he a'.even
  have hB := hB a'.bimult
  have hτ₀ := (TauCanPull.tauCan_iff p hφ n).2 hτ
  choose eta h₁ using h₁
  choose etaA h₂ using h₂
  refine ⟨{
      D₀ := D₀
      oa := oa
      nontriv := have := a'.nontriv; p.xe.symm.toEquiv.nontrivial
      even := he
      bimult := hB
      gen := psiUnitOn_of_tauCan hK R D₀ n hn he hB hτ₀
      w0 := psiRelation_descends_field_to_subring p hG hφ oa a'.oa hx ho _ a'.w0
      be := a'.be.comp p.xe.symm.toAddMonoidHom.toIntLinearMap p.xe.symm.toAddMonoidHom.toIntLinearMap
      be_symm := fun y z => a'.be_symm (p.xe.symm y) (p.xe.symm z)
      be_pos := fun y hy => a'.be_pos (p.xe.symm y) (p.xe.symm.map_ne_zero_iff.2 hy)
      be_adj := fun x y z => by
        show a'.be (p.xe.symm (x • y)) (p.xe.symm z) = a'.be (p.xe.symm y) (p.xe.symm (H.bar x • z))
        rw [hx', hx', a'.be_adj]
      be_dvd := fun y z => a'.be_dvd (p.xe.symm y) (p.xe.symm z)
      eta := eta
      etaA := etaA
      geom := fun F _ _ _ r z hr hz f₀ hf₀ => geom_down hK.laws hφ a' p oa hB hx ho eta etaA h₁ h₂ F r z hr hz f₀ hf₀ },
    p, rfl, HEq.rfl, ⟨rfl, hx, fun y z => ?_, ho, h₁, h₂⟩, hτ₀⟩
  show _ = a'.be (p.xe.symm (p.xe y)) (p.xe.symm (p.xe z))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
end GlobalTheory.ArcDescent
