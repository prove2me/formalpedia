-- Prove2me | solution 1 for GlobalTheory.FormalAlgebraise.algebraisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:26:39.375583+00:00
-- url     : https://prove2.me/submissions/7ac67a5d-811a-46fe-a969-7fb5dd9b2547

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_38.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsVeryAmpleH1Zero
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_32.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleLiftSquareZeroThickeningStatement
import Definitions.hex_6b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsVeryAmplePowerStatement
import Definitions.hex_02.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompatibleSectionsThickeningsLocalRingStatement
import Definitions.hex_2c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLocaStatement
import Definitions.hex_d1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfSmoothThickeningsStatement
import Definitions.hex_75.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfThickenings
import Definitions.hex_9e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleOfAmpleOnClosedSubschemeLocalBaseStatement
import Definitions.hex_5d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompatibleLineBundlesFormalThickening
import Theorems.hex_23.hex_08.Thm_GlobalTheory_FormalAlgebraise_ker_factor_sq
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_8f.hex_78.Thm_GlobalTheory_AbLaw_isProper_of_isProjBy
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_80.hex_a7.Thm_GlobalTheory_Algebraise_lbIso_pw
import Theorems.hex_8a.hex_ba.Thm_GlobalTheory_Algebraise_pw_pull
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_9c.hex_c4.Thm_GlobalTheory_AmpleNear_pw_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_fb.hex_19.Thm_GlobalTheory_LBAlgLocal_exists_lineBundle_of_thickenings
import Theorems.hex_31.hex_7f.Thm_GlobalTheory_LBAlg_exists_lineBundle_of_thickenings
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d8.hex_ce.Thm_GlobalTheory_T_exists_compatible_sections_thickenings_localRing
import Theorems.hex_c6.hex_d4.Thm_GlobalTheory_T_exists_projective_algebraisation_formal_complete_local
import Theorems.hex_96.hex_ae.Thm_GlobalTheory_T_exists_very_ample_power
import Theorems.hex_32.hex_f8.Thm_GlobalTheory_T_relAmple_lift_squareZero_thickening
import Theorems.hex_d3.hex_36.Thm_GlobalTheory_T_relAmple_of_ample_on_closed_subscheme_localBase
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
import Theorems.hex_91.hex_af.Thm_P2M_GlobalTheory_T_smooth_of_smooth_thickenings__26791e452c1b
import Theorems.hex_0d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_idIsoL_isGen
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalAlgebraise
open GlobalTheory.AbLaw
namespace GlobalTheory.FormalAlgebraise
theorem _root_.solution : Laws → Laws2 → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≠ ⊤ → IsAdicComplete I R → IsAdicComplete (IsLocalRing.maximalIdeal R) R → ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left) (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e))), (∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) → (∀ e, Smooth (Y e).hom) → (∀ e, (N e).IsLB ∧ (v e).IsGen) → RelAmple (Y 0) (N 0) → ∃ (B : Over (Spec (CommRingCat.of R))) (M : LB B.left) (b : ∀ e, (Y e).left ⟶ B.left), GlobalTheory.AbLaw.IsProjBy B.hom ∧ Smooth B.hom ∧ M.IsLB ∧ RelAmple B M ∧ (∀ e, IsPullback (b e) (Y e).hom B.hom (thick R I e)) ∧ (∀ e, β e ≫ b (e + 1) = b e) ∧ ∀ e, LBIso (N e) (M.pull (b e)) := by
  intro _ _ R _ _ _ _ I hI hc _ Y β N v hβ hY hN hA
  have hfl : ∀ e, Flat (Y e).hom := fun e => by have := hY e; infer_instance
  have hamp : ∀ e, RelAmple (Y e) (N e) := by
    intro e
    induction e with
    | zero => exact hA
    | succ e ih =>
      have := hY (e + 1)
      exact GlobalTheory.T.relAmple_lift_squareZero_thickening _ _ _ (Ideal.Quotient.factor_surjective _) (ker_factor_sq I e) (Y (e + 1)) (Y e) (β e)
        (hβ e) inferInstance _ _ (hN _).1 (hN _).1 ⟨v e, (hN e).2⟩ ih
  have hproj : ∀ e, IsProjBy (Y e).hom := fun e => by
    obtain ⟨d, -, n, s, hs⟩ := (GlobalTheory.Unif.relAmple_iff_veryAmpleBy _ (Y e) (N e) (hN e).1).1 (hamp e)
    exact ⟨_, isLB_pw (hN e).1 _, n, s, hs⟩
  have hle : I ^ (0 + 1) ≤ IsLocalRing.maximalIdeal R := by
    rw [zero_add, pow_one]
    exact IsLocalRing.le_maximalIdeal hI
  let g₀ : R ⧸ I ^ (0 + 1) →+* IsLocalRing.ResidueField R := Ideal.Quotient.factor hle
  have hg₀ : Function.Surjective g₀ := Ideal.Quotient.factor_surjective hle
  have hpb := IsPullback.of_hasPullback (Y 0).hom (Spec.map (CommRingCat.ofHom g₀))
  obtain ⟨d, hd, h0, n, s₀, hs₀⟩ := GlobalTheory.T.exists_very_ample_power _ (Y 0) (N 0) (hN 0).1 hA _ g₀ _ _ _ hpb
  have hv : ∀ e, LBIso (AbLaw.pw (N e) d) ((AbLaw.pw (N (e + 1)) d).pull (β e)) := fun e => by
    rw [GlobalTheory.Algebraise.pw_pull]
    exact GlobalTheory.Algebraise.lbIso_pw ⟨v e, (hN e).2⟩ d
  choose v' hv' using hv
  have hN' : ∀ e, (AbLaw.pw (N e) d).IsLB ∧ (v' e).IsGen := fun e => ⟨isLB_pw (hN e).1 d, hv' e⟩
  have hL := LB.isLB_pull (hN' 0).1 (pullback.fst (Y 0).hom (Spec.map (CommRingCat.ofHom g₀)))
  choose s hs0 hs using fun j => GlobalTheory.T.exists_compatible_sections_thickenings_localRing R I hI Y β hβ hfl hproj
    (fun e => AbLaw.pw (N e) d) v' hN' _ g₀ hg₀ _ _ _ hpb _ _ hL (CubePf.idIsoL_isGen hL) h0 (s₀ j)
  have hva : VeryAmpleBy (Y 0).hom (AbLaw.pw (N 0) d) (fun j => s j 0) := by
    have : (fun j => s j 0) = s₀ := funext hs0
    rw [this]
    exact hs₀
  obtain ⟨B, H, s', b, w, hH, hB, hb, hbβ, -, -⟩ := GlobalTheory.T.exists_projective_algebraisation_formal_complete_local R I hI hc Y β hβ hfl
    (fun e => AbLaw.pw (N e) d) v' hN' n (fun e j => s j e) (fun e j => hs j e) hva
  have hP : IsProjBy B.hom := ⟨H, hH, n, s', hB⟩
  have hS : Smooth B.hom := GlobalTheory.T.smooth_of_smooth_thickenings' R I hI B (isProper_of_isProjBy R B.left B.hom hP) Y b hb hY
  have hF : Flat B.hom := inferInstance
  obtain ⟨M, hM, hNM⟩ := GlobalTheory.LBAlgLocal.exists_lineBundle_of_thickenings R I hI hc Y β hβ B b hP hF hb hbβ N v hN
  haveI : Nontrivial (R ⧸ I ^ (0 + 1)) := g₀.domain_nontrivial
  exact ⟨B, M, b, hP, hS, hM, GlobalTheory.T.relAmple_of_ample_on_closed_subscheme_localBase R B M hF hP hM _ _ Ideal.Quotient.mk_surjective (Y 0) (b 0) (hb 0)
    (N 0) (hN 0).1 (hNM 0) hA, hb, hbβ, hNM⟩
end GlobalTheory.FormalAlgebraise
