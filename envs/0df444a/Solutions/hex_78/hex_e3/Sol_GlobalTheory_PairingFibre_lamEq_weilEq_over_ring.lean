-- Prove2me | solution 1 for GlobalTheory.PairingFibre.lamEq_weilEq_over_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:18.781588+00:00
-- url     : https://prove2.me/submissions/8ffb8c0b-b61a-4dab-9c4a-97697c51ea2d

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_0e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LineBundleIsoDescendsFieldToDedekindDomainStatement
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LambdaBundleIsoOfWeilPairingCompatible
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairingsStatement
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_c0.hex_be.Thm_GlobalTheory_PairingFibre_cube_pull
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_PairingFibre_exists_gen_cube_one
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_PairingFibre_cube_zero
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PairingFibre_weilEq_iff
import Theorems.hex_e2.hex_29.Thm_GlobalTheory_CM_lamEq_of_weilEq
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_fb.hex_7c.Thm_GlobalTheory_IsoDescent_lbIso_of_gens
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_96.hex_f1.Thm_GlobalTheory_PowPrimitive_lbIso_linComb
import Theorems.hex_47.hex_33.Thm_GlobalTheory_T_lineBundleIso_descends_field_to_dedekindDomain
import Theorems.hex_35.hex_f8.Thm_GlobalTheory_T_weil_pairing_eq_of_isomorphic_cube_pairings
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.PairingFibre
variable {S S' : Scheme.{0}} {s : S' ⟶ S}
namespace GlobalTheory.PairingFibre
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] (X Y A B : Out.PolAV (Sp R)) (f₁ : X.A ⟶ A.A) (f₂ : Y.A ⟶ A.A) (g₁ : X.A ⟶ B.A) (g₂ : Y.A ⟶ B.A), IsMonHom f₁ → IsMonHom f₂ → IsMonHom g₁ → IsMonHom g₂ → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (β : R →+* k),
    (LamEq A.L f₁ f₂ B.L g₁ g₂ → WeilEq A.L f₁ f₂ B.L g₁ g₂ (spMap β)) ∧ (IsDedekindDomain R → Function.Injective β → WeilEq A.L f₁ f₂ B.L g₁ g₂ (spMap β) → LamEq A.L f₁ f₂ B.L g₁ g₂) := by
  intro laws R _ X Y A B f₁ f₂ g₁ g₂ _ _ _ _ k _ _ _ β
  have bc : ∀ P : Out.PolAV (Sp R), ∃ (P' : Out.PolAV (Sp k)) (φ : P'.A.left ⟶ P.A.left),
      IsGrpPullback P'.A P.A (spMap β) φ ∧ LBIso P'.L (P.L.pull φ) := fun P => by
    obtain ⟨P', φ, hφ, -, hm, t, ht⟩ := laws.polBaseChange _ _ (spMap β) P
    refine ⟨P', φ, ⟨hφ, fun T x y x₀ y₀ hx hy => ?_⟩, LBIso.symm ⟨t, ht⟩⟩
    rw [(Over.OverMorphism.ext hx : x₀ = Out.toBase hφ.w x), (Over.OverMorphism.ext hy : y₀ = Out.toBase hφ.w y), ← hm]
    rfl
  obtain ⟨X', x, hX, -⟩ := bc X
  obtain ⟨Y', y, hY, -⟩ := bc Y
  obtain ⟨A', a, hA, wL⟩ := bc A
  obtain ⟨B', b, hB, wM⟩ := bc B
  have := A.isAb.comm
  have := B.isAb.comm
  have := A'.isAb.comm
  have := B'.isAb.comm
  obtain ⟨f₁', m₁, e₁⟩ := exists_hom hX hA f₁
  obtain ⟨f₂', m₂, e₂⟩ := exists_hom hY hA f₂
  obtain ⟨g₁', m₃, e₃⟩ := exists_hom hX hB g₁
  obtain ⟨g₂', m₄, e₄⟩ := exists_hom hY hB g₂
  have W := weilEq_iff hX hY hA hB A.isLB B.isLB A'.isLB B'.isLB wL wM e₁ e₂ e₃ e₄ (𝟙 (Sp k))
  rw [Category.id_comp] at W
  let π : Over.mk ((X'.A ⊗ Y'.A).hom ≫ spMap β) ⟶ X.A ⊗ Y.A :=
    lift (Geo.Tor.pushPt hX.1.w (fst X'.A Y'.A)) (Geo.Tor.pushPt hY.1.w (snd X'.A Y'.A))
  have π₁ : π.left ≫ (fst X.A Y.A).left = (fst X'.A Y'.A).left ≫ x := by
    rw [← Over.comp_left, lift_fst]; rfl
  have π₂ : π.left ≫ (snd X.A Y.A).left = (snd X'.A Y'.A).left ≫ y := by
    rw [← Over.comp_left, lift_snd]; rfl
  have hN : (cubeLB A.A ![fst X.A Y.A ≫ f₁, snd X.A Y.A ≫ f₂] A.L).IsLB := DVR.linComb_isLB _ A.isLB _ _
  have hN' : (cubeLB B.A ![fst X.A Y.A ≫ g₁, snd X.A Y.A ≫ g₂] B.L).IsLB := DVR.linComb_isLB _ B.isLB _ _
  have hP : (cubeLB A'.A ![fst X'.A Y'.A ≫ f₁', snd X'.A Y'.A ≫ f₂'] A'.L).IsLB := DVR.linComb_isLB _ A'.isLB _ _
  have hP' : (cubeLB B'.A ![fst X'.A Y'.A ≫ g₁', snd X'.A Y'.A ≫ g₂'] B'.L).IsLB := DVR.linComb_isLB _ B'.isLB _ _
  have cA := cube_pull hA A.isLB A'.isLB wL (T' := X'.A ⊗ Y'.A) π.left (Over.w π)
    ![fst X'.A Y'.A ≫ f₁', snd X'.A Y'.A ≫ f₂'] ![fst X.A Y.A ≫ f₁, snd X.A Y.A ≫ f₂] fun i => by
      fin_cases i
      · show (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
        rw [Category.assoc, e₁, reassoc_of% π₁]
      · show (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
        rw [Category.assoc, e₂, reassoc_of% π₂]
  have cB := cube_pull hB B.isLB B'.isLB wM (T' := X'.A ⊗ Y'.A) π.left (Over.w π)
    ![fst X'.A Y'.A ≫ g₁', snd X'.A Y'.A ≫ g₂'] ![fst X.A Y.A ≫ g₁, snd X.A Y.A ≫ g₂] fun i => by
      fin_cases i
      · show (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
        rw [Category.assoc, e₃, reassoc_of% π₁]
      · show (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
        rw [Category.assoc, e₄, reassoc_of% π₂]
  refine ⟨fun H => W.1 (T.weil_pairing_eq_of_isomorphic_cube_pairings laws k X' Y' A' B' _ _ _ _ m₁ m₂ m₃ m₄ ?_), fun hR hβ H => ?_⟩
  · exact cA.trans hP (Geo.Tor.pull_isLB hN _) hP' (LBIso.trans (Geo.Tor.pull_isLB hN _) (Geo.Tor.pull_isLB hN' _) hP'
      (PowPrimitive.lbIso_linComb H _ _) cB.symm)
  · have H' := GlobalTheory.CM.lamEq_of_weilEq laws k X' Y' A' B' _ _ _ _ m₁ m₂ m₃ m₄ (W.2 H)
    have H'' := cA.symm.trans (Geo.Tor.pull_isLB hN _) hP (Geo.Tor.pull_isLB hN' _) (LBIso.trans hP hP' (Geo.Tor.pull_isLB hN' _) H' cB)
    let F := pullback.fst (X.A ⊗ Y.A).hom (spMap β)
    let p := pullback.snd (X.A ⊗ Y.A).hom (spMap β)
    have wF : F ≫ (X.A ⊗ Y.A).hom = p ≫ spMap β := pullback.condition
    let u : Over.mk p ⟶ X'.A := Over.homMk (hX.1.lift (F ≫ (fst X.A Y.A).left) p
      (by rw [Category.assoc, Over.w, wF])) (hX.1.lift_snd _ _ _)
    let v : Over.mk p ⟶ Y'.A := Over.homMk (hY.1.lift (F ≫ (snd X.A Y.A).left) p
      (by rw [Category.assoc, Over.w, wF])) (hY.1.lift_snd _ _ _)
    have hu : u.left ≫ x = F ≫ (fst X.A Y.A).left := hX.1.lift_fst _ _ _
    have hv : v.left ≫ y = F ≫ (snd X.A Y.A).left := hY.1.lift_fst _ _ _
    have hr : F = (lift u v).left ≫ π.left := by
      refine pullback.hom_ext (f := X.A.hom) (g := Y.A.hom) ?_ ?_
      · show F ≫ (fst X.A Y.A).left = (_ ≫ _) ≫ (fst X.A Y.A).left
        rw [Category.assoc, π₁, ← Category.assoc, ← Over.comp_left, lift_fst, hu]
      · show F ≫ (snd X.A Y.A).left = (_ ≫ _) ≫ (snd X.A Y.A).left
        rw [Category.assoc, π₂, ← Category.assoc, ← Over.comp_left, lift_snd, hv]
    refine T.lineBundleIso_descends_field_to_dedekindDomain R k β hβ (X.A ⊗ Y.A) (AbelianSchemeGerms.isAbelianScheme_tensor _ _ X.isAb Y.isAb) _ F p
      (IsPullback.of_hasPullback _ _) _ _ hN hN' ?_
      (LBIso.chartPull (Geo.Tor.chartPullSame _ _ _ _ (lift u v).left fun _ => hr)
        (Geo.Tor.chartPullSame _ _ _ _ (lift u v).left fun _ => hr) H'')
    obtain ⟨t, ht⟩ := exists_gen_cube_one A.isLB (𝟙_ _)
    obtain ⟨t', ht'⟩ := exists_gen_cube_one B.isLB (𝟙_ _)
    exact (cube_zero A.isLB f₁ f₂).symm.trans (Geo.Tor.pull_isLB hN _) (DVR.linComb_isLB _ A.isLB _ _) (Geo.Tor.pull_isLB hN' _)
      (LBIso.trans (DVR.linComb_isLB _ A.isLB _ _) (DVR.linComb_isLB _ B.isLB _ _) (Geo.Tor.pull_isLB hN' _)
        (IsoDescent.lbIso_of_gens A.isLB B.isLB _ _ _ _ t ht t' ht') (cube_zero B.isLB g₁ g₂))
end GlobalTheory.PairingFibre
