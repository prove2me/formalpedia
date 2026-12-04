-- Prove2me | solution 1 for GlobalTheory.FiniteLiftNu.finNu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:38:43.385765+00:00
-- url     : https://prove2.me/submissions/a93c4714-a7c1-47dd-8239-044eb4f9a5ee

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricLiftActsRootOfUnityOnExpansions
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
import Theorems.hex_7f.hex_9b.Thm_GlobalTheory_FiniteLiftNu_nuGe_famPull_iff
import Theorems.hex_d1.hex_f3.Thm_GlobalTheory_FiniteLiftNu_expandsG_extend
import Theorems.hex_7a.hex_83.Thm_GlobalTheory_FiniteLiftNu_exists_isos
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_FiniteLiftNu_agree_cast
import Theorems.hex_97.hex_ec.Thm_GlobalTheory_FiniteLiftNu_exists_agree
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_AbLaw_FromCube_kerPow
import Theorems.hex_74.hex_be.Thm_GlobalTheory_BoxExpansion_isoRel_of_val
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_1a.hex_07.Thm_GlobalTheory_SymActExpansion_exists_isos
import Theorems.hex_ec.hex_8c.Thm_GlobalTheory_SymActExpansion_isoCast_isGen
import Theorems.hex_61.hex_0a.Thm_GlobalTheory_SymLiftOdd_exists_symLift
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_TranslMove_exists_symLift
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_84.hex_ab.Thm_GlobalTheory_exists_valOver_of_isAlgebraic
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_expansion_bijective_over_fields
import Theorems.hex_b9.hex_53.Thm_GlobalTheory_nuGe_iff_of_isActOf_of_pow_eq_one
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FiniteLiftNu
open IsLocalRing ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
namespace GlobalTheory.FiniteLiftNu
theorem _root_.solution : PullbackSections.FinNuSt := by
  intro E _ _ _ H V _ _ _ _ _ t P hT ϖ hϖ Q hQ vK hK tK m w hw a k ha hk h hh b U ⟨s, x, tie, hx, hν⟩ _hbk hU hUa
  subst ha
  have hL : Laws := abelianSchemeLaws_all.1
  have hTW : TWStatement := (twisting_statements_of_laws hL twistBaseChange).1
  let F := AlgebraicClosure (FractionRing V)
  obtain ⟨v, hv⟩ := exists_valOver_of_isAlgebraic hϖ F
  have := P.U.gen_hom
  have := P.A.isAb.comm
  have gpG : IsGrpPullback P.A.A t.G (jK V) (P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK V)) := by
    have : IsMonHom P.U.gen.symm.hom := by show IsMonHom P.U.gen.inv; infer_instance
    exact ((isGrpPullback_of_iso P.U.gen.symm).comp (isGrpPullback_pullback t.G (jK V))).congr
      (Category.id_comp _) rfl
  obtain ⟨e, he, eφ⟩ := grpPullback_iso gpG m.cart
  have gp := isGrpPullback_of_iso e
  have i₁ : P.U.gen.inv.left ≫ P.U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have i₂ : P.U.gen.hom.left ≫ P.U.gen.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  have h' := tK.PP.isLB
  have hw' := SymActExpansion.isoCast_isGen (congrArg RigLB.L P.bundle).symm _ hw.1
  obtain ⟨W, ω, hW, hω, rel⟩ := exists_isos h' P.U.LG.isLB P.A.isLB hw' i₁ i₂ eφ P.U.ext
  have hio : PullbackSections.iotaK m ≫ pullback.fst t.G.hom (jK V) = m.φ := pullback.lift_fst _ _ _
  have : IsIso (PullbackSections.iotaK m) := inferInstanceAs (IsIso m.cart.1.isoPullback.hom)
  have : IsIso (snd (𝟙_ (Over (Sp (FractionRing V)))) tK.G).left := by
    have : IsIso (snd (𝟙_ (Over (Sp (FractionRing V)))) tK.G) := by rw [← leftUnitor_hom]; infer_instance
    exact inferInstanceAs (IsIso ((Over.forget _).map (snd (𝟙_ (Over (Sp (FractionRing V)))) tK.G)))
  have gio : (P.U.gen.hom.left ≫ e.hom.left) ≫ PullbackSections.iotaK m = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hio, Category.assoc, eφ, ← Category.assoc, i₂]
    · rw [Category.assoc, PullbackSections.iotaK, pullback.lift_snd, Category.assoc, Over.w, Over.w, Category.id_comp]
      rfl
  obtain ⟨s', tie'⟩ := exists_agree P.U.LG.isLB h' hw' k hio hh
  obtain ⟨x', hx', -⟩ := (P.U.expand k hk).1 s'
  refine ⟨s', x', (agree_cast P.bundle w k _ hh s').2 tie', hx', ?_⟩
  have tie₀ := (agree_cast P.bundle w k _ h s).1 tie
  have hb : (toUnit (TFK (R := V) F)).left ≫ b.left = (toUnit (TFK (R := V) F) ≫ b ≫ e.inv).left ≫ e.hom.left := by
    rw [← Over.comp_left, ← Over.comp_left, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨Ψ, h₁, h₂⟩ : ∃ Ψ : (TFK (R := V) F ⊗ P.A.A).left ⟶ (𝟙_ (Over (Sp (FractionRing V))) ⊗ tK.G).left,
      Ψ ≫ (fst _ tK.G).left = (fst _ P.A.A).left ≫ (toUnit (TFK (R := V) F)).left ∧
        Ψ ≫ (snd _ tK.G).left = (snd _ P.A.A).left ≫ e.hom.left :=
    ⟨(lift (fst _ P.A.A ≫ toUnit _) (snd _ P.A.A ≫ e.hom)).left, by rw [← Over.comp_left, lift_fst, Over.comp_left],
      by rw [← Over.comp_left, lift_snd, Over.comp_left]⟩
  have hθk := fun θ : ThetaGrp P.A.A P.A.L (k : ℤ) (TFK (R := V) F) => TranslMove.pt_pow_eq_one hL.kerPow P.A k rfl θ
  obtain ⟨θ, hθ, mv⟩ := TranslMove.exists_symLift gp h' P.A.isLB hω h₁ h₂ hθk hb hU
  obtain ⟨t₁, R₁⟩ : ∃ t₁ : LB.Sec (LPow P.A.A P.A.L (k : ℤ) (TFK (R := V) F)), TranslMove.SecRel ω Ψ h t₁ := by
    obtain ⟨s, hs⟩ := ConstFam.exists_secThrough (φ' := fun _ : Fin 1 => (snd (TFK (R := V) F) P.A.A).left)
      (φ := fun _ => (snd (𝟙_ (Over (Sp (FractionRing V)))) tK.G).left) (ε := fun _ => (k : ℤ)) hω h' P.A.isLB
      (fun _ => h₂.symm) h
    refine ⟨s, fun Z r z J J' hJ hJ' => (hs.sval (fun _ => h₂.symm) r hJ hJ').trans ?_⟩
    rw [Fin.prod_univ_one]
    rfl
  obtain ⟨t₂, act, R₂⟩ := mv _ _ _ hUa R₁
  have g₁ : (P.U.genF F).left ≫ (snd (TFK (R := V) F) P.A.A).left =
      (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj t.G)).left ≫ P.U.gen.hom.left := by
    rw [← Over.comp_left, lift_snd, Over.comp_left]
  have key : ∀ (s : P.U.SecK k) (h : LB.Sec (LPow tK.G tK.PP.L (k : ℤ) (𝟙_ (Over (Sp (FractionRing V))))))
      (t₁ : LB.Sec (LPow P.A.A P.A.L (k : ℤ) (TFK (R := V) F))),
      Agree (PtTie.isoCast (congrArg RigLB.L P.bundle).symm m.φ w) k (PullbackSections.iotaK m) h s →
      TranslMove.SecRel ω Ψ h t₁ → GeneratorPullback.IsoRelM P.A.L P.U.LG.L P.U.gen.hom.left (pullback.fst t.G.hom (jK V)) W
        (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj t.G)).left k
        (snd (TFK (R := V) F) P.A.A).left (P.U.genF F).left t₁
        (UnifPre.gFK (R := V) (G := t.G) F) (𝟙 _) (extendSec P.U.toUnifPre F k s) := by
    intro s h t₁ tie R
    refine BoxExpansion.isoRel_of_val P.A.isLB P.U.LG.isLB g₁ (Category.id_comp _) fun z JA JG hJA hJG => ?_
    obtain ⟨J', hJ'⟩ := TranslMove.exists_good_pt h' z
    refine (sval_pullOver _ _ _ _ hJG).trans ?_
    obtain ⟨n, hn⟩ : ∃ n, n = (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj t.G)).left := ⟨_, rfl⟩
    have c₁ : ((n ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ PullbackSections.iotaK m = n := by
      rw [Category.assoc n, Category.assoc n, gio, Category.comp_id]
    have c₂ : ((n ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ m.φ = n ≫ pullback.fst t.G.hom (jK V) := by
      rw [← hio, ← Category.assoc, c₁]
    have a₁ := tie _ ((n ≫ P.U.gen.hom.left) ≫ e.hom.left) ((P.U.genF F).left ≫ Ψ)
      (by rw [Category.assoc, h₂, ← Category.assoc, g₁, hn]) z JG J' hJG hJ'
    have a₂ := R _ (P.U.genF F).left z J' JA hJ' hJA
    have a₃ := rel _ n z (J' ((n ≫ P.U.gen.hom.left) ≫ e.hom.left))
      (JG (((n ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ m.φ)) (JA (n ≫ P.U.gen.hom.left))
      (hJ' ((n ≫ P.U.gen.hom.left) ≫ e.hom.left)) (hJG (((n ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ m.φ))
      (hJA (n ≫ P.U.gen.hom.left))
    rw [g₁, ← hn, TranslMove.wv, zpow_natCast] at a₂
    rw [c₁, Category.comp_id] at a₁
    rw [← hn, ← c₂, Category.id_comp, a₃, mul_pow, Units.val_mul, _root_.mul_assoc]
    exact a₁.trans (congrArg₂ (· * ·) (Units.val_pow_eq_pow_val _ _).symm a₂)
  exact (nuGe_famPull_iff hϖ hK hv hL.globalFns hk Q x' 0).1
    ((nuGe_iff_of_isActOf_of_pow_eq_one hL hTW V ϖ hϖ E H t P hT
      (expansion_bijective_over_fields hL.globalFns V _ P.D P.A t.G P.U) Q hQ F v hv k hk W hW θ k hk (hθk θ) (hθk θ)
      hθ.pow_eq t₁ t₂ _ _ ⟨_, key s h t₁ tie₀ R₁, expandsG_extend _ F hL.globalFns hx⟩
      ⟨_, key s' hh t₂ tie' R₂, expandsG_extend _ F hL.globalFns hx'⟩ act 0).1
      ((nuGe_famPull_iff hϖ hK hv hL.globalFns hk Q x 0).2 hν))
end GlobalTheory.FiniteLiftNu
