-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtLink.lift_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:30:52.575382+00:00
-- url     : https://prove2.me/submissions/3f0b123c-63d5-4f4d-bfff-08fd51bb40b1

import Mathlib
import Definitions.hex_89.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilOpenChart
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_51.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkLoc
import Theorems.hex_65.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_dual_comp
import Theorems.hex_12.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_HTChart_snd_epsMul
import Theorems.hex_2d.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_comp
import Theorems.hex_f3.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_congr
import Theorems.hex_ab.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_valAt_res
import Theorems.hex_df.hex_1a.Thm_GlobalTheory_T_section_extends_from_stalk_pullback
import Theorems.hex_b4.hex_71.Thm_GlobalTheory_T_torsion_lift_is_closed_immersion
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_d3.hex_6e.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_comp
import Theorems.hex_9f.hex_81.Thm_PositivityTheory_HtPt_Htat_Pull_valAt_congr
import Theorems.hex_b6.hex_8b.Thm_PositivityTheory_HtPt_Htat_QuotientDualMap_snd_epsMul
import Theorems.hex_aa.hex_a0.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_comp
import Theorems.hex_d3.hex_8b.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_congr
import Theorems.hex_b2.hex_65.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_valAt_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.BT hiding genPt
open GlobalTheory.CompanionTheory.Ar.HTTie
open GlobalTheory.CompanionTheory.Ar.HTChart (dual_comp snd_epsMul)
namespace GlobalTheory.CompanionTheory.HtLink
theorem _root_.solution {X : Scheme.{0}} (G : Over X) [GrpObj G] [IsSeparated G.hom] {R : Type} [CommRing R] [IsDomain R]
    {T : Type} [CommGroup T] (Γ : QFGroup R T) (x : Spec (CommRingCat.of R) ⟶ X) (N : ℕ) (i : Γ.G.left ⟶ G.left)
    (h : Γ.IsTorsionAlong G x N i) (q : X) (a : Spec (X.presheaf.stalk q) ⟶ Spec (CommRingCat.of R))
    (ha : a ≫ x = X.fromSpecStalk q) (s : Γ(Γ.G.left, ⊤)) :
    ∃ (W : G.left.Opens) (f : Γ(G.left, W)), (η[G]).left q ∈ W ∧
      ∀ {B : Type} [CommRing B] (y : Spec (CommRingCat.of B) ⟶ Γ.G.left)
        (b : Spec (CommRingCat.of B) ⟶ Spec (X.presheaf.stalk q)), y ≫ Γ.G.hom = b ≫ a →
        ∀ hy : ⊤ ≤ (y ≫ i) ⁻¹ᵁ W, valAt (y ≫ i) W hy f = valAt y ⊤ le_top s := by
  haveI := GlobalTheory.T.torsion_lift_is_closed_immersion G R T Γ x N i h
  let c : pullback Γ.G.hom a ⟶ pullback G.hom (X.fromSpecStalk q) :=
    pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by
      rw [Category.assoc, h.isOver, ← ha, pullback.condition_assoc])
  let m : pullback G.hom (X.fromSpecStalk q) ⟶ pullback G.hom x :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a) (by rw [Category.assoc, ha, pullback.condition])
  have p1 : IsPullback m (pullback.snd _ _) (pullback.snd G.hom x) a :=
    IsPullback.of_right (h₁₂ := pullback.fst G.hom x) (v₁₃ := G.hom) (h₂₂ := x)
      (by rw [pullback.lift_fst, ha]; exact IsPullback.of_hasPullback _ _) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
  have p2 : IsPullback c (pullback.fst Γ.G.hom a) m (pullback.lift i Γ.G.hom h.isOver) :=
    IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := a) (h₂₂ := pullback.snd G.hom x)
      (by rw [pullback.lift_snd, pullback.lift_snd]; exact (IsPullback.of_hasPullback _ _).flip)
      (by
        apply pullback.hom_ext <;>
          simp only [c, m, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc,
            pullback.condition]) p1.flip
  haveI : IsClosedImmersion c := MorphismProperty.of_isPullback p2.flip ‹_›
  have hover : G.hom ((η[G]).left q) = q := by
    have e : ((η[G]).left ≫ G.hom) q = q := by
      rw [Over.w]
      rfl
    exact e
  obtain ⟨W, f, hW, hf⟩ := GlobalTheory.T.section_extends_from_stalk_pullback G.hom q _ hover c (((pullback.fst Γ.G.hom a).app ⊤).hom s)
  refine ⟨W, f, hW, fun {B} _ y b hy hyW => ?_⟩
  let y' : Spec (CommRingCat.of B) ⟶ pullback Γ.G.hom a := pullback.lift y b hy
  have e1 : y ≫ i = y' ≫ c ≫ pullback.fst _ _ := by
    simp only [y', c, pullback.lift_fst, pullback.lift_fst_assoc]
  have e2 : y = y' ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  refine (valAt_congr e1 W hyW (e1 ▸ hyW) f).trans ((valAt_comp _ _ _ _ _).trans ?_)
  refine Eq.trans ?_ ((valAt_congr e2 ⊤ le_top le_top s).trans (valAt_comp _ _ _ _ _)).symm
  refine (congrArg (valAt y' _ _) hf).trans ?_
  exact valAt_res y' _ ⊤ le_top _ le_top _
end GlobalTheory.CompanionTheory.HtLink
