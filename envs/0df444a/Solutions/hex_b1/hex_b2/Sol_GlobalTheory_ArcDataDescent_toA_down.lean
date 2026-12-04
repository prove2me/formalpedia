-- Prove2me | solution 1 for GlobalTheory.ArcDataDescent.toA_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:39:12.080151+00:00
-- url     : https://prove2.me/submissions/416e7171-aa59-4335-8baa-3be2547b1c38

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_85.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWitOfPull
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Theorems.hex_b1.hex_64.Thm_GlobalTheory_ArcDataDescent_exists_genericPt
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_ArcDataDescent_jFK_comm
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_4a.hex_b0.Thm_GlobalTheory_qkToAk_of_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcDataDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b}
  {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {I : Ideal R} {I' : Ideal V} {f : O' →+* R} {u : R}
  {χ : Sp R ⟶ Y.X} {t : SAB H (Sp R)} {g : R →+* V}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ArcDataDescent
theorem _root_.solution (hL : Laws) (hR : AdmBase R I) (hV : AdmBase V I') (m : SABMap t Y.t χ) (P : PELUnif I t)
    (W : ArcWit Y a I' (g.comp f) (g u) (spMap g ≫ χ)) (hD : IsPullDeg g P.D.toPre W.P.D.toPre)
    (bc : W.t.G ≅ (Over.pullback (specOf g)).obj t.G) (mbc : IsMonHom bc.hom) (hPU : IsPullUnif g hD bc P.U W.P.U)
    (hm : W.m.φ = (bc.hom.left ≫ pullback.fst t.G.hom (specOf g)) ≫ m.φ)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing V) F]
    [Algebra (FractionRing O') F]
    (hF : ∀ r : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r) =
      algebraMap (FractionRing V) F (algebraMap V (FractionRing V) (g r))) (uF : F)
    (ha : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x)))
    (hu : uF = algebraMap (FractionRing R) F (algebraMap R _ u))
    (yF : Sp F ⟶ Xo.XF c) (hyF : yF ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ) (k : ℕ) (p₀ : QkPt a.D₀ (FractionRing O') k)
    (σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G)
    (hσ : (k = l.A ∧ ∃ v, HEq p₀ (a.etaA v) ∧ σ = Y.oF.etaA v) ∨
      (k = l.M ∧ ∃ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
        HEq p₀ (a.eta v) ∧ σ = Y.oF.eta v))
    (q₀ : QkPt a.D₀ F k) (q : QkPt P.D.toPre F k) (q' : QkPt W.P.D.toPre F k) (x : TFK (R := R) F ⟶ P.A.A)
    (e₁ : QkExt (algebraMap _ F) p₀ q₀) (h₁ : q'.y = hD.xe.symm q.y) (h₂ : IsPullGtF g hD F q.g q'.g)
    (e₂ : q'.y = W.e q₀.y) (e₃ : ∀ z, GenRel W.w (q'.g.s (W.e z)) (q₀.g.s z) (uF ^ (a.be q₀.y z / k)))
    (e₄ : x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) ≫ m.φ = yF ≫ σ.left ≫ Y.m.φ) : P.ToA F k q x := by
  have hj := jFK_comm hF
  have w₀ : (x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R)) ≫ t.G.hom =
      (jFK (R := V) F ≫ jK V) ≫ specOf g := by
    have w₁ : P.U.gen.inv.left ≫ pullback.snd t.G.hom (jK R) = P.A.A.hom := Over.w P.U.gen.inv
    have w₂ : x.left ≫ P.A.A.hom = jFK (R := R) F := Over.w x
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% w₁, reassoc_of% w₂, Category.assoc]
    exact hj.symm
  obtain ⟨x', hx'⟩ := exists_genericPt W.P (F := F) (pullback.lift _ _ w₀ ≫ bc.inv.left) (by
    rw [Category.assoc, Over.w bc.inv]; exact pullback.lift_snd _ _ _)
  have hb : bc.inv.left ≫ bc.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have hx : x'.left ≫ W.P.U.gen.inv.left ≫ pullback.fst W.t.G.hom (jK V) ≫ bc.hom.left ≫ pullback.fst t.G.hom (specOf g) =
      x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) := by
    rw [reassoc_of% hx', reassoc_of% hb]; exact pullback.lift_fst _ _ _
  have hk : 1 ≤ k := by
    rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact l.A_pos
    · exact le_trans (by norm_num) l.three_le
  refine qkToAk_of_baseChange hL.globalFns hL.secBaseChange R V I I' hR hV g P.D P.A t.G P.U W.t.G bc mbc W.P.A W.P.D hD
    W.P.U hPU F hF k hk q x q' x' h₁ h₂ hx ?_
  refine (W.spec.2.2.2.2.2 F uF (fun x => (ha x).trans (hF (f x))) (hu.trans (hF u))).2 yF ?_ k p₀ σ hσ q₀ q' x' e₁ e₂ e₃ ?_
  · rw [hyF, reassoc_of% hj]
  · rw [hm, ← e₄, Category.assoc, reassoc_of% hx]
end GlobalTheory.ArcDataDescent
