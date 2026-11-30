-- Prove2me | solution 1 for PositivityTheory.Xgf.lie_model_with_cm_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:35:26.115291+00:00
-- url     : https://prove2.me/submissions/4cd3fcea-9617-40a6-9da1-1030229dcec9

import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Definitions.hex_0a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin
import Theorems.hex_96.hex_9a.Thm_PositivityTheory_Xgf_TwoTangentVectors_epsPart_mul
import Theorems.hex_6d.hex_f6.Thm_PositivityTheory_Xgf_TwoTangentVectors_top_le_of_fst
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_ne
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_81.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_comp_hom
import Theorems.hex_cc.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_comp_lin
import Theorems.hex_8c.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_smul
import Theorems.hex_05.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_unique
import Theorems.hex_cb.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_tyD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
open TwoTangentVectors
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (P : (FU.Di i).La →+ (Fin g → ℂ)), IsPeriod (FU.Di i) ty P → ∃ (M : LieModel Xo.univ.t.G (FU.u i P) (Fin g → ℂ)) (ρ : 𝓞 E →+* Module.End ℂ (Fin g → ℂ)), M.IsActOf Xo.univ.t.act.act ρ ∧ (∀ a w, ρ a w = fun k => ty k (a : E) * w k) ∧ (∀ w, IsDerivAt0 (fun z => (FU.ex i P z).left) w (M.pt w).left) ∧ ∀ τ w, HT.eigProj ρ τ w = tyPart ty τ w := by
  intro E _ _ _ H D l Xo c g ty FU i P hP
  classical
  have hd := FU.ex_diff i P hP
  have ex0 : FU.ex i P 0 = 1 := by
    have := FU.ex_add i P hP 0 0
    rw [add_zero] at this
    exact left_eq_mul.mp this
  choose pt hpt using fun w => (hd.1 w).exists
  have huniq : ∀ w (v : epsAt (FU.u i P) ⟶ Xo.univ.t.G), IsDerivAt0 (fun z => (FU.ex i P z).left) w v.left → v = pt w :=
    fun w v hv => (hd.1 w).unique hv (hpt w)
  have htan : ∀ w, IsTanAt Xo.univ.t.G (FU.u i P) (pt w) := fun w =>
    (hpt w).1.trans (congrArg Over.Hom.left ex0)
  have hmul : ∀ w w', IsDerivAt0 (fun z => (FU.ex i P z).left) (w + w') (pt w * pt w').left := by
    intro w w'
    have ht := LieTangent.isTanAt_mul (htan w) (htan w')
    refine ⟨ht.trans (congrArg Over.Hom.left ex0).symm, fun U h f => ?_⟩
    have he0 : ∀ v : epsAt (FU.u i P) ⟶ Xo.univ.t.G, IsTanAt Xo.univ.t.G (FU.u i P) v →
        spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (FU.ex i P 0).left := fun v hv =>
      hv.trans (congrArg Over.Hom.left ex0).symm
    have hU : ⊤ ≤ (FU.ex i P 0).left ⁻¹ᵁ U := by
      rw [← he0 _ ht]
      intro p _
      exact h trivial
    have h1 := top_le_of_fst _ _ (he0 _ (htan w)) U hU
    have h2 := top_le_of_fst _ _ (he0 _ (htan w')) U hU
    have := epsPart_mul (FU.u i P) (htan w) (htan w') U h h1 h2 f
    simp only [epsPart] at this
    rw [this, (hpt w).2 U h1 f, (hpt w').2 U h2 f, map_add]
  let M : LieModel Xo.univ.t.G (FU.u i P) (Fin g → ℂ) :=
    { pt := pt
      tan := htan
      inj := fun w w' e' => by
        obtain ⟨w'', -, hw''⟩ := hd.2 (pt w) ((htan w).trans (congrArg Over.Hom.left ex0).symm)
        exact (hw'' w (hpt w)).trans (hw'' w' (e' ▸ hpt w')).symm
      onto := fun v hv => by
        obtain ⟨w, hw, -⟩ := hd.2 v (hv.trans (congrArg Over.Hom.left ex0).symm)
        exact ⟨w, (huniq w v hw).symm⟩
      add := fun w w' => (huniq (w + w') _ (hmul w w')).symm
      smul := fun c w => by
        have := ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.isDerivAt0_smul (hpt w) c
        exact ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.isDerivAt0_unique (hpt (c • w)) this }
  have hhol : ReciprocityTheory.ChartRestriction.G.PullbackSections.IsHolFam (fun z => (FU.ex i P z).left) := ReciprocityTheory.ChartRestriction.G.PullbackSections.anHol FU i P hP
  refine ⟨M, rhoTy ty, fun a w => ?_, fun a w => rfl, fun w => hpt w, fun τ w => ?_⟩
  ·
    apply Over.OverMorphism.ext
    show (pt (rhoTy ty a w)).left = (pt w).left ≫ (Xo.univ.t.act.act a).left
    have hA := ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.isDerivAt0_comp_lin hhol (ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.tyD ty a) (hpt (rhoTy ty a w))
    have hB := ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.isDerivAt0_comp_hom (hpt w) (Xo.univ.t.act.act a).left
    have hfun : (fun z => (FU.ex i P z).left ≫ (Xo.univ.t.act.act a).left) =
        fun z => (FU.ex i P (ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.tyD ty a z)).left := funext fun z => by
      rw [ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.tyD_apply, FU.ex_lin i P hP a z]
      rfl
    rw [hfun] at hB
    exact ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows.isDerivAt0_unique hA hB
  ·
    have hmem : ∀ j, (Pi.single j 1 : Fin g → ℂ) ∈ HT.eigSp (rhoTy ty) (ty j) := by
      intro j
      rw [HT.LatBasic.mem_eigSp]
      intro a
      funext k
      by_cases hk : k = j
      · subst hk; simp [rhoTy]
      · simp [rhoTy, Pi.single_apply, hk]
    have hproj : ∀ j, HT.eigProj (rhoTy ty) τ (Pi.single j 1) = if ty j = τ then Pi.single j 1 else 0 := by
      intro j
      split_ifs with hj
      · rw [← hj]; exact HT.LatBasic.eigProj_of_mem (hmem j)
      · exact HT.LatBasic.eigProj_of_ne (fun h => hj h.symm) (hmem j)
    have hw : w = ∑ j, w j • (Pi.single j 1 : Fin g → ℂ) := by
      funext k; simp [Pi.single_apply]
    conv_lhs => rw [hw, map_sum]
    simp only [map_smul, hproj]
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [tyPart, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    · intro b _ hb
      split_ifs <;> simp [Pi.single_apply, Ne.symm hb]
    · simp
end PositivityTheory.Xgf
