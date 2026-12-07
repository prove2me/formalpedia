-- Prove2me | solution 2 for GlobalTheory.Dict.MarkLift.exists_lift_marked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:46:48.902172+00:00
-- url     : https://prove2.me/submissions/0be7ab2c-017a-4911-b53c-75e5aa99cfd6

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_e2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftMarked
import Theorems.hex_12.hex_2c.Thm_GlobalTheory_Dict_MarkLift_exists_aut
import Theorems.hex_43.hex_e3.Thm_GlobalTheory_Dict_MarkLift_rho_eq
import Theorems.hex_7f.hex_9d.Thm_GlobalTheory_Dict_MarkLift_emb_ext
import Theorems.hex_58.hex_26.Thm_GlobalTheory_Dict_MarkLift_move_fibre
import Theorems.hex_12.hex_ed.Thm_GlobalTheory_Dict_MarkLift_anFib_lift_ex
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_5f.hex_fe.Thm_GlobalTheory_LevCover_exists_spMap
import Theorems.hex_04.hex_70.Thm_GlobalTheory_LevelActionLaws_exists_move
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_a7.hex_59.Thm_GlobalTheory_LevelFibre_unit_left
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_56.hex_45.Thm_GlobalTheory_frames_lift_to_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.Dict GlobalTheory.ClsVal
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkLift
namespace GlobalTheory.Dict.MarkLift
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) [Algebra c.F ℂ] [Algebra d.c₂.F ℂ], (∀ t : c.F, algebraMap d.c₂.F ℂ (d.eF t) = algebraMap c.F ℂ t) → d.IsLev → l.A = 1 → d.l₂.A = 1 → (Dw.p = Dw.q → ∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom) → ∀ (r g : ℕ) (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (e : Fin g ≃ Lt1 Dw) (x : Frame X.Ψ r) (L : Lt E r) (y : FrPt Xo c ℂ) (A : AnFib X bas idx e x L y), IsSympl X bas → x ∈ X.dom → SelfD X L → ∀ mk mk₂ : Dw.La →ₗ[𝓞 E] (Fin r → E), IsMark l L mk → A.Marked mk → IsMark d.l₂ L mk₂ → MarkOver l d.l₂ L mk mk₂ → ∃ (y₂ : FrPt d.Xo₂ d.c₂ ℂ) (A₂ : AnFib X bas idx e x L y₂), FrOver d y₂ y ∧ A₂.Marked mk₂ ∧ ∀ θ, A.Reads 1 y.s θ → A₂.Reads 1 y₂.s θ := by
  intro E _ _ _ H Dw l Xo c n d _ _ hk hlev hA hA₂ hK r g X bas idx e x L y A hsym hx hL mk mk₂ hm hmk hm₂ ho₂
  obtain ⟨y₃, h₃⟩ := hlev.2.2.2.2.2.2.1 ℂ hk y
  obtain ⟨A₃, ex₃, rd₃, mk₃, hm₃, hmk₃, ho₃⟩ := anFib_lift_ex E H Dw l Xo c n d hk hlev r g X bas idx e x L y A hsym
    hx hL y₃ h₃ mk hmk
  rcases Nat.eq_zero_or_pos (Dw.p + Dw.q) with h0 | hpq
  · haveI := Dw.fin
    haveI := Dw.proj
    haveI : Subsingleton Dw.La := Module.finrank_zero_iff.1 (Dw.rank.trans h0)
    have : mk₂ = mk₃ := LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]
    exact ⟨y₃, A₃, h₃, this ▸ hmk₃, rd₃⟩
  obtain ⟨hd, hM, -, -, -, hE, -⟩ := id hlev
  obtain ⟨k, hk₁, hk₂⟩ := exists_aut hd hm hm₂ hm₃ ho₂ ho₃
  obtain ⟨ρ, ν, -, hν⟩ := LevelActionLaws.exists_move hpq (by rw [hA₂]; exact Nat.coprime_one_left _) d.Xo₂ k
  have hpd : d.pd = d.l₂.M / l.M := by
    rw [hM, Nat.mul_div_cancel_left _ (lt_of_lt_of_le (by norm_num) l.three_le)]
  have L₁ : OverMove.Lev d.m := ⟨hpd ▸ hE.1, hE.2⟩
  have hx₂ : (y₃.x ≫ ρ) ≫ d.Xo₂.s = sOf d.c₂ ℂ := by rw [Category.assoc, hν.1, y₃.x_over]
  have hs : ((y₃.x ≫ ρ) ≫ d.r) ≫ Xo.s = y.x ≫ Xo.s := by
    by_cases hpq' : Dw.p = Dw.q
    · have hle : KA l ≤ KA d.l₂ := by rw [KA, KA, hA, hA₂]
      rw [← h₃.1, Category.assoc _ d.r, Category.assoc _ d.r, hK hpq' hle, ← Category.assoc, ← Category.assoc y₃.x,
        hx₂, y₃.x_over]
    · obtain ⟨β, hβ⟩ := LevelFibre.exists_spMap (((y₃.x ≫ ρ) ≫ d.r) ≫ Xo.s)
      have a₁ := rho_eq hpq' d.m hβ hx₂
      have a₂ := rho_eq hpq' d.m (x := y₃.x) (by rw [h₃.1]; exact y.x_over) y₃.x_over
      rw [hβ, emb_ext hA (a₁.trans a₂.symm)]
      exact y.x_over.symm
  obtain ⟨hb, hη⟩ := move_fibre L₁ hν hk₁ h₃.1 hs
  obtain ⟨y₂, hy₂, h₂⟩ := (frames_lift_to_cover firstFiveLaws.1 E H Dw l Xo c n d).1 ℂ hk y _ hb hx₂
  obtain ⟨A₂, ex₂, rd₂, -⟩ := anFib_lift_ex E H Dw l Xo c n d hk hlev r g X bas idx e x L y A hsym
    hx hL y₂ h₂ mk hmk
  refine ⟨y₂, A₂, h₂, fun a ha => ?_, rd₂⟩
  have ha' : liftLa k a ∈ Mfr d.l₂ • (⊤ : Submodule (𝓞 E) Dw.La) := by
    have := Submodule.mem_map_of_mem (f := liftLa k) ha
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  obtain ⟨t, ht, e₁⟩ := hk₂ a ha
  have hM0 : (d.l₂.M : E) ≠ 0 := Nat.cast_ne_zero.2 (LevelFibre.level_pos d.l₂).ne'
  have e₂ : A.ex (pv X idx x ((d.l₂.M : E)⁻¹ • mk₃ (liftLa k a))) = A.ex (pv X idx x ((d.l₂.M : E)⁻¹ • mk₂ a)) := by
    rw [e₁, smul_add, ← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ hM0, one_smul, pv, per_add]
    exact (A.ex_add (pv X idx x _) (pv X idx x t)).trans (by rw [(A.ex_ker _).2 ⟨t, ht, rfl⟩, _root_.mul_one])
  apply Over.OverMorphism.ext
  apply d.m.cart.1.hom_ext
  · refine Eq.trans ?_ (ex₂ _).symm
    rw [← e₂, ← ex₃, ← hmk₃ _ ha', levPt, levPt, LevelFibre.unit_left, LevelFibre.unit_left]
    exact (congrArg (fun w => (w ≫ (d.Xo₂.univ.eta a).left) ≫ d.m.φ) hy₂).trans (hη a)
  · rw [Over.w, Over.w]
end GlobalTheory.Dict.MarkLift
