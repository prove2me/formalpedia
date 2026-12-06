-- Prove2me | solution 1 for GlobalTheory.ClsVal.exists_cvIs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:09:53.304917+00:00
-- url     : https://prove2.me/submissions/1c7ef215-98d2-4232-9cd9-ab1ae90d6948

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSymplecticCoordinatesOfIsPeriod
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_fe.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComponentEqOfMatchedLatticesMarkings
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Theorems.hex_14.hex_3f.Thm_GlobalTheory_ClsVal_exists_const
import Theorems.hex_e8.hex_33.Thm_GlobalTheory_ClsVal_exists_isometry
import Theorems.hex_07.hex_9f.Thm_GlobalTheory_Dict_UW_ik_injective
import Theorems.hex_6e.hex_86.Thm_GlobalTheory_Dict_index_eq_of_marked_isometry
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_fd.hex_99.Thm_GlobalTheory_FrameUnif_exists_unf_hasPrinc
import Theorems.hex_ea.hex_bb.Thm_GlobalTheory_IsUnfEx_exists_xi
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
namespace GlobalTheory.ClsVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem evR_eq_of_marked (σ : c.F →+* ℂ) (hσ : GoodEmb c σ) (hA : l.A = 1) {f : Rul Xo c} (hf : f ∈ sec Xo c 0 0)
    (h1 : ∀ y : FrPt Xo c (CAt σ), ‖Formalism.L2.PjFree.toC (evR Xo c f y)‖ = 1) {r g : ℕ} {X : Data E r}
    {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw} {L : Lt E r} (hr : 1 ≤ r)
    (hs : IsSympl X bas) {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hm : ∀ a, mk a ∈ L) :
    letI : Algebra c.F ℂ := σ.toAlgebra
    ∀ x ∈ X.dom, ∀ x' ∈ X.dom, ∀ (y y' : FrPt Xo c ℂ) (A : AnFib X bas idx e x L y) (A' : AnFib X bas idx e x' L y'),
      A.Marked mk → A'.Marked mk → evR Xo c f y = evR Xo c f y' := by
  letI : Algebra c.F ℂ := σ.toAlgebra
  intro x hx x' hx' y y' A A' hk hk'
  have hD : 1 ≤ Dw.p + Dw.q := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    obtain ⟨τ'⟩ : Nonempty X.Ψ := by
      by_cases h : τ ∈ X.Ψ
      · exact ⟨⟨τ, h⟩⟩
      · exact ⟨⟨_, not_not.1 (mt (X.cmType τ).2 h)⟩⟩
    obtain ⟨ρ, i⟩ := e (idx.symm (τ', ⟨0, hr⟩))
    have := i.pos
    unfold Datum.mult at this
    split_ifs at this <;> omega
  obtain ⟨ξ₀, hcc, hne, him⟩ := GlobalTheory.IsUnfEx.exists_xi H
  have hcc' : FD.cc (-ξ₀) = -(-ξ₀) := by
    unfold FD.cc at hcc ⊢
    rw [map_neg, hcc]
  obtain ⟨Gm, φ, hφ⟩ :=
    GlobalTheory.exists_herm_coord_of_datum E H Dw (-ξ₀) hcc' (neg_ne_zero.2 hne) (Dw.p + Dw.q) rfl
  obtain ⟨U, hU, -⟩ := GlobalTheory.FrameUnif.exists_unf_hasPrinc E H Dw l Xo c σ (Dw.p + Dw.q) ξ₀ Gm φ hD hσ hcc him hφ
  obtain ⟨W⟩ := nonempty_uw hU
  obtain ⟨C, hC⟩ := exists_const hU W hf h1
  obtain ⟨k, P, hP, hy, hv⟩ := hC y
  obtain ⟨k', P', hP', hy', hv'⟩ := hC y'
  have hg : g = W.g := Fin.equiv_iff_eq.1 ⟨e.trans W.e.symm⟩
  obtain ⟨ga, hE, hM⟩ := exists_isometry A hs hx hg W.F _ hP hy
  obtain ⟨ga', hE', hM'⟩ := exists_isometry A' hs hx' hg W.F _ hP' hy'
  obtain rfl : k = k' := by
    refine W.ik_injective hσ hU hD (index_eq_of_marked_isometry W.F hD hσ
      ((GlobalTheory.Relab.relab_good E H l c σ hσ).2.2.2 Dw W.g W.e) _ _ (ga.symm.trans ga') (fun a b => ?_) (fun a ha => ?_)
      fun a => ⟨ga' (ga.symm (W.F.t _ a)) - W.F.t _ a, by rw [hA, one_smul, add_sub_cancel]; rfl⟩)
    · have h := hE (ga.symm a) (ga.symm b)
      rw [ga.apply_symm_apply, ga.apply_symm_apply, ← hE'] at h
      exact_mod_cast h.symm
    · obtain ⟨u, hu⟩ := hM mk hm hk a ha
      obtain ⟨u', hu'⟩ := hM' mk hm hk' a ha
      refine ⟨u' - ga' (ga.symm u), ?_⟩
      rw [eq_sub_of_add_eq hu.symm, map_sub, map_nsmul, LinearEquiv.trans_apply, ga.symm_apply_apply, hu', smul_sub,
        add_sub_assoc]
      rfl
  exact hv.trans hv'.symm
end GlobalTheory.ClsVal
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) [Algebra d.c₂.F ℂ], GoodEmb d.c₂ (algebraMap d.c₂.F ℂ) → d.l₂.A = 1 → d.cδ ∈ sec d.Xo₂ d.c₂ 0 0 → UnitC d → ∀ (r g : ℕ) (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (e : Fin g ≃ Lt1 Dw) (L : Lt E r), 1 ≤ r → IsSympl X bas → SelfD X L → ∃ cv : (Dw.La →ₗ[𝓞 E] (Fin r → E)) → ℂ, (∀ mk, ‖cv mk‖ = 1) ∧ CvIs d X bas idx e L cv := by
  intro E _ _ _ H Dw l Xo c n d inst hσ hA hf hu r g X bas idx e L hr hs _
  obtain ⟨σ, rfl⟩ : ∃ σ : d.c₂.F →+* ℂ, inst = σ.toAlgebra :=
    ⟨algebraMap d.c₂.F ℂ, Algebra.algebra_ext _ _ fun _ => rfl⟩
  letI : Algebra d.c₂.F ℂ := σ.toAlgebra
  have key : ∀ mk : Dw.La →ₗ[𝓞 E] (Fin r → E), ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x ∈ X.dom, ∀ (y : FrPt d.Xo₂ d.c₂ ℂ)
      (A : AnFib X bas idx e x L y), IsMark d.l₂ L mk → A.Marked mk → evR d.Xo₂ d.c₂ d.cδ y = v := fun mk => by
    by_cases h : ∃ x ∈ X.dom, ∃ (y : FrPt d.Xo₂ d.c₂ ℂ) (A : AnFib X bas idx e x L y), A.Marked mk
    · obtain ⟨x', hx', y', A', hk'⟩ := h
      exact ⟨_, hu _ y', fun x hx y A hm hk =>
        evR_eq_of_marked σ hσ hA hf (hu _) hr hs hm.mem x hx x' hx' y y' A A' hk hk'⟩
    · exact ⟨1, norm_one, fun x hx y A _ hk => absurd ⟨x, hx, y, A, hk⟩ h⟩
  choose cv h1 h2 using key
  exact ⟨cv, h1, fun x hx y A mk => h2 mk x hx y A⟩
