-- Prove2me | solution 1 for GlobalTheory.TorsionForm.isL2Met_of_isL2On
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:30:13.191606+00:00
-- url     : https://prove2.me/submissions/d8e569f4-6f3c-49c8-8898-78bfa98e0019

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_d0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsL2MetOfIsL2OnUnifChart
import Theorems.hex_7e.hex_f8.Thm_GlobalTheory_TorsionForm_form_smul_smul
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_70.hex_56.Thm_GlobalTheory_Met_form_resM
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.Points
open GlobalTheory.LB (toMod)
open GlobalTheory.Twist (resM app_resM)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt per)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Real
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (σ : k →+* ℂ)
    (A : Over S) (g D : ℕ) (L : HermLB (A.hom ≫ p)) (M : HermLB p)
    (ψ : toMod M.B ≅ (Scheme.Modules.pushforward A.hom).obj (toMod L.B)) (c : AlgChart p σ D)
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ)
    (hu : IsUnifChart c τ ex) (H : IsL2OnDiagonal L M ψ c τ ex) : IsL2Metric L (.ofLB M) ψ c τ ex := by
  intro v hv U s t hy
  have hc := mem_pick M.isLB (c.e.symm v)
  set ch := Chart.ofLB M.isLB (pick M.isLB (c.e.symm v)) with hch
  have hW : c.e.symm v ∈ ptsIn p σ (U ⊓ ch.U) := mem_ptsIn_inf.2 ⟨hy, hc⟩
  let B := ch.isFrame.basis (inf_le_right : U ⊓ ch.U ≤ ch.U)
  have hs (s : Γ(toMod M.B, U)) :
      resM (toMod M.B) inf_le_left s = B.repr (resM (toMod M.B) inf_le_left s) 0 • B 0 := by
    have := B.sum_repr (resM (toMod M.B) inf_le_left s)
    rw [Fin.sum_univ_one] at this
    exact this.symm
  set a := B.repr (resM (toMod M.B) inf_le_left s) 0
  set b := B.repr (resM (toMod M.B) inf_le_left t) 0
  have hm (z : Fin g → ℂ) : PtsOver.map A.hom rfl _ (ex (v, z)) = c.e.symm v :=
    Subtype.ext ((hu.2.2 v hv).1 z)
  have key (z : Fin g → ℂ) : ((VMetric.ofLB L).met σ).form (V := A.hom ⁻¹ᵁ U)
        (ψ.hom.app U s) (ψ.hom.app U t) (ex (v, z)) =
      ev p σ _ a (c.e.symm v) * (starRingEnd ℂ) (ev p σ _ b (c.e.symm v)) *
        ((VMetric.ofLB L).met σ).form (V := A.hom ⁻¹ᵁ (U ⊓ ch.U))
        (ψ.hom.app _ (B 0)) (ψ.hom.app _ (B 0)) (ex (v, z)) := by
    have hz : ex (v, z) ∈ ptsIn (A.hom ≫ p) σ (A.hom ⁻¹ᵁ (U ⊓ ch.U)) := by
      rw [← hm z] at hW
      exact hW
    have hle : A.hom ⁻¹ᵁ (U ⊓ ch.U) ≤ A.hom ⁻¹ᵁ U := fun _ h => h.1
    have e (s : Γ(toMod M.B, U)) : resM (toMod L.B) hle (ψ.hom.app U s) =
        A.hom.app _ (B.repr (resM (toMod M.B) inf_le_left s) 0) •
          (show Γ(toMod L.B, A.hom ⁻¹ᵁ (U ⊓ ch.U)) from ψ.hom.app _ (B 0)) := by
      have e1 := app_resM ψ.hom (inf_le_left : U ⊓ ch.U ≤ U) s
      rw [hs s, Scheme.Modules.Hom.app_smul] at e1
      exact e1.symm
    refine (((VMetric.ofLB L).met σ).form_resM _ _ hle hz).symm.trans ?_
    refine (congrArg₂ (((VMetric.ofLB L).met σ).form · · _) (e s) (e t)).trans ?_
    rw [form_smul_smul, ev_app A.hom rfl, ev_app A.hom rfl, hm z]
  refine Eq.trans ?_ (congrArg (_ * ·) (integral_congr_ae (.of_forall fun x => key _))).symm
  rw [integral_const_mul, mul_left_comm, ← H v hv _ (B 0) hW, ← form_smul_smul, ← hs s, ← hs t]
  exact (Met.form_resM _ _ _ _ hW).symm
end GlobalTheory.TorsionForm
