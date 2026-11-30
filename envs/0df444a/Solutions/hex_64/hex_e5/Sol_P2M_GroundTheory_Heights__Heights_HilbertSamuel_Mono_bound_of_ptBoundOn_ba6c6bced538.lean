-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_bound_of_ptBoundOn_ba6c6bced538
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:36:41.264058+00:00
-- url     : https://prove2.me/submissions/a64d8f4b-9909-481f-a3f4-29a41d6d284a

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_ee.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_isOpen_relevant_e3c2334e6856
import Theorems.hex_bc.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_continuousAt_h_8ffdc5f1544e
import Theorems.hex_2f.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_continuous_evalC_8ba014ab286d
import Theorems.hex_58.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_eval_eq_of_aeval_eq_1ae4f5b22c5d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_07.hex_36.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul__08bacea3b256
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
theorem _root_.solution (hLR : LocalRep.Statement) {y : (Σ k, ι k) → Ω} {M L : HermLine ι} {n : ℕ}
    {U : Set ((Σ k, ι k) → ℂ)} {c : ℝ} {f f' : Ω}
    (hL : IsSmoothHerm L) (hf : f ∈ chartLat y M.a n) (hf' : f' ∈ chartLat y L.a n)
    (hsm : IsSmallH (mCoordIdeal y) y M n f)
    (hU : mcPts (mCoordIdeal y) ⊆ closure (U ∩ mcPts (mCoordIdeal y)))
    (hb : PtBoundOn y M L n (U ∩ mcPts (mCoordIdeal y)) c f f') (hc : 0 ≤ c) :
    ∀ (dg dh : K → ℕ) (g h : MRing ι) (z : (Σ k, ι k) → ℂ),
      IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) = dh k + n * L.a k) →
      aeval y g = f' * aeval y h → z ∈ mcPts (mCoordIdeal y) →
      ‖eval z (map (Int.castRingHom ℂ) g)‖ ≤ c * (‖eval z (map (Int.castRingHom ℂ) h)‖ * L.h z ^ n) := by
  intro dg dh g h z hg hh hd he hz
  obtain ⟨dg0, dh0, g0, h0, hg0, hh0, hd0, he0, hz0⟩ := hLR K ι Ω y M.a n f z hf hz
  obtain ⟨dg1, dh1, g1, h1, hg1, hh1, hd1, he1, hz1⟩ := hLR K ι Ω y L.a n f' z hf' hz
  have hLz : 0 < L.h z := L.pos z hz.1

  have step1 : ‖eval z (map (Int.castRingHom ℂ) g1)‖ /
      (‖eval z (map (Int.castRingHom ℂ) h1)‖ * L.h z ^ n) ≤ c := by
    have hVn : ({w | eval w (map (Int.castRingHom ℂ) h0) ≠ 0} ∩ {w | eval w (map (Int.castRingHom ℂ) h1) ≠ 0}) ∩
        {w : (Σ k, ι k) → ℂ | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} ∈ 𝓝 z :=
      (((isOpen_ne_fun (continuous_evalC h0) continuous_const).inter
        (isOpen_ne_fun (continuous_evalC h1) continuous_const)).inter isOpen_relevant).mem_nhds
        ⟨⟨hz0, hz1⟩, hz.1⟩
    set S : Set ((Σ k, ι k) → ℂ) := (({w | eval w (map (Int.castRingHom ℂ) h0) ≠ 0} ∩
        {w | eval w (map (Int.castRingHom ℂ) h1) ≠ 0}) ∩ {w : (Σ k, ι k) → ℂ | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0}) ∩
        (U ∩ mcPts (mCoordIdeal y)) with hS
    have hcl : z ∈ closure S := by
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨w, ⟨hwt, hwV⟩, hwU⟩ := mem_closure_iff_nhds.mp (hU hz) _ (Filter.inter_mem ht hVn)
      exact ⟨w, hwt, hwV, hwU⟩
    have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hcont : ContinuousAt (fun w => ‖eval w (map (Int.castRingHom ℂ) g1)‖ /
        (‖eval w (map (Int.castRingHom ℂ) h1)‖ * L.h w ^ n)) z := by
      refine ContinuousAt.div (continuous_evalC g1).norm.continuousAt
        (ContinuousAt.mul (continuous_evalC h1).norm.continuousAt ((continuousAt_h hL hz.1).pow n)) ?_
      exact mul_ne_zero (norm_ne_zero_iff.mpr hz1) (pow_ne_zero _ hLz.ne')
    refine le_of_tendsto (x := 𝓝[S] z) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨⟨⟨hw0, hw1⟩, hwr⟩, hwU, hwP⟩ := hw
    have hb' := hb dg0 dh0 dg1 dh1 g0 h0 g1 h1 hg0 hh0 hd0 he0 hg1 hh1 hd1 he1 w ⟨hwU, hwP⟩ hw0 hw1
    have hs := hsm dg0 dh0 g0 h0 w hg0 hh0 hd0 he0 hwP
    have hden : 0 < ‖eval w (map (Int.castRingHom ℂ) h0)‖ * M.h w ^ n :=
      mul_pos (norm_pos_iff.mpr hw0) (pow_pos (M.pos w hwr) n)
    have hr : ‖eval w (map (Int.castRingHom ℂ) g0)‖ /
        (‖eval w (map (Int.castRingHom ℂ) h0)‖ * M.h w ^ n) ≤ 1 := (div_le_one hden).mpr hs
    calc _ ≤ _ := hb'
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hr hc
      _ = c := mul_one c
  have hpos1 : 0 < ‖eval z (map (Int.castRingHom ℂ) h1)‖ * L.h z ^ n :=
    mul_pos (norm_pos_iff.mpr hz1) (pow_pos hLz n)
  have hb1 : ‖eval z (map (Int.castRingHom ℂ) g1)‖ ≤ c * (‖eval z (map (Int.castRingHom ℂ) h1)‖ * L.h z ^ n) :=
    (div_le_iff₀ hpos1).mp step1

  have hdeg : dg + dh1 = dg1 + dh := by
    funext k
    have e1 := hd k
    have e2 := hd1 k
    have : ((dg k + dh1 k : ℕ) : ℤ) = ((dg1 k + dh k : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hm1 : IsMultiHomog (g * h1) (dg + dh1) := isMultiHomog_mul' hg hh1
  have hm2 : IsMultiHomog (g1 * h) (dg + dh1) := by rw [hdeg]; exact isMultiHomog_mul' hg1 hh
  have hval : aeval y (g * h1) = aeval y (g1 * h) := by
    rw [map_mul, map_mul, he, he1]
    ring
  have hez := eval_eq_of_aeval_eq hm1 hm2 hval hz
  simp only [map_mul] at hez
  have hkey : ‖eval z (map (Int.castRingHom ℂ) g)‖ * ‖eval z (map (Int.castRingHom ℂ) h1)‖ ≤
      (c * (‖eval z (map (Int.castRingHom ℂ) h)‖ * L.h z ^ n)) * ‖eval z (map (Int.castRingHom ℂ) h1)‖ := by
    rw [← norm_mul, hez, norm_mul]
    calc ‖eval z (map (Int.castRingHom ℂ) g1)‖ * ‖eval z (map (Int.castRingHom ℂ) h)‖ ≤
        c * (‖eval z (map (Int.castRingHom ℂ) h1)‖ * L.h z ^ n) * ‖eval z (map (Int.castRingHom ℂ) h)‖ :=
          mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right hkey (norm_pos_iff.mpr hz1)
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
