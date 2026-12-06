-- Prove2me | solution 1 for PositivityTheory.KReal.side_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:17.325176+00:00
-- url     : https://prove2.me/submissions/d44fd29a-344f-4183-be56-3588eb30bb0e

import Definitions.hex_66.hex_c8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreStar
import Definitions.hex_7d.hex_a1.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGen
import Definitions.hex_6f.hex_d2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSide
import Theorems.hex_0f.hex_ce.Thm_PI_FockOneDegW_Core_posC_ne
import Theorems.hex_48.hex_b9.Thm_PositivityTheory_KReal_GoodSideLattices_sd_mem_genG
import Theorems.hex_89.hex_60.Thm_PositivityTheory_KReal_GoodSideLattices_sd_rhoA_adj
import Theorems.hex_06.hex_f7.Thm_PositivityTheory_KReal_GoodSideLattices_sd_rhoA_coe
import Theorems.hex_58.hex_51.Thm_PositivityTheory_KReal_GoodSideLattices_sd_rhoA_gl
import Theorems.hex_0e.hex_cf.Thm_PositivityTheory_KReal_GoodSideLattices_sd_sb_refl
import Theorems.hex_df.hex_26.Thm_PositivityTheory_KReal_GoodSideLattices_sd_trace_Eab
import Theorems.hex_bf.hex_11.Thm_PositivityTheory_KReal_cas_comm
import Theorems.hex_f3.hex_f0.Thm_PositivityTheory_KReal_cas_hw
import Theorems.hex_05.hex_f5.Thm_PositivityTheory_KReal_dom2
import Theorems.hex_ed.hex_c8.Thm_PositivityTheory_KReal_exists_gen
import Theorems.hex_42.hex_b8.Thm_PositivityTheory_KReal_glK_of_lie
import Theorems.hex_f5.hex_87.Thm_PositivityTheory_KReal_harmonic_stable_second_action
import Theorems.hex_24.hex_6a.Thm_PositivityTheory_KReal_homogeneous_stable_second_action
import Theorems.hex_41.hex_f5.Thm_PositivityTheory_KReal_hwExist2
import Theorems.hex_39.hex_5c.Thm_PositivityTheory_KReal_hwK_of_hwSub
import Theorems.hex_d1.hex_c3.Thm_PositivityTheory_KReal_lie_th
import Theorems.hex_a1.hex_c4.Thm_PositivityTheory_KReal_lie_tw
import Theorems.hex_a5.hex_07.Thm_PositivityTheory_KReal_low_homog
import Theorems.hex_44.hex_25.Thm_PositivityTheory_KReal_low_homog_small
import Theorems.hex_53.hex_88.Thm_PositivityTheory_KReal_polChi_stable_second_action
import Theorems.hex_dd.hex_6c.Thm_PositivityTheory_KReal_root_of_hw
import Theorems.hex_a0.hex_75.Thm_PositivityTheory_KReal_second_action_add_lowering
import Theorems.hex_97.hex_f1.Thm_PositivityTheory_KReal_star_casK_mem
import Theorems.hex_63.hex_51.Thm_PositivityTheory_KReal_star_cas_mk
import Theorems.hex_11.hex_f7.Thm_PositivityTheory_KReal_star_inj_quot
import Theorems.hex_4e.hex_da.Thm_PositivityTheory_KReal_star_sb_refl
import Theorems.hex_2a.hex_3f.Thm_PositivityTheory_KReal_star_trace
import Theorems.hex_63.hex_34.Thm_PositivityTheory_KReal_star_tw
import Theorems.hex_9d.hex_8f.Thm_PositivityTheory_KReal_supp2
import Theorems.hex_31.hex_77.Thm_PositivityTheory_KReal_thAct_mk
import Theorems.hex_6b.hex_3c.Thm_PositivityTheory_KReal_th_gen_harm
import Theorems.hex_e9.hex_4e.Thm_PositivityTheory_KReal_th_next
import Theorems.hex_a0.hex_b8.Thm_PositivityTheory_KReal_th_small
import Theorems.hex_c1.hex_54.Thm_PositivityTheory_KReal_twAct_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
namespace GoodSideLattices
variable {p q r s : ℕ}
end GoodSideLattices
end PositivityTheory.KReal
end
end
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
theorem star_th {p q r s : ℕ} (c τ : ℂ) (c0 τ0 : ℚ) (hc : c = c0) (hτ : τ = τ0) (La : Ix r s → ℚ)
    (hC : CombOK p q c0 τ0 La) (d0 : ℕ) (hd : (d0 : ℚ) = degW (cPair r s) (fun _ : Ix p q => c0)) :
    StarK (thAct p q r s c τ) ((homog (Ix p q × Ix r s) d0).map (thMkC p q r s c))
      ((casW (fun x => La x + τ0) : ℚ) : ℝ) := by
  intro t ht x hx hcas
  let Y : Submodule ℂ (Pol p q r s) :=
    harm1 p q r s ⊓ polChi p q r s c ⊓ homog (Ix p q × Ix r s) (d0 + 2)
  haveI : FiniteDimensional ℂ (homog (Ix p q × Ix r s) (d0 + 2)) :=
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ ℂ (d0 + 2))
  haveI : FiniteDimensional ℂ Y :=
    Submodule.finiteDimensional_of_le (S₂ := homog (Ix p q × Ix r s) (d0 + 2)) inf_le_right
  have hYK : KSt (units (fockAct2 p q r s)) Y := fun a b hab y hy =>
    ⟨⟨harmonic_stable_second_action a b hab y hy.1.1, polChi_stable_second_action c _ hy.1.2⟩, homogeneous_stable_second_action (d0 + 2) a b hab y hy.2⟩
  have hYT : KSt (units (twAct p q r s τ)) Y := by
    intro a b hab y hy
    rw [star_tw]
    exact Y.add_mem (hYK a b hab y hy) (Y.smul_mem _ hy)
  have hgl : GlK (units (twAct p q r s τ)) := glK_of_lie (lie_tw p q r s τ)

  have hx1 : x ∈ (homog (Ix p q × Ix r s) (d0 + 2)).map (thMkC p q r s c) := by
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨a, b, hab, _, ⟨g, hg, rfl⟩, rfl⟩
    have hne : a ≠ b := by
      rintro rfl
      exact hab (star_sb_refl a)
    have hlow : thMkC p q r s c (PI.FockOneDegW.lowOp (p := p) (q := q) a b g) = 0 := by
      by_cases h2 : d0 < 2
      · rw [low_homog_small a b h2 hg, map_zero]
      · obtain ⟨e, rfl⟩ : ∃ e, d0 = e + 2 := ⟨d0 - 2, by omega⟩
        refine th_small c c0 hc e ?_ (low_homog a b hg)
        rw [← hd]; push_cast; linarith
    refine ⟨_, second_action_add_lowering hab hg, ?_⟩
    rw [map_add, hlow, add_zero, thAct_mk, twAct_apply, star_trace, if_neg hne]
    simp
  obtain ⟨y, hy, rfl⟩ := th_next c c0 hc d0 hd hx1
  let D : Module.End ℂ (Pol p q r s) := casK (units (twAct p q r s τ)) - (t : ℂ) • 1
  have hD : ∀ g, D g = casK (units (twAct p q r s τ)) g - (t : ℂ) • g := fun g => rfl
  refine star_inj_quot D (casK (units (thAct p q r s c τ)) - (t : ℂ) • 1) (thMkC p q r s c) ?_ Y ?_ ?_ hy ?_
  · intro g
    rw [hD, map_sub, map_smul, ← star_cas_mk]
    rfl
  · intro g hg
    rw [hD]
    exact Y.sub_mem (star_casK_mem hYT hg) (Y.smul_mem _ hg)
  · intro g0 hg0 hDg0
    by_contra hne
    let U : Submodule ℂ (Pol p q r s) := Y ⊓ LinearMap.ker D
    haveI : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le (S₂ := Y) inf_le_left
    have hU0 : U ≠ ⊥ := by
      intro h
      have : g0 ∈ U := ⟨hg0, hDg0⟩
      rw [h] at this
      exact hne ((Submodule.mem_bot ℂ).1 this)
    have hUT : KSt (units (twAct p q r s τ)) U := by
      intro a b hab u hu
      refine ⟨hYT a b hab u hu.1, ?_⟩
      have h1 : D u = 0 := hu.2
      have h2 := LinearMap.congr_fun (cas_comm hgl hab) u
      simp only [Module.End.mul_apply] at h2
      show D _ = 0
      rw [hD] at h1 ⊢
      rw [h2, ← map_smul, ← map_sub, h1, map_zero]
    have hUK : KSt (units (fockAct2 p q r s)) U := by
      intro a b hab u hu
      have h1 := U.sub_mem (hUT a b hab u hu) (U.smul_mem (if a = b then τ else 0) hu)
      rw [star_tw, add_sub_cancel_right] at h1
      exact h1
    obtain ⟨ν, g, hgU, hw⟩ := hwExist2 U hU0 hUK
    obtain ⟨⟨a, b, hab, hroot⟩, hdeg⟩ := root_of_hw c c0 hc La hC.2.1 d0 hd hgU.1 hw
    have hlt := hC.2.2 ν a b hab hroot (dom2 hw) (supp2 hw) hdeg
    have hK := hwK_of_hwSub.1 hw.2
    have hKT : HwK (units (twAct p q r s τ)) (fun x => ν x + τ0) g := by
      refine ⟨fun a => ?_, fun a b h => ?_⟩
      · rw [star_tw, hK.1 a, if_pos rfl, hτ, ← add_smul]
        push_cast; rfl
      · rw [star_tw, hK.2 a b h, if_neg (PI.FockOneDegW.Core.posC_ne a b h)]
        simp
    have h1 : D g = 0 := hgU.2
    rw [hD, cas_hw hgl hKT, ← sub_smul, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have h2 : ((casW (fun x => ν x + τ0) : ℚ) : ℝ) = t := by
        have h3 : (((casW (fun x => ν x + τ0) : ℚ) : ℝ) : ℂ) = (t : ℂ) := by
          rw [← sub_eq_zero.1 h1]; simp
        exact_mod_cast h3
      have h4 : ((casW (fun x => La x + τ0) : ℚ) : ℝ) + ((r : ℝ) + s) <
          ((casW (fun x => ν x + τ0) : ℚ) : ℝ) := by exact_mod_cast hlt
      linarith
    · exact hw.1 h1
  · show casK (units (thAct p q r s c τ)) _ - (t : ℂ) • _ = 0
    exact sub_eq_zero.2 hcas
end PositivityTheory.KReal
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open GoodSideLattices
theorem solution {p q r s : ℕ} (c τ : ℂ) (c0 τ0 : ℚ) (hc : c = c0) (hτ : τ = τ0) (La : Ix r s → ℚ)
    (hC : CombOK p q c0 τ0 La) (hN : Nontrivial (ThC p q r s c)) :
    Side (fun x => La x + τ0) (ThC p q r s c) (thAct p q r s c τ) := by
  obtain ⟨d0, f0, hd0, hf0, hhw, hmin⟩ := exists_gen c c0 hc La hC.1 hC.2.1
  have hne : ∀ a b : Ix r s, posC a b → a ≠ b := by
    rintro a b h rfl
    rcases a with a | a <;> simp [posC] at h
  let f : sd_hA p q r s d0 := ⟨f0, hf0⟩
  let ι : sd_hA p q r s d0 →ₗ[ℂ] ThC p q r s c := (sd_fvMk p q r s c).comp (sd_hA p q r s d0).subtype
  have hι : ∀ u : sd_hA p q r s d0, ι u = thMkC p q r s c (show Pol p q r s from (u : FV p q r s)) :=
    fun u => rfl
  refine ⟨lie_th p q r s c τ, hN, sd_hA p q r s d0, inferInstance, inferInstance, inferInstance,
    sd_rhoA p q r s τ d0, ι, f, sd_rhoA_adj τ τ0 hτ d0, sd_rhoA_gl τ d0, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    rw [sd_rhoA_coe τ d0 (sd_sb_refl a), sd_fvTw_apply, sd_trace_Eab, if_pos rfl]
    have h1 : fvAct2 p q r s (Eab a a) (f : FV p q r s) = ((La a : ℚ) : ℂ) • (f : FV p q r s) :=
      hhw.1 a
    rw [h1, Submodule.coe_smul, hτ]
    push_cast
    rw [mul_one, add_smul]
  · intro a b hab
    by_cases hs : sameBlock a b
    · apply Subtype.ext
      rw [sd_rhoA_coe τ d0 hs, sd_fvTw_apply, sd_trace_Eab, if_neg (hne a b hab)]
      have h1 : fvAct2 p q r s (Eab a b) (f : FV p q r s) = 0 := hhw.2 a b hab
      rw [h1]
      simp
    · simp [sd_rhoA, hs]
  · intro a b hab u
    rw [hι, hι, thAct_mk, sd_rhoA_coe τ d0 hab]
    rfl
  · set N := genG (thAct p q r s c τ) (ℂ ∙ ι f) with hNdef
    have hst := (sd_mem_genG (thAct p q r s c τ) (ℂ ∙ ι f)).2
    refine th_gen_harm c τ c0 hc N ?_ hst
    rw [Submodule.map_le_iff_le_comap]
    apply hmin
    · show thMkC p q r s c f0 ∈ N
      exact (sd_mem_genG (thAct p q r s c τ) (ℂ ∙ ι f)).1 (Submodule.mem_span_singleton_self _)
    · intro a b _ x hx
      rw [Submodule.mem_comap] at hx ⊢
      have e : thMkC p q r s c (units (fockAct2 p q r s) a b x) =
          thAct p q r s c τ (Eab a b) (thMkC p q r s c x) -
            (τ * (Eab a b).trace) • thMkC p q r s c x := by
        rw [thAct_mk, twAct_apply, map_add, map_smul]
        simp [units]
      rw [e]
      exact N.sub_mem (hst _ _ hx) (N.smul_mem _ hx)
  · have e : LinearMap.range ι = Submodule.map (thMkC p q r s c) (homog (Ix p q × Ix r s) d0) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl
    rw [e]
    exact star_th c τ c0 τ0 hc hτ La hC d0 hd0
