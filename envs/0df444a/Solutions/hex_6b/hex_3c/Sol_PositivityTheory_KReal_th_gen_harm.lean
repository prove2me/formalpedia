-- Prove2me | solution 1 for PositivityTheory.KReal.th_gen_harm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:51:28.586589+00:00
-- url     : https://prove2.me/submissions/8f730054-0a42-4c7f-a24b-d990f9a13da5

import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
import Definitions.hex_7d.hex_a1.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGen
import Theorems.hex_a4.hex_f2.Thm_PositivityTheory_KReal_gen_minus_small
import Theorems.hex_4a.hex_1f.Thm_PI_FHS_minusPart_of_mem
import Theorems.hex_0d.hex_8d.Thm_PI_FockOneDegW_Core_key
import Theorems.hex_85.hex_48.Thm_PositivityTheory_KReal_charSplit
import Theorems.hex_7c.hex_46.Thm_PositivityTheory_KReal_homogeneous_stable_first_action
import Theorems.hex_c0.hex_d7.Thm_PositivityTheory_KReal_jHarmonic_stable_first_action
import Theorems.hex_31.hex_77.Thm_PositivityTheory_KReal_thAct_mk
import Theorems.hex_12.hex_7b.Thm_PositivityTheory_KReal_th_plus1
import Theorems.hex_c1.hex_54.Thm_PositivityTheory_KReal_twAct_apply
import Theorems.hex_1b.hex_8c.Thm_gradedOscillatorProperty
import Theorems.hex_60.hex_42.Thm_harmonicSplitting_holds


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
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (c τ : ℂ) (c0 : ℚ) (hc : c = c0) (N : Submodule ℂ (ThC p q r s c))
    (hH : (jHarm p q r s ⊓ polChi p q r s c).map (thMkC p q r s c) ≤ N)
    (hN : ∀ W, ∀ x ∈ N, thAct p q r s c τ W x ∈ N) : N = ⊤ := by
  have hharm : ∀ d, ∀ g ∈ homog (Ix p q × Ix r s) d, g ∈ jHarm p q r s → thMkC p q r s c g ∈ N := by
    intro d g hg hj
    have h1 := charSplit c c0 hc d (jHarm p q r s ⊓ homog (Ix p q × Ix r s) d) inf_le_right
      (fun a b hab x hx => ⟨jHarmonic_stable_first_action a b hab x hx.1, homogeneous_stable_first_action d a b hab x hx.2⟩)
    refine hH (Submodule.map_mono ?_ (h1 (Submodule.mem_map_of_mem (show g ∈ _ from ⟨hj, hg⟩))))
    exact inf_le_inf_right _ inf_le_left
  have key : ∀ d, ∀ g ∈ homog (Ix p q × Ix r s) d, thMkC p q r s c g ∈ N := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro g hg
      by_cases hd : d < 2
      · exact hharm d g hg (Submodule.subset_span
          ⟨fun X _ => gen_minus_small _ hd hg, fun Y _ => gen_minus_small _ hd hg⟩)
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
        have hmin : ∀ (A : Module.End ℂ (Pol p q r s)), ∀ Q ∈ homog (Ix p q × Ix r s) e,
            thMkC p q r s c (minusPart A Q) ∈ N := by
          intro A Q hQ
          by_cases he : e < 2
          · rw [gen_minus_small A he hQ, map_zero]; exact N.zero_mem
          · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
            rw [PI.FHS.minusPart_of_mem hQ]
            exact ih e' (by omega) _ (homogeneousComponent_mem e' _)
        have hs := harmonicSplitting_holds p q r s true true rfl e
        rw [hs] at hg
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hg
        rw [map_add]
        refine N.add_mem (hharm _ y hy.1 (Submodule.span_mono ?_ hy.2)) ?_
        · intro P hP
          exact ⟨hP.1 rfl, hP.2 rfl⟩
        · have : Submodule.span ℂ (raised p q r s true true e) ≤ N.comap (thMkC p q r s c) := by
            refine Submodule.span_le.2 ?_
            rintro R ⟨Q, hQ, ⟨-, Z, hZ, rfl⟩ | ⟨-, Z, hZ, rfl⟩⟩
            · show thMkC p q r s c _ ∈ N
              rw [th_plus1 c hZ]
              exact N.neg_mem (hmin _ Q hQ)
            · show thMkC p q r s c _ ∈ N
              have h4 := (gradedOscillatorProperty p q r s).2.2.2.1 Z hZ Q
              have h5 : plusPart (fockAct2 p q r s Z) Q =
                  twAct p q r s τ Z Q - (τ * Z.trace) • Q - minusPart (fockAct2 p q r s Z) Q := by
                rw [twAct_apply, add_sub_cancel_right]
                exact eq_sub_of_add_eq h4.symm
              have hQN := ih e (by omega) Q hQ
              rw [h5, map_sub, map_sub, map_smul, ← thAct_mk]
              exact N.sub_mem (N.sub_mem (hN _ _ hQN) (N.smul_mem _ hQN)) (hmin _ Q hQ)
          exact this hz
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change thMkC p q r s c f ∈ N
  rw [← sum_homogeneousComponent f, map_sum]
  exact N.sum_mem fun d _ => key d _ (homogeneousComponent_mem d f)
end PositivityTheory.KReal
