-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:04:45.869551+00:00
-- url     : https://prove2.me/submissions/91c922e1-0045-4a75-9cb3-64388ff376da

import Mathlib
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
import Definitions.hex_bb.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncMass
import Definitions.hex_57.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
import Definitions.hex_ac.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailMass
import Theorems.hex_cb.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_rSec_a27ba3e161e3
import Theorems.hex_af.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_exp_one_le_rSec_b1c044148f5f
import Theorems.hex_cb.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace LemmaETailMass
theorem _root_.solution (hT : LemmaETrunc.Statement) (hC : LemmaETruncMass.Statement)
    (hB : LemmaETruncTail.Statement) : LemmaETailMass.Statement := by
  intro X _ _ _ D A Om L s hL hs hd hle C₁ hC₁
  obtain ⟨K, hK0, hK⟩ := hB D A Om L s hL hs hd hle
  refine ⟨(C₁ + 2) ^ D * K, fun u hu R₀ hR₀ => ?_⟩
  have htr : ∀ R, Real.exp 1 ≤ R → ∀ i, ∃ v : X → ℝ, A.Smooth v ∧ IsPsh A (potForm Om.pot v) ∧
      (∀ x, -(C₁ * Real.log R + 2) ≤ v x ∧ v x ≤ 0) ∧
      ∃ c : ℝ, ∀ x ∈ secOpen s, rSec L s x < R → v x = u i x + c := fun R hR i =>
    hT A Om (secOpen s) (rSec L s) C₁ (u i) (isOpen_secOpen hL hs) hd
      (fun x _ => exp_one_le_rSec hle x) hC₁ (hu i).smooth (hu i).nonneg (hu i).nonpos (hu i).le_u
      (hu i).smooth_or_pole R hR
  classical
  let ut : ℝ → Fin D → X → ℝ := fun R i =>
    if h : Real.exp 1 ≤ R then Classical.choose (htr R h i) else fun _ => 0
  have hut : ∀ R (h : Real.exp 1 ≤ R) i, ut R i = Classical.choose (htr R h i) := fun R h i => by
    simp only [ut, dif_pos h]
  obtain ⟨hint, hle₁⟩ := hC D A Om (secOpen s) (rSec L s) u ut (isOpen_secOpen hL hs)
    (continuousOn_rSec hL hs) (fun i => (hu i).smooth) (fun i => (hu i).nonneg)
    (fun R hR i => by
      rw [hut R hR i]
      obtain ⟨h1, h2, -, h4⟩ := Classical.choose_spec (htr R hR i)
      exact ⟨h1, h2, h4⟩) R₀ hR₀
  refine ⟨hint, hle₁.trans ?_⟩
  have hlog : 1 ≤ Real.log R₀ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hR₀
  have hM : 1 ≤ C₁ * Real.log R₀ + 2 := by nlinarith
  have hb := hK (C₁ * Real.log R₀ + 2) hM (ut R₀)
    (fun i => by rw [hut R₀ hR₀ i]; exact (Classical.choose_spec (htr R₀ hR₀ i)).1)
    (fun i => by rw [hut R₀ hR₀ i]; exact (Classical.choose_spec (htr R₀ hR₀ i)).2.1)
    (fun i x => by rw [hut R₀ hR₀ i]; exact (Classical.choose_spec (htr R₀ hR₀ i)).2.2.1 x) R₀ hR₀
  refine hb.trans ?_
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le (Real.exp_pos 1) hR₀
  have hMle : C₁ * Real.log R₀ + 2 ≤ (C₁ + 2) * Real.log R₀ := by nlinarith
  have hpow : (C₁ * Real.log R₀ + 2) ^ D ≤ (C₁ + 2) ^ D * Real.log R₀ ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hMle D
  have hnum : (C₁ * Real.log R₀ + 2) ^ D * K ≤ (C₁ + 2) ^ D * K * Real.log R₀ ^ D := by
    calc (C₁ * Real.log R₀ + 2) ^ D * K ≤ (C₁ + 2) ^ D * Real.log R₀ ^ D * K :=
          mul_le_mul_of_nonneg_right hpow hK0
      _ = (C₁ + 2) ^ D * K * Real.log R₀ ^ D := by ring
  exact div_le_div_of_nonneg_right hnum hR₀pos.le
end LemmaETailMass
end GroundTheory.Heights₂.Heights.AnalyticLimit
