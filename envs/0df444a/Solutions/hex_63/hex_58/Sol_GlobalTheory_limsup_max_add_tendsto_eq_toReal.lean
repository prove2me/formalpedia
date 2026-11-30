-- Prove2me | solution 1 for GlobalTheory.limsup_max_add_tendsto_eq_toReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:17:36.843906+00:00
-- url     : https://prove2.me/submissions/fc7cd14c-96c2-48f2-b379-4f828877fa59

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_13.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendsto
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (α : Type) (l : Filter α) [l.NeBot] (c f : α → ℝ)
    (c₀ κ M : ℝ) (hc : Filter.Tendsto c l (nhds c₀)) (hf : ∀ᶠ t in l, f t ≤ M) :
    Filter.limsup (fun t => max (c t + f t) (-κ)) l =
      (max ((c₀ : EReal) + Filter.limsup (fun t => (f t : EReal)) l) ((-κ : ℝ) : EReal)).toReal := by
  set g : α → ℝ := fun t => max (c t + f t) (-κ) with hg

  have hC : Tendsto (fun t => (c t : EReal)) l (𝓝 (c₀ : EReal)) :=
    (continuous_coe_real_ereal.tendsto c₀).comp hc
  have hCs : limsup (fun t => (c t : EReal)) l = (c₀ : EReal) := hC.limsup_eq
  have hCi : liminf (fun t => (c t : EReal)) l = (c₀ : EReal) := hC.liminf_eq

  have hsum : limsup (fun t => (c t : EReal) + (f t : EReal)) l =
      (c₀ : EReal) + limsup (fun t => (f t : EReal)) l := by
    apply le_antisymm
    · have := EReal.limsup_add_le (f := l) (u := fun t => (c t : EReal))
        (v := fun t => (f t : EReal)) (by rw [hCs]; exact .inl (EReal.coe_ne_bot c₀))
        (by rw [hCs]; exact .inl (EReal.coe_ne_top c₀))
      rw [hCs] at this
      exact this
    · have := EReal.le_limsup_add (f := l) (u := fun t => (f t : EReal))
        (v := fun t => (c t : EReal))
      rw [hCi] at this
      rw [add_comm]
      convert this using 2
      funext t
      simp [add_comm]

  have hmax : limsup (fun t => max ((c t : EReal) + (f t : EReal)) ((-κ : ℝ) : EReal)) l =
      max (limsup (fun t => (c t : EReal) + (f t : EReal)) l) ((-κ : ℝ) : EReal) := by
    have hmono : Monotone (fun x : EReal => max x ((-κ : ℝ) : EReal)) :=
      fun a b hab => max_le_max hab le_rfl
    have hcont : Continuous (fun x : EReal => max x ((-κ : ℝ) : EReal)) :=
      continuous_id.max continuous_const
    exact (hmono.map_limsup_of_continuousAt (F := l) (fun t => (c t : EReal) + (f t : EReal))
      hcont.continuousAt).symm

  have hbdd : IsBoundedUnder (· ≤ ·) l g := by
    have hcb : ∀ᶠ t in l, c t ≤ c₀ + 1 :=
      hc.eventually (gt_mem_nhds (by linarith)) |>.mono fun t ht => ht.le
    refine ⟨max (c₀ + 1 + M) (-κ), eventually_map.2 ?_⟩
    filter_upwards [hcb, hf] with t h1 h2
    show max (c t + f t) (-κ) ≤ _
    exact max_le_max (by linarith) le_rfl
  have hcobdd : IsCoboundedUnder (· ≤ ·) l g :=
    isCoboundedUnder_le_of_le l (x := -κ) (fun t => le_max_right _ _)
  have hreal : ((limsup g l : ℝ) : EReal) = limsup (fun t => ((g t : ℝ) : EReal)) l :=
    Monotone.map_limsup_of_continuousAt (F := l) (f := fun x : ℝ => (x : EReal))
      (fun a b h => EReal.coe_le_coe_iff.2 h) g continuous_coe_real_ereal.continuousAt hbdd hcobdd
  have hcoe : (fun t => ((g t : ℝ) : EReal)) =
      fun t => max ((c t : EReal) + (f t : EReal)) ((-κ : ℝ) : EReal) := by
    funext t
    show ((max (c t + f t) (-κ) : ℝ) : EReal) = _
    rw [EReal.coe_strictMono.monotone.map_max, EReal.coe_add]
  rw [hcoe, hmax, hsum] at hreal
  rw [← hreal, EReal.toReal_coe]
end GlobalTheory
