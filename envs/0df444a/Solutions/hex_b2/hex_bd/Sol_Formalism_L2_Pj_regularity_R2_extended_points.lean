-- Prove2me | solution 1 for Formalism.L2.Pj.regularity_R2_extended_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:47:23.610394+00:00
-- url     : https://prove2.me/submissions/388f6c97-c9d9-433d-9763-ef496005abf9

import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Theorems.hex_af.hex_f9.Thm_Formalism_L2_Pj_pt_realise
import Theorems.hex_69.hex_e6.Thm_Formalism_L2_Pj_ereal_lin
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_e1.hex_96.Thm_Formalism_L2_Pj_recPJ_vAt_inc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
namespace Formalism.L2.Pj
theorem _root_.solution :
    RegularityR2 (recPJ h j hj) (extAll h j hj)
      (fun {wL} {n} gens => NoCommonZero (T.Q.Xo j) T.Q.c fun i => (gens i).1) := by
  have hv : ∀ la (y : (recPJ h j hj).Pt la) w (F : (recB h.toLawsCore).Cusp j w),
      (recPJ h j hj).vAt la y ((recPJ h j hj).inc w F) = vAtV y F.1 :=
    fun la y w F => recPJ_vAt_inc h j hj la y w F
  have ev : ∀ la (y : (extAll h j hj).Pt' la) w (F : (recB h.toLawsCore).Cusp j w),
      (extAll h j hj).vAt' la y ((recPJ h j hj).inc w F) = y.1 F.1 :=
    fun la y w F => extAll_vAt_inc h j hj la y w F
  constructor
  · intro wL wE n gens et nus c hc hNZ hX la y'
    have hR := (h.reg j hj).1.2 ⟨(wtA wL, wL.n), dom_wtA wL⟩ ⟨(wtA wE, wE.n), dom_wtA wE⟩ n
      (fun k => ⟨(gens k).1, cutR_le T.C j wL (gens k).2⟩) ⟨et.1, cutR_le T.C j wE et.2⟩ nus c hc hNZ
      (by
        rintro la' ⟨_, ⟨y, rfl⟩⟩
        obtain ⟨y0, hy0⟩ := pt_realise h j hj la' y
        have hx := hX la' y0
        have eet : (recPJ h j hj).vAt la' y0 ((recPJ h j hj).inc wE et) = vAtV y et.1 :=
          (hv la' y0 wE et).trans (hy0 _)
        have egs : (⨅ k, (recPJ h j hj).vAt la' y0 ((recPJ h j hj).inc wL (gens k))) =
            ⨅ k, vAtV y (gens k).1 := iInf_congr fun k => (hv la' y0 wL (gens k)).trans (hy0 _)
        have h0 : 0 ≤ vAtV y et.1 := le_of_le_of_eq hx.1 eet
        show 0 ≤ vAtV y et.1 ∧ (vAtV y et.1 ≠ ⊤ →
          (⨅ k, vAtV y (gens k).1) ≤ (nus la' : EReal) + (c : EReal) * vAtV y et.1)
        refine ⟨h0, fun hne => ?_⟩
        have hne' : (recPJ h j hj).vAt la' y0 ((recPJ h j hj).inc wE et) ≠ ⊤ := by rw [eet]; exact hne
        calc (⨅ k, vAtV y (gens k).1)
            = ⨅ k, (recPJ h j hj).vAt la' y0 ((recPJ h j hj).inc wL (gens k)) := egs.symm
          _ ≤ (((nus la' : ℝ) + c * ((recPJ h j hj).vAt la' y0 ((recPJ h j hj).inc wE et)).toReal : ℝ) :
                EReal) := hx.2 hne'
          _ = (nus la' : EReal) + (c : EReal) * vAtV y et.1 := by
              rw [eet]; exact ereal_lin _ _ _ h0 hne)
    obtain ⟨h1, h2⟩ := hR.1 la ⟨y'.1, y'.2⟩
    have eet : (extAll h j hj).vAt' la y' ((recPJ h j hj).inc wE et) = y'.1 et.1 := ev la y' wE et
    have egs : (⨅ k, (extAll h j hj).vAt' la y' ((recPJ h j hj).inc wL (gens k))) =
        ⨅ k, y'.1 (gens k).1 := iInf_congr fun k => ev la y' wL (gens k)
    have h1' : 0 ≤ y'.1 et.1 := h1
    refine ⟨le_of_le_of_eq h1' eet.symm, fun hne => ?_⟩
    have hne' : y'.1 et.1 ≠ ⊤ := by rw [← eet]; exact hne
    calc (⨅ k, (extAll h j hj).vAt' la y' ((recPJ h j hj).inc wL (gens k)))
        = ⨅ k, y'.1 (gens k).1 := egs
      _ ≤ (nus la : EReal) + (c : EReal) * y'.1 et.1 := h2 hne'
      _ = (((nus la : ℝ) + c * ((extAll h j hj).vAt' la y' ((recPJ h j hj).inc wE et)).toReal : ℝ) :
            EReal) := by rw [eet]; exact (ereal_lin _ _ _ h1' hne').symm
  · intro wL n gens nus hNZ hX la y'
    have hR := (h.reg j hj).2 (wtA wL) wL.n (dom_wtA wL) n (fun k => (gens k).1)
      (fun k => cutR_le T.C j wL (gens k).2) hNZ nus
      (by
        rintro la' _ ⟨y, rfl⟩
        obtain ⟨y0, hy0⟩ := pt_realise h j hj la' y
        have egs : (⨅ k, (recPJ h j hj).vAt la' y0 ((recPJ h j hj).inc wL (gens k))) =
            ⨅ k, vAtV y (gens k).1 := iInf_congr fun k => (hv la' y0 wL (gens k)).trans (hy0 _)
        exact le_of_eq_of_le egs.symm (hX la' y0)) la y'.1 y'.2
    calc (⨅ k, (extAll h j hj).vAt' la y' ((recPJ h j hj).inc wL (gens k)))
        = ⨅ k, y'.1 (gens k).1 := iInf_congr fun k => ev la y' wL (gens k)
      _ ≤ _ := hR
end Formalism.L2.Pj
