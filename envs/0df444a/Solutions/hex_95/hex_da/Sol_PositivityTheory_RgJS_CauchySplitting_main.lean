-- Prove2me | solution 1 for PositivityTheory.RgJS.CauchySplitting.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:22:24.162935+00:00
-- url     : https://prove2.me/submissions/17aa7eaa-4e5f-4b15-972d-f7d2a3eeeafa

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_da.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLocalisation_PolyMulGaussianLeConst
import Theorems.hex_02.hex_11.Thm_PositivityTheory_RgJS_CauchySplitting_fin
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Classical
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.CauchySplitting
variable {ι L : Type} [Zero L]
variable (F : ι → L → ℂ) (h0 : ∀ w, F w 0 = 1) (hs : ∀ w, Summable fun l => ‖F w l‖)
include h0 hs
namespace PositivityTheory.RgJS.CauchySplitting
theorem _root_.solution (ht : Summable fun w => (∑' l, ‖F w l‖) - 1) :
    Summable (fun l : ι →₀ L => ‖Φ F l‖) ∧ HasSum (fun l : ι →₀ L => Φ F l) (∏' w, ∑' l, F w l) := by
  set c := Real.exp (∑' w, ((∑' l, ‖F w l‖) - 1)) with hc
  have hge : ∀ w, 1 ≤ ∑' l, ‖F w l‖ := fun w => by
    have := (hs w).le_tsum 0 (fun _ _ => norm_nonneg _)
    rwa [h0, norm_one] at this
  have hprod : ∀ T : Finset ι, ∏ w ∈ T, ∑' l, ‖F w l‖ ≤ c := fun T => by
    calc ∏ w ∈ T, ∑' l, ‖F w l‖ ≤ ∏ w ∈ T, Real.exp ((∑' l, ‖F w l‖) - 1) :=
          Finset.prod_le_prod (fun w _ => by linarith [hge w])
            (fun w _ => by linarith [Real.add_one_le_exp ((∑' l, ‖F w l‖) - 1)])
      _ = Real.exp (∑ w ∈ T, ((∑' l, ‖F w l‖) - 1)) := (Real.exp_sum _ _).symm
      _ ≤ c := Real.exp_le_exp.2 (ht.sum_le_tsum T (fun w _ => by linarith [hge w]))
  have hN : Summable (fun l : ι →₀ L => ‖Φ F l‖) := by
    refine summable_of_sum_le (c := c) (fun l => norm_nonneg _) fun u => ?_
    set T := u.biUnion fun l => l.support
    have hsub : ∀ l ∈ u, l.support ⊆ T := fun l hl => Finset.subset_biUnion_of_mem (fun l => l.support) hl
    obtain ⟨h1, -, h3⟩ := fin F h0 hs T
    calc ∑ l ∈ u, ‖Φ F l‖ = ∑ l ∈ u.subtype (fun l => l.support ⊆ T), ‖Φ F l.1‖ :=
          (Finset.sum_subtype_of_mem (fun l => ‖Φ F l‖) hsub).symm
      _ ≤ ∑' l : {l : ι →₀ L // l.support ⊆ T}, ‖Φ F l.1‖ := h1.sum_le_tsum _ (fun _ _ => norm_nonneg _)
      _ = ∏ w ∈ T, ∑' l, ‖F w l‖ := h3.tsum_eq
      _ ≤ c := hprod T
  have hS : Summable (fun l : ι →₀ L => Φ F l) := hN.of_norm
  refine ⟨hN, ?_⟩
  have hP : HasProd (fun w => ∑' l, F w l) (∑' l, Φ F l) := by
    change Filter.Tendsto (fun s : Finset ι => ∏ b ∈ s, ∑' l, F b l) Filter.atTop _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, hu⟩ : ∃ u : Finset (ι →₀ L), ∑' l : {l // l ∉ u}, ‖Φ F l‖ < ε :=
      ((tendsto_tsum_compl_atTop_zero (fun l : ι →₀ L => ‖Φ F l‖)).eventually (gt_mem_nhds hε)).exists
    refine ⟨u.biUnion (·.support), fun T hT => ?_⟩
    obtain ⟨-, h2, -⟩ := fin F h0 hs T
    rw [dist_eq_norm, ← h2.tsum_eq, ← hS.tsum_subtype_add_tsum_subtype_compl {l | l.support ⊆ T},
      show (∑' b : {l : ι →₀ L // l.support ⊆ T}, Φ F b) = ∑' x : ↑{l : ι →₀ L | l.support ⊆ T}, Φ F x from rfl,
      sub_add_cancel_left, norm_neg]
    refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm (hN.subtype _)).trans ?_) hu
    refine (hN.subtype _).tsum_le_tsum_of_inj (fun l => (⟨l.1, fun h => l.2 ?_⟩ : {l // l ∉ u}))
      (fun x y h => Subtype.ext (congrArg Subtype.val h : _)) (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (hN.subtype _)
    exact (Finset.subset_biUnion_of_mem (·.support) h).trans hT
  rw [hP.tprod_eq]
  exact hS.hasSum
end PositivityTheory.RgJS.CauchySplitting
