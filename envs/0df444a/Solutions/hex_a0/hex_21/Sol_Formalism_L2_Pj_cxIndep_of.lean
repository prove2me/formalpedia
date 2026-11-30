-- Prove2me | solution 1 for Formalism.L2.Pj.cxIndep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:24.335308+00:00
-- url     : https://prove2.me/submissions/f003da94-24d5-40b2-ba87-7f10e9a6e609

import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Theorems.hex_f7.hex_b5.Thm_Formalism_L2_Pj_l2_independent_two_spaces
import Theorems.hex_b3.hex_be.Thm_Formalism_L2_Pj_cusp_eq_of_rd
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp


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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (hR : RdUIndep D) (hL : L2Independence D) : CxIndep D := by
  intro T U V dict mu Kf h h' j hj w
  have hU : ∀ σ, GoodEmb T.Q.c σ → IsUnf (T.U j σ) := h.unf j hj
  have hU' : ∀ σ, GoodEmb T.Q.c σ → IsUnf (U j σ) := h'.unf j hj
  have hC : T.C j w = Core.C { T with U := U, V := V, dict := dict, mu := mu, Kf := Kf } j w :=
    cusp_eq_of_rd hR T.Q j (T.U j) (U j) hU hU' (wtA w) w.n (dom_wtA w)
  refine ⟨hC, fun σ f hf => ⟨?_, ?_⟩⟩
  · have hσ := goodEmb_goodOf T.Q.c σ
    have hmem := ((mem_cusp _ _ _ _ _ f).1 hf).2 _ hσ
    have hsec := ((mem_cusp _ _ _ _ _ f).1 hf).1
    have e := (hR T.Q j _ hσ (T.U j _) (U j _) (hU _ hσ) (hU' _ hσ) (wtA w) w.n (dom_wtA w) f hsec).2 hmem
    show supC (T.Q.Xo j) T.Q.c (T.U j) (xiR D) (goodOf T.Q.c σ) (wtA w) w.n f =
      supC (T.Q.Xo j) T.Q.c (U j) (xiR D) (goodOf T.Q.c σ) (wtA w) w.n f
    unfold supC
    rw [e]
  · have hσ := goodEmb_goodOf T.Q.c σ
    have hf' : f ∈ Core.C { T with U := U, V := V, dict := dict, mu := mu, Kf := Kf } j w := hC ▸ hf
    unfold NlM
    rw [dif_pos hj, dif_pos hj]
    exact l2_independent_two_spaces hL T.Q j (T.U j) (U j) hU hU' _ hσ _ _ (h.spaceW j hj _ hσ) (h'.spaceW j hj _ hσ)
      _ _ (h.levelK j hj _ hσ) (h'.levelK j hj _ hσ) (h.finVol j hj _ hσ) _ _ _ _
      (h.dictU j hj _ hσ) (h'.dictU j hj _ hσ) (h.muUnit j hj _ hσ) (h'.muUnit j hj _ hσ)
      (h.muCont j hj _ hσ) (h'.muCont j hj _ hσ) (wtA w) w.n (dom_wtA w) _ _ f hf hf'
end Formalism.L2.Pj
