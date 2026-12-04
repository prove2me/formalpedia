-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.duFib_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:18:19.932501+00:00
-- url     : https://prove2.me/submissions/f66d7f47-95b3-4e80-9694-5f8635c698ce

import Definitions.hex_71.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DuFormulaOfFibreCount
import Definitions.hex_aa.hex_b6.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_CardFilterSubtype
import Definitions.hex_91.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfPt
import Theorems.hex_6b.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_card_dual_line
import Theorems.hex_3d.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_card_dual_one
import Theorems.hex_ac.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_card_dual_two
import Theorems.hex_ea.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_card_filter_subtype
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_card_sig_fib
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) (h : DUPt0F T) : DUFib0F T := by
  intro v c
  obtain ⟨γ, η, κ, Mu, hmv, hMu, ι, τ, hι, hu, hval⟩ := h v c
  have hK : Fintype.card ((D.mem u).A.Fv v) = (D.mem u).A.T := (D.mem u).A.card_Fv v
  have hr : Module.finrank ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) = D.R.N 0 := (D.fm u).lk_rank 0 v c
  have hte := (D.fm u).te_ne 0 v c
  refine ⟨γ, η, κ, Mu, hmv, hMu, fun p => ι p.1.1 p.2, fun q => ι q.1.1 q.2, τ, fun y => ?_, fun y => ?_, hval⟩
  · refine (card_sig_fib (A := {g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) // g ≠ 0})
      (fun g x => ι g.1 x) (fun g y => g.1 y = 1) (fun g x => hι g.1 g.2 x) (fun g y hy => hu g.1 g.2 y hy) y).trans ?_
    rw [card_filter_subtype (fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) => g ≠ 0) (fun g => g y = 1)]
    split_ifs with hy
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro g - ⟨-, h1⟩
      rw [hy, map_zero] at h1
      exact zero_ne_one h1
    · rw [Finset.filter_congr (q := fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) => g y = 1)
        (fun g _ => ⟨fun h => h.2, fun h => ⟨fun h0 => by rw [h0, LinearMap.zero_apply] at h; exact zero_ne_one h, h⟩⟩),
        card_dual_one y hy, hK, hr]
  · refine (card_sig_fib (A := {g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) // g ((D.fm u).te 0 v c) = 1})
      (fun g x => ι g.1 x) (fun g y => g.1 y = 1) (fun g x => hι g.1 (fun h0 => ?_) x)
      (fun g y hy => hu g.1 (fun h0 => ?_) y hy) y).trans ?_
    · have := g.2; rw [h0, LinearMap.zero_apply] at this; exact zero_ne_one this
    · have := g.2; rw [h0, LinearMap.zero_apply] at this; exact zero_ne_one this
    rw [card_filter_subtype (fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) => g ((D.fm u).te 0 v c) = 1)
      (fun g => g y = 1)]
    split_ifs with h1 h2
    · rw [h1, Finset.filter_congr (q := fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) =>
        g ((D.fm u).te 0 v c) = 1) (fun g _ => and_self_iff), card_dual_one _ hte, hK, hr]
    · exact card_dual_line _ y h2 h1
    · rw [card_dual_two _ y hte h2, hK, hr]
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
