-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.parts_nonempty_of_noTerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:32:26.263818+00:00
-- url     : https://prove2.me/submissions/aadd4178-7df8-4a7e-ad59-99f96fea2f7f

import Mathlib
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_f6.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOfInhab
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq
import Theorems.hex_27.hex_fe.Thm_Formalism_MainNotions_S_Inh_tie_loopTie_of_noTerms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (T : TermTie D) (u u' : D.what₂.Word) (C1 : ℝ)
    (h : IsEmpty (D.s.Term u u')) (hR : Formalism.MainNotions.S.Inh.tie_HRows D u) (hA : Formalism.MainNotions.S.Inh.tie_HAmp D large₂ u u' C1) :
    Nonempty (LoopRowsDat D T u u') ∧ ∃ B : LoopLocDat D large₂ u u' C1, Nonempty (LoopTermDat D large₂ T u u' C1 B) := by
  obtain ⟨L⟩ := Formalism.MainNotions.S.Inh.tie_loopTie_of_noTerms D large₂ T u u' C1 h hR hA
  refine ⟨⟨⟨L.F0, L.flag_e_eq_hyperbolic, L.formsAtZero, L.what₂, L.isRows, L.fl_eq, L.Lam_mem, L.frame_ok, L.wRow_eq, L.pair_inj⟩⟩,
    ⟨L.θ, L.θ_win, L.W, L.goodW, L.A, L.goodS, L.deg_eq⟩, ⟨?_⟩⟩
  exact ⟨L.γ, L.pt, L.θR, L.νR, L.volR, L.volR_pos, L.gram, L.rel, L.J_irr, L.J_norm⟩
end Formalism.L2.SG.LoopTieOf
