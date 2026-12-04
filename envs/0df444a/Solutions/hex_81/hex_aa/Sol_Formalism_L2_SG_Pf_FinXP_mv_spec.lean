-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.mv_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:16:31.844969+00:00
-- url     : https://prove2.me/submissions/5b79583c-908d-404e-8f79-973df769ff3f

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_47.hex_03.Thm_Formalism_L2_SG_Pf_FinXP_dc_rep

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
open Formalism.L2.SG.TermTieOf
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {s : TT Y u u'} {t : RT Y u u'} (h : s.toTerm = t) :
    s.lam = t.lam ∧ ∃ n ∈ NLam t.lam (lf D (X.Fu u)), ∃ m ∈ NLam t.lam s.frame,
      (∀ a, frame (repF t) a = n (m (frame s.frame a))) ∧ (repF t).zt = n (m s.frame.zt) ∧
      mvOf t.lam (lf D (X.Fu u)) s.frame (repF t) = n * m := by
  obtain ⟨hl, hdc⟩ := dc_rep h
  have hdc' : TermDef.DCRel t.lam (lf D (X.Fu u)) s.frame (repF t) := hl ▸ hdc
  refine ⟨hl, hdc'.choose, hdc'.choose_spec.1, hdc'.choose_spec.2.choose, hdc'.choose_spec.2.choose_spec.1,
    hdc'.choose_spec.2.choose_spec.2.1, hdc'.choose_spec.2.choose_spec.2.2, ?_⟩
  unfold mvOf
  rw [dif_pos hdc']
end Formalism.L2.SG.Pf.FinXP
