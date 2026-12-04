-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.nsc_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:07:34.846146+00:00
-- url     : https://prove2.me/submissions/6e975ebb-02c0-48c1-9b5c-0b4b7e39d17a

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_32.hex_98.Thm_Formalism_L2_SG_LoopTieOf_lam_eq_of_row
import Theorems.hex_bc.hex_80.Thm_Formalism_L2_SG_LoopTieOf_pfst_recP
import Theorems.hex_64.hex_7d.Thm_Formalism_L2_SG_LoopTieOf_psnd_recP
import Theorems.hex_1c.hex_86.Thm_Formalism_L2_SG_LoopTieOf_gterm_ne
import Theorems.hex_09.hex_57.Thm_Formalism_L2_SG_LoopTieOf_generic_of
import Theorems.hex_8e.hex_d3.Thm_Formalism_L2_SG_LoopTieOf_corank_of_pair
import Theorems.hex_ee.hex_7b.Thm_Formalism_L2_SG_LoopTieOf_scal_recP
import Theorems.hex_bd.hex_7f.Thm_Formalism_L2_SG_LoopTieOf_G_ne_of_Gt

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution {u u' : D.what₂.Word} :
    ∀ x ∈ (Y.tO u u').nsc (Y.tO u u').genSet, ∃ h : rowL x.1 = rowL x.2,
      Formalism.MainNotions.BridgeLemma.clsOne (recP (hI := hI) x h) := by
  intro x hx
  obtain ⟨⟨h1, h2, h⟩, hs, hns⟩ := hx
  refine ⟨h, gterm_ne (hI := hI) _ x.1 (pfst_recP x h) (G_ne_of_Gt x.1 h1.1),
    gterm_ne (hI := hI) _ x.2 (psnd_recP x h) (G_ne_of_Gt x.2 h2.1),
    generic_of (hI := hI) _ x.1 (pfst_recP x h) h1.2, generic_of (hI := hI) _ x.2 (psnd_recP x h) h2.2,
    (corank_of_pair x h).trans hs, ?_⟩
  intro hc
  apply hns
  have hsc := (scal_recP x h).1 hc
  have hl := lam_eq_of_row h
  show Formalism.L2.SG.TermOp.scalT x.1 x.2
  unfold Formalism.L2.SG.TermOp.scalT
  have hs' : Formalism.L2.SG.TermOp.s0T x.1 x.2 = 1 := hs
  unfold Formalism.L2.SG.TermOp.s0T at hs'
  rw [if_pos hl] at hs'
  exact ⟨hl, hs', hsc⟩
end Formalism.L2.SG.LoopTieOf
