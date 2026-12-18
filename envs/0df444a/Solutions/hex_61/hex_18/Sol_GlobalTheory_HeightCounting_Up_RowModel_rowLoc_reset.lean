-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.RowModel.rowLoc_reset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T09:39:08.354079+00:00
-- url     : https://prove2.me/submissions/74e6a7fc-a2e8-4e59-be2a-fca13a66e87d

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DirectSumCancelRight
import Definitions.hex_82.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousNormFin
import Definitions.hex_74.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InfinitesimalCharacterReference
import Theorems.hex_72.hex_c8.Thm_GlobalTheory_HeightCounting_Up_RowModel_one_lt_norm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6f.hex_bc.Thm_GlobalTheory_AdicNormZpowEstimates_one_lt_norm
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_WeilDeligne_WD_lpUnr_spec
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.RowModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting
  GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.HeightCounting.Up.RowModel
theorem _root_.solution {D : D7} (Rw : RowSide D) (σ : D.what₂.FT) :
    RowLoc D (reset Rw fun w => D.naut.lpUnr w (Multiset.replicate D.R.r 1)) σ := by
  intro w _ hw
  have e : (reset Rw fun w => D.naut.lpUnr w (Multiset.replicate D.R.r 1)).locR σ w = D.naut.lpUnr w (Multiset.replicate D.R.r 1) :=
    if_neg (not_exists.2 hw)
  have s := D.naut.lpUnr_spec w (Multiset.replicate D.R.r 1) (fun h => zero_ne_one (Multiset.eq_of_mem_replicate h))
  rw [e, s.2.1]
  refine ⟨s.1, fun α hα => ?_⟩
  rw [Multiset.eq_of_mem_replicate hα, norm_one]
  have ht : 1 < D.R.t := by have := D.R.three_m_lt_t; have := D.R.two_le_m; omega
  have : (1 : ℝ) < D.R.t := by exact_mod_cast ht
  exact Real.one_lt_rpow (one_lt_norm w) (by linarith)
end GlobalTheory.HeightCounting.Up.RowModel
