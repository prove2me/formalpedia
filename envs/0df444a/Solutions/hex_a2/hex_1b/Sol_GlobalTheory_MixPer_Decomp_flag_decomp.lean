-- Prove2me | solution 1 for GlobalTheory.MixPer.Decomp.flag_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:11:23.323507+00:00
-- url     : https://prove2.me/submissions/166ae1b0-cf57-4884-a999-e1bbc7687fbf

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_09.hex_a3.Thm_GlobalTheory_MixPer_Decomp_eq_nC
import Theorems.hex_ff.hex_9d.Thm_GlobalTheory_MixPer_Decomp_fix_of_eq
import Theorems.hex_e2.hex_77.Thm_GlobalTheory_MixPer_Decomp_linInd
import Theorems.hex_04.hex_1e.Thm_GlobalTheory_MixPer_Decomp_exists_unit
import Theorems.hex_ce.hex_51.Thm_GlobalTheory_MixPer_Decomp_exists_B
import Theorems.hex_21.hex_f1.Thm_GlobalTheory_MixPer_Decomp_k1t
import Theorems.hex_76.hex_32.Thm_GlobalTheory_MixPer_Decomp_k2t
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_BesselChar_mem_NFlag_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixPer.Decomp
theorem _root_.solution {n : GA D S} (hn : n ∈ flagN d) :
    ∃ u ∈ UX D ρ, ∃ b c, n = d.levi u * (d.nB b * d.nC c) := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := (GlobalTheory.BesselChar.mem_NFlag_iff S d.e (linInd d) n).1 hn
  obtain ⟨u, hu, hu1⟩ := exists_unit hT
  obtain ⟨B, hB⟩ := exists_B d h2
  have f1 := fix_of_eq (k1t d n u T hu1 h1 B)
  have f2 := fix_of_eq (k2t d n u B hB)
  refine (eq_nC d f1 f2).elim fun c hc => ⟨u, hu, (u⁻¹).1 ⬝ B, c, ?_⟩
  exact ((mul_inv_cancel_left (d.levi u * d.nB ((u⁻¹).1 ⬝ B)) n).symm.trans
    (congrArg ((d.levi u * d.nB ((u⁻¹).1 ⬝ B)) * ·) hc)).trans (mul_assoc _ _ _)
end GlobalTheory.MixPer.Decomp
