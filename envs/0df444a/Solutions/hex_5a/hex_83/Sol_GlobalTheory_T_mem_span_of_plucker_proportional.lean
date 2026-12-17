-- Prove2me | solution 1 for GlobalTheory.T.mem_span_of_plucker_proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:13:26.572465+00:00
-- url     : https://prove2.me/submissions/20ef5253-9f2f-4085-8ecc-02ead12a77b3

import Mathlib
import Definitions.hex_9f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfPluckerProportional
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_ec.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfPluckerProportionalStatement
import Theorems.hex_93.hex_95.Thm_GlobalTheory_FlagEmb_mem_span_of_plk_eq_smul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (M k : ℕ) (c c' : Fin k → Fin (M + 1) → K) (a : K), plk c' id ≠ 0 → plk c' id = a • plk c id → ∀ l, c' l ∈ Submodule.span K (Set.range c) := by
  first | exact @GlobalTheory.FlagEmb.mem_span_of_plk_eq_smul | exact GlobalTheory.FlagEmb.mem_span_of_plk_eq_smul | (intros; apply GlobalTheory.FlagEmb.mem_span_of_plk_eq_smul <;> assumption)
end _root_.GlobalTheory.T
