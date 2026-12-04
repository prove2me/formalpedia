-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Law.Fi_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:08.053996+00:00
-- url     : https://prove2.me/submissions/c330f25f-12f6-4a14-bc6c-fc500b3f74db

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_Mem_Col2_Law_mem_Fi
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e5.hex_61.Thm_Formalism_L2_Col_evV_extV_ne_zero
import Theorems.hex_5f.hex_e1.Thm_Formalism_L2_Col_evV_mem_ValC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Law
open Formalism.L2.Forms
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι]
namespace GlobalTheory.Mem.Col2.Law
theorem _root_.solution {n : ℕ} (S : GStep E K n) (hf : S.Free) (c : S.Cl) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n) :
    S.Fi emb σ lam ≠ ⊥ := by
  intro h
  have h1 := mem_Fi S hf emb σ lam (fun _ => evV emb 1 lam σ (extV K lam)) fun _ => evV_mem_ValC emb 1 lam σ _
  rw [h, Submodule.mem_bot] at h1
  exact evV_extV_ne_zero emb 1 lam σ (fr0 emb σ n) (congrFun h1 c)
end GlobalTheory.Mem.Col2.Law
