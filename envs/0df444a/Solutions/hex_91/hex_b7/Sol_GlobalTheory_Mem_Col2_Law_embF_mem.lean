-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Law.embF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:40.334498+00:00
-- url     : https://prove2.me/submissions/a027246c-9211-476e-ae77-a18dd439ff3e

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_47.hex_67.Thm_GlobalTheory_Mem_Col2_Law_evV_rho
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
namespace GlobalTheory.Mem.Col2.Law
theorem _root_.solution (h : (S.fam emb lam).Ok) (x : S.FormsK emb lam h) : S.embF emb σ lam h x ∈ S.Fi emb σ lam := by
  intro c
  refine ⟨evV_mem_ValC emb 1 lam σ _, fun g => ?_⟩
  have h1 : S.rho emb lam c.1 g.1 (x.1 c) = x.1 c := x.2 c g
  show S.tr emb σ c.1 g.1 (evV emb 1 lam σ (x.1 c)) = evV emb 1 lam σ (x.1 c)
  rw [← evV_rho, h1]
end GlobalTheory.Mem.Col2.Law
