-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.mem_JG_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:28.648796+00:00
-- url     : https://prove2.me/submissions/ebb7aade-280f-4e79-bcf8-413c5c6b6a9d

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_ChainCounts_mem_flagU_iff
import Theorems.hex_13.hex_9f.Thm_Formalism_L2_Col_ChainCounts_stab_flagG_of_cong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {n c : ℕ} {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hs : κ ∈ stabL E (n + c) (LocE.lamY P (qOf P) n c fun i => i + 1))
    (hc : ∀ x ∈ LocE.lamY P (qOf P) n c (fun i => i + 1), ((qOf P : E))⁻¹ • (κ x - x) ∈ LocE.lamY P (qOf P) n c fun i => i + 1)
    (k₀ r t : ℕ) : κ ∈ LocE.JG P (qOf P) k₀ r t n c ∧ κ ∈ LocE.JGsharp P (qOf P) k₀ r t n c := by
  have hJ : κ ∈ LocE.JG P (qOf P) k₀ r t n c := by
    unfold LocE.JG
    refine Subgroup.mem_inf.2 ⟨hs, mem_flagU_iff.2 ⟨fun s _ => (stab_flagG_of_cong P hs hc k₀ s).1, fun s _ =>
      ⟨(stab_flagG_of_cong P hs hc k₀ s).1, (stab_flagG_of_cong P hs hc k₀ s).2 s⟩⟩⟩
  refine ⟨hJ, ?_⟩
  unfold LocE.JGsharp
  refine Subgroup.mem_inf.2 ⟨hJ, mem_flagU_iff.2 ⟨fun s hs' => absurd hs' (Set.notMem_empty s), fun s _ =>
    ⟨(stab_flagG_of_cong P hs hc k₀ 0).1, (stab_flagG_of_cong P hs hc k₀ 0).2 k₀⟩⟩⟩
end Formalism.L2.Col.ChainCounts
