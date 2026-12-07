-- Prove2me | solution 2 for GlobalTheory.TwBridge.Lev.mem_JQ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:13.007833+00:00
-- url     : https://prove2.me/submissions/6acf68f1-2169-43d8-8aad-76e3157b9c78

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_66.hex_02.Thm_GlobalTheory_TwBridge_Lev_mem_stabL_iff
import Theorems.hex_48.hex_12.Thm_GlobalTheory_TwBridge_Lev_par_iff
import Theorems.hex_e2.hex_b5.Thm_GlobalTheory_StabRef_mem_stabL_iff
import Theorems.hex_95.hex_d1.Thm_GlobalTheory_SymSupport_mem_R_of_inR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.TwBridge.Lev
theorem _root_.solution [StarRing E] (hq0 : (q : E) ≠ 0) (kj n c : ℕ) (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    κ ∈ LocE.JQ P q kj n c ↔ Par P q kj n c κ ∧ Par P q kj n c κ⁻¹ := by
  rw [LocE.JQ, Subgroup.mem_inf, mem_stabL_iff, mem_stabL_iff, par_iff hq0, par_iff hq0]
  tauto
end GlobalTheory.TwBridge.Lev
