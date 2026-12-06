-- Prove2me | solution 2 for GlobalTheory.TwBridge.PhiProof.exists_zPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:41.333301+00:00
-- url     : https://prove2.me/submissions/3e214bf5-2027-481e-be3e-0702cc7f17bc

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
import Definitions.hex_95.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPoints
import Theorems.hex_7f.hex_fa.Thm_GlobalTheory_TwBridge_PhiProof_enum_val
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.PhiProof
open GlobalTheory.SymBridge
variable {E K k : Type} [Field E] [NumberField E] [Field K]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.TwBridge.PhiProof
theorem _root_.solution {κ l τ j p : ℕ} (hp : p < κ + l + j * τ) : ∃ a : Ix (Fin κ ⊕ Fin l) (Fin τ) j, zPos a = p :=
  ⟨(enum κ l τ j).symm ⟨p, hp⟩, by rw [← enum_val, Equiv.apply_symm_apply]⟩
end GlobalTheory.TwBridge.PhiProof
