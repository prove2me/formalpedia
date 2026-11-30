-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.DerivTw.psiG_mtw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:42.495512+00:00
-- url     : https://prove2.me/submissions/dea08e51-c0fe-4874-9a9d-dd3aecb188ed

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Theorems.hex_43.hex_e6.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_twAct_twist
import Theorems.hex_1c.hex_30.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_dpowM_uin
import Theorems.hex_24.hex_6d.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_dpowM_levi
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.DerivTw
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.DerivTw
theorem _root_.solution {n : ℕ} (τ : MRep k n) (s : ℝ) : GIso (psiG (mtw τ s)) ((psiG τ).tw s) :=
  twAct_twist τ.ρ _ _ _ (levi_normalises n) (dpowM n s) (dpow n s) (dpowM_uin s) (dpowM_levi s)
end GlobalTheory.CompanionTheory.LeibOrd.DerivTw
