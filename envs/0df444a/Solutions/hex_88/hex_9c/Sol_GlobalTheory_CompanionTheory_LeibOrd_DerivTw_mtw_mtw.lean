-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.DerivTw.mtw_mtw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:21.59613+00:00
-- url     : https://prove2.me/submissions/5dd56b3e-a91b-4302-92dc-7f0943200fe9

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_equiv_of_eq
import Theorems.hex_6d.hex_b7.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_dpowM_add
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SmGL_twist_twist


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
theorem _root_.solution {n : ℕ} (τ : MRep k n) (s t : ℝ) : MIso (mtw (mtw τ s) t) (mtw τ (s + t)) := by
  show Nonempty ((twist (twist τ.ρ (dpowM n s)) (dpowM n t)).Equiv (twist τ.ρ (dpowM n (s + t))))
  exact equiv_of_eq (by rw [twist_twist, dpowM_add])
end GlobalTheory.CompanionTheory.LeibOrd.DerivTw
