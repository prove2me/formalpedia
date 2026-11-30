-- Prove2me | solution 1 for GlobalTheory.BZSeg.Cusp.isGenericFor_of_isCuspidal_direct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:43.814019+00:00
-- url     : https://prove2.me/submissions/da6c3853-316d-448e-baf6-ba42f3d6262f

import Mathlib
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_77.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGeneric
import Definitions.hex_9b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_CuspidalGenericity_Direct
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_CompanionTheory_BZDeriv_isGenericFor_of_isCuspidal_of
import Theorems.hex_b2.hex_0e.Thm_GlobalTheory_CompanionTheory_BZMirDer_NonZero_exists_derivative_nontrivial
import Theorems.hex_60.hex_16.Thm_GlobalTheory_CompanionTheory_BZMirDer_twKer_resM_derUnipM
import Theorems.hex_bc.hex_4d.Thm_GlobalTheory_CompanionTheory_DerWhit_twKer_derUnip_zero
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_T_cuspidal_twisted_kernel_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
namespace GlobalTheory.BZSeg.Cusp
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GL (Fin (N + 1)) k) V), IsCuspidal π → Nontrivial V → IsGenericFor ψ π :=
  GlobalTheory.CompanionTheory.BZDeriv.isGenericFor_of_isCuspidal_of GlobalTheory.CompanionTheory.BZMirDer.NonZero.exists_derivative_nontrivial
    (fun k _ _ _ _ ψ m n V _ _ π => GlobalTheory.CompanionTheory.BZMirDer.twKer_resM_derUnipM (k := k) ψ m n V π) GlobalTheory.T.cuspidal_twisted_kernel_top
    (fun k _ _ _ _ ψ N V _ _ π => GlobalTheory.CompanionTheory.DerWhit.twKer_derUnip_zero (k := k) ψ N V π)
end GlobalTheory.BZSeg.Cusp
