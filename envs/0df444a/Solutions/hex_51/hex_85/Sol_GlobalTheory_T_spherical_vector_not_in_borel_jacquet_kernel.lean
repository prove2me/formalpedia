-- Prove2me | solution 1 for GlobalTheory.T.spherical_vector_not_in_borel_jacquet_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:29:00.386517+00:00
-- url     : https://prove2.me/submissions/b6a84e7b-5649-4fa3-9b09-74a8e7cfd1eb

import Mathlib
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalVectorNotInBorelJacquetKernel
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_f8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalVectorNotInBorelJacquetKernelStatement
import Theorems.hex_1e.hex_92.Thm_GlobalTheory_PsType_eq_zero_of_fixed_KO_twKer_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → ∀ v ∈ twKer π (unipB k (Fin n)) 1, (∀ g ∈ KO k (Fin n), π g v = v) → v = 0 := by
  first | exact @GlobalTheory.PsType.eq_zero_of_fixed_KO_twKer_unipB | exact GlobalTheory.PsType.eq_zero_of_fixed_KO_twKer_unipB | (intros; apply GlobalTheory.PsType.eq_zero_of_fixed_KO_twKer_unipB <;> assumption)
end _root_.GlobalTheory.T
