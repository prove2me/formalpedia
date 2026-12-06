-- Prove2me | solution 1 for GlobalTheory.EisRestrictSplit.mul_apply_eq_hE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:54:55.291599+00:00
-- url     : https://prove2.me/submissions/bb3d2e7d-b9be-4f6a-ad9d-63498bbf8e00

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplit
import Theorems.hex_3e.hex_d3.Thm_GlobalTheory_EisRestrictSplit_mulVec_eq_hE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisRestrictSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.EisRestrictSplit
theorem _root_.solution {k l : ℕ} (M : Matrix (Fin n) (Fin k) E) (N : Matrix (Fin n) (Fin l) E) (i : Fin k) (j : Fin l) :
    (Formalism.UG.cT (σ : E →+* E) M * J * N) i j = hE σ J (fun a => M a i) (fun a => N a j) :=
  mulVec_eq_hE σ J M (fun a => N a j) i
end GlobalTheory.EisRestrictSplit
