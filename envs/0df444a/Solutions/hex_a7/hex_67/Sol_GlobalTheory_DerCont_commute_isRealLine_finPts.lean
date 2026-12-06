-- Prove2me | solution 1 for GlobalTheory.DerCont.commute_isRealLine_finPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:50:56.450006+00:00
-- url     : https://prove2.me/submissions/2921562d-a526-4264-a65e-0faf360c2722

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_3d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondKindCoordinatesInfiniteAdelicUnitaryPointsStatement
import Definitions.hex_7f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedRealLineDerivUnitaryAdelic
import Theorems.hex_25.hex_96.Thm_GlobalTheory_AdelicU_commute_embArch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut Filter Topology
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DerCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.DerCont
theorem _root_.solution {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) (t : ℝ) {k : GAd σ J}
    (hk : k ∈ finPts σ J) : Commute (γ t) k := by
  obtain ⟨w, τ, Z, -, hy⟩ := hγ
  obtain ⟨y, e, -⟩ := hy t
  rw [e]; exact commute_embArch σ J y (mem_finPts_iff_forall.1 hk w)
end GlobalTheory.DerCont
