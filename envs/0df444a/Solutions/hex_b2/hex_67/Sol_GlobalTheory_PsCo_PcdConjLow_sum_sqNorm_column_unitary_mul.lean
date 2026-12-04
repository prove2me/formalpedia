-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.sum_sqNorm_column_unitary_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:53.223581+00:00
-- url     : https://prove2.me/submissions/2a6f567f-f595-4051-850f-46c7f620707a

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
section
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
namespace GlobalTheory.PsCo.PcdConjLow
open Matrix
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
namespace GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}
private lemma sum_sq_norm_column_eq_conjTranspose_mul_diag (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ((∑ i, ‖A i j‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A) j j := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open scoped Matrix
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
namespace GlobalTheory.PsCo.PcdConjLow
namespace C3
variable {n : ℕ} {ε : Fin n → Bool}
end C3
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open Formalism.REAL (UJ KG toM)
namespace GlobalTheory.PsCo.PcdConjLow
end GlobalTheory.PsCo.PcdConjLow
end
end
section
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM)
namespace GlobalTheory.PsCo.Pcd
end GlobalTheory.PsCo.Pcd
end
end
end

set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcdConjLow
theorem _root_.solution (u M : Matrix (Fin n) (Fin n) ℂ) (hu : star u * u = 1) (j : Fin n) :
    ∑ i, ‖(u * M) i j‖ ^ 2 = ∑ i, ‖M i j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_sq_norm_column_eq_conjTranspose_mul_diag, sum_sq_norm_column_eq_conjTranspose_mul_diag, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ,
    ← Matrix.star_eq_conjTranspose u, hu, Matrix.one_mul]
end GlobalTheory.PsCo.PcdConjLow
