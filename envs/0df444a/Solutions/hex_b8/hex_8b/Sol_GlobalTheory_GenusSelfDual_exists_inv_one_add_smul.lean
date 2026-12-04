-- Prove2me | solution 1 for GlobalTheory.GenusSelfDual.exists_inv_one_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:44:22.275575+00:00
-- url     : https://prove2.me/submissions/de0e6a35-8b89-4048-939f-977eef3936e6

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.GenusSelfDual
theorem _root_.solution {A : Type*} [CommRing A] (O : Subring A) {p : ℕ}
    (hJ : ∀ z ∈ O, ∃ w ∈ O, (1 + p • z) * w = 1) (Z : Matrix n n A) (hZ : Z ∈ O.matrix) :
    ∃ W ∈ (O.matrix : Subring (Matrix n n A)), (1 + p • Z) * W = 1 := by
  let Z' : Matrix n n O := Matrix.of fun i j => ⟨Z i j, hZ i j⟩
  have hd : IsUnit (1 + (p : O) • Z').det := by
    rw [Matrix.det_one_add_smul, add_assoc, sq, ← mul_assoc, ← add_mul, mul_comm, ← nsmul_eq_mul]
    generalize Z'.trace + _ = y
    obtain ⟨w, hw, h⟩ := hJ y y.2
    exact IsUnit.of_mul_eq_one (⟨w, hw⟩ : O) (Subtype.ext h)
  refine ⟨O.subtype.mapMatrix (1 + (p : O) • Z')⁻¹, fun i j => ((1 + (p : O) • Z')⁻¹ i j).2, ?_⟩
  have := congrArg O.subtype.mapMatrix (Matrix.mul_nonsing_inv _ hd)
  rw [map_mul, map_one, Nat.cast_smul_eq_nsmul, map_add, map_one, map_nsmul] at this
  rw [Nat.cast_smul_eq_nsmul]
  exact this
end GlobalTheory.GenusSelfDual
