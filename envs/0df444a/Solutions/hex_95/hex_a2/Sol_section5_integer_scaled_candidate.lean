-- Prove2me | solution 1 for section5_integer_scaled_candidate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:05:03.84455+00:00
-- url     : https://prove2.me/submissions/5341a805-fd18-408d-8ae7-a68392e1587a

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_f8.hex_33.Def_Section5Verified_Section5PhaseRecovery
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_a9.hex_b3.Def_Section5Verified_Section5QuantizedReconstruction
import Definitions.hex_57.hex_d1.Def_Section5Verified_Section5RationalReconstruction
import Mathlib
import Theorems.hex_2d.hex_68.Thm_section5_integer_power_operator
section
set_option autoImplicit false

open ContinuousLinearMap InnerProductSpace

/-! Exact semantics for the integer circuit's dyadically scaled matrix powers.
Column maximization uses integer sums of squares; no eigenvector or square root
is part of the algorithm. -/

















theorem section5_dyadic_power_operator {n : ℕ} (A : Section5IntegerMatrix n) (q t : ℕ) :
    A.dyadicOperator q^t=((2:ℂ)^(q*t))⁻¹ • (A.power t).operator := by
  rw [Section5IntegerMatrix.dyadicOperator,smul_pow,inv_pow,← pow_mul,
    section5_integer_power_operator]

theorem section5_dyadic_power_column {n : ℕ} (A : Section5IntegerMatrix n)
    (q t : ℕ) (j : Fin n) :
    (A.dyadicOperator q^t) (section5_coordinate_ket j)=
      ((2:ℝ)^(q*t))⁻¹ • (A.power t).operator (section5_coordinate_ket j) := by
  rw [section5_dyadic_power_operator,smul_apply]
  ext i
  simp [Complex.real_smul]









theorem section5_integer_column_entries {n : ℕ} (A : Section5IntegerMatrix n) (j : Fin n) :
    A.operator (section5_coordinate_ket j)=
      WithLp.toLp 2 (fun i => (A.re i j:ℂ)+(A.im i j:ℂ)*Complex.I) := by
  ext i
  change Matrix.mulVec A.toRational.toComplex (Pi.single j (1:ℂ)) i=_
  rw [Matrix.mulVec_single]
  simp [Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex]





theorem section5_integer_real_candidate {n : ℕ} (A : Section5IntegerMatrix n) (j : Fin n) :
    WithLp.toLp 2 (fun i => (A.realCandidateAt j i:ℝ))=
      section5_larger_real_part (A.operator (section5_coordinate_ket j)) := by
  let y := A.operator (section5_coordinate_ket j)
  have hre : section5_real_part y=WithLp.toLp 2 (fun i => (A.re i j:ℝ)) := by
    dsimp only [y]
    rw [section5_integer_column_entries]
    ext i
    simp [section5_real_part]
  have him : section5_imag_part y=WithLp.toLp 2 (fun i => (A.im i j:ℝ)) := by
    dsimp only [y]
    rw [section5_integer_column_entries]
    ext i
    simp [section5_imag_part]
  have hresq : ‖section5_real_part y‖^2=((∑ i : Fin n,(A.re i j)^2):ℤ) := by
    rw [hre,EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,sq_abs]
  have himsq : ‖section5_imag_part y‖^2=((∑ i : Fin n,(A.im i j)^2):ℤ) := by
    rw [him,EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,sq_abs]
  have hiff : ((∑ i : Fin n,(A.im i j)^2) ≤ ∑ i : Fin n,(A.re i j)^2) ↔
      ‖section5_imag_part y‖ ≤ ‖section5_real_part y‖ := by
    rw [← Int.cast_le (R:=ℝ),← hresq,← himsq]
    constructor <;> intro h <;>
      nlinarith [norm_nonneg (section5_real_part y),norm_nonneg (section5_imag_part y)]
  change WithLp.toLp 2 (fun i => (A.realCandidateAt j i:ℝ))=section5_larger_real_part y
  simp only [Section5IntegerMatrix.realCandidateAt,section5_larger_real_part]
  by_cases h : (∑ i : Fin n,(A.im i j)^2) ≤ ∑ i : Fin n,(A.re i j)^2
  · simp only [h,↓reduceIte,hiff.mp h]
    exact hre.symm
  · simp only [h,↓reduceIte,not_congr hiff |>.mp h]
    exact him.symm





end
section
set_option autoImplicit false

/-! Passing from a powered matrix column to its larger real/imaginary part needs
no square root in the algorithm. Normalization is used only in the guarantee. -/

theorem section5_real_part_real_smul {n : ℕ} (c : ℝ) (y : EuclideanSpace ℂ (Fin n)) :
    section5_real_part (c • y)=c • section5_real_part y := by
  ext i
  simp [section5_real_part]

theorem section5_imag_part_real_smul {n : ℕ} (c : ℝ) (y : EuclideanSpace ℂ (Fin n)) :
    section5_imag_part (c • y)=c • section5_imag_part y := by
  ext i
  simp [section5_imag_part]

theorem section5_larger_real_part_pos_smul {n : ℕ} (c : ℝ) (hc : 0 < c)
    (y : EuclideanSpace ℂ (Fin n)) :
    section5_larger_real_part (c • y)=c • section5_larger_real_part y := by
  simp only [section5_larger_real_part,section5_real_part_real_smul,
    section5_imag_part_real_smul,norm_smul,Real.norm_of_nonneg hc.le,
    mul_le_mul_iff_right₀ hc]
  split_ifs <;> rfl







end
set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace
theorem solution {n : ℕ} (A : Section5IntegerMatrix n)
    (q t : ℕ) (j : Fin n) :
    ((2:ℝ)^((q+1)*t))⁻¹ •
        (WithLp.toLp 2 (fun i => ((A.power t).realCandidateAt j i:ℝ)))=
      ((2:ℝ)^t)⁻¹ • section5_larger_real_part
        ((A.dyadicOperator q^t) (section5_coordinate_ket j)) := by
  rw [section5_dyadic_power_column,
    section5_larger_real_part_pos_smul _ (by positivity),
    section5_integer_real_candidate,smul_smul]
  congr 1
  rw [← mul_inv_rev,← pow_add]
  congr 2
  ring
