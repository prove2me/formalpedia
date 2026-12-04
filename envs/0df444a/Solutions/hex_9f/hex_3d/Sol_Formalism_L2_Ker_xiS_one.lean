-- Prove2me | solution 1 for Formalism.L2.Ker.xiS_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T13:43:02.197245+00:00
-- url     : https://prove2.me/submissions/68b28b2c-2932-4cd1-be27-707d51737087

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (H : Sesq V) (α : V → ℂ) {vol : ℝ} (hvol : 0 < vol) (SA SB : Finset V) (Φ e : V → ℂ) (z : V) :
    xiS H α 1 SA SB Φ e z = ((Real.sqrt vol : ℝ) : ℂ)⁻¹ * xiS H α vol SA SB Φ e z := by
  have hs : (Real.sqrt vol : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hvol).ne'
  have hsq : ((Real.sqrt vol : ℝ) : ℂ) * ((Real.sqrt vol : ℝ) : ℂ) = ((vol : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvol.le]
  have key : ∀ y, hatS H 1 SA Φ y = ((Real.sqrt vol : ℝ) : ℂ)⁻¹ * hatS H vol SA Φ y := by
    intro y
    simp only [hatS, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul]
    rw [← hsq]
    field_simp
  simp only [xiS, sumU, key]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
