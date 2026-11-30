-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.eucl_mulVec_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:02:04.943045+00:00
-- url     : https://prove2.me/submissions/46a837c2-1dcf-4580-8c95-a234d0e03301

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_98.hex_13.Thm_GlobalTheory_SgInf_IsomBound_star_dot_self
import Theorems.hex_f7.hex_19.Thm_GlobalTheory_SgInf_IsomBound_star_dot_mulVec
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_SgInf_FrameBound_eucl_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * H = 1) (v : Fin n → ℂ) :
    eucl (H *ᵥ v) = eucl v := by
  have h1 := star_dot_self (H *ᵥ v)
  rw [star_dot_mulVec, mulVec_mulVec, hH, one_mulVec, star_dot_self] at h1
  have h2 : eucl (H *ᵥ v) ^ 2 = eucl v ^ 2 := by exact_mod_cast h1.symm
  exact (pow_left_inj₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 h2
end GlobalTheory.SgInf.IsomBound
