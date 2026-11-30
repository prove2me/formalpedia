-- Prove2me | solution 1 for GlobalTheory.SgInf.FrameBound.one_le_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:50.272263+00:00
-- url     : https://prove2.me/submissions/bd3681ea-ca73-4ffc-a930-cf55487bc36b

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormLowerLe
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLowerUnitriangularMulUpperTriangular
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisMore
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_SgInf_opn_mul_le
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_SgInf_opn_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.LeadingMinorInv
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FrameBound
namespace GlobalTheory.SgInf.FrameBound
theorem _root_.solution {k r : ℕ} {x : Mat k r} (hx : x ∈ GG k r) : 1 ≤ opn x := by
  have h1 : opn xᴴ = opn x := by
    unfold opn
    rw [← Matrix.star_eq_conjTranspose, map_star, norm_star]
  have h2 : opn (Hpk k r) ≤ opn x * opn (Hpk k r) * opn x := by
    conv_lhs => rw [← show xᴴ * Hpk k r * x = Hpk k r from hx]
    refine (opn_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (opn_nonneg _))
    rw [← h1]; exact opn_mul_le _ _
  have h3 : 1 ≤ opn (Hpk k r) * opn (Hpk k r) := by
    have := opn_mul_le (Hpk k r) (Hpk k r)
    rwa [(hpkFacts k r).2.1, opn_one] at this
  have h4 : 0 < opn (Hpk k r) := lt_of_le_of_ne (opn_nonneg _) fun h => by
    rw [← h] at h3; norm_num at h3
  by_contra h
  have h5 := not_le.1 h
  have h6 := opn_nonneg x
  have h7 : opn x * opn x < 1 := by nlinarith
  nlinarith
end GlobalTheory.SgInf.FrameBound
