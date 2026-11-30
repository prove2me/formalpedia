-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_isField_dehomAt_range_59fabdde0e29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:27.478052+00:00
-- url     : https://prove2.me/submissions/b6be8a13-83fb-4e6d-bfe1-73da83518bd9

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ae.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_le_zero_of_add_natCast_le_636eb9d4bc94
import Theorems.hex_0b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_range_comp_add_one_le_dab3f4ce0ceb
import Theorems.hex_c3.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cone_eq_619a623144ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1) {j : Fin (N + 1)}
    (hj : y j ≠ 0) : IsField (dehomAt S y j).range := by
  have h1 : ringKrullDim (cone (S := S) y).range ≤ 1 := by
    rw [primeOf_eq] at hdim
    rwa [← ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange (cone (S := S) y)).toRingEquiv]
  have hne : cone (S := S) y (X j - 1) ≠ 0 := by
    intro h
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp [cone_eq, coneGen] at this
  have hkill : ((Polynomial.aeval (y j)⁻¹ : Polynomial K →ₐ[K] K).restrictScalars S)
      (cone (S := S) y (X j - 1)) = 0 := by
    simp [cone_eq, coneGen, hj]
  have key := SectionsOverLocalization.ringKrullDim_range_comp_add_one_le (cone (S := S) y)
    ((Polynomial.aeval (y j)⁻¹ : Polynomial K →ₐ[K] K).restrictScalars S) (X j - 1) hne hkill
  have key2 : ringKrullDim (dehomAt S y j).range + 1 ≤ 1 := key.trans h1
  have hle : ringKrullDim (dehomAt S y j).range ≤ 0 :=
    SectionsOverLocalization.le_zero_of_add_natCast_le (n := 1) (by simpa using key2)
  have : Ring.KrullDimLE 0 (dehomAt S y j).range := Ring.krullDimLE_iff.mpr (by simpa using hle)
  exact Ring.KrullDimLE.isField_of_isDomain
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
