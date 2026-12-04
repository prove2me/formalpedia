-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.ker_Pq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:50:27.647493+00:00
-- url     : https://prove2.me/submissions/c7513854-bfa1-46ed-8957-90797835a8a6

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_4f.hex_1a.Thm_Formalism_L2_DIV_BlockDat_Pq_orth
import Theorems.hex_d7.hex_8e.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_eq_dot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
variable {B ℓ} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
  (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ)
include hv0 h hX
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution : LinearMap.ker (B.Pq ℓ Z).mulVecLin = B.U ℓ Z := by
  obtain ⟨h1, h2⟩ := Pq_orth hv0 h hX
  have hrange := (subspace_image_spec K _ (B.Z0 ℓ Z)).2
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx z hz
    have hz' : z ∈ LinearMap.range (B.zE ℓ Z).mulVecLin := by rw [show B.zE ℓ Z = subE (B.Z0 ℓ Z) from rfl, hrange]; exact hz
    obtain ⟨a, rfl⟩ := hz'
    have h3 := congrArg (fun M => star a ⬝ᵥ M.mulVec x) h2
    simp only [Matrix.zero_mulVec, dotProduct_zero] at h3
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec _ _ (B.zE ℓ Z * B.Pq ℓ Z),
      ← Matrix.mulVec_mulVec x (B.zE ℓ Z), hx, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero] at h3
    rw [Matrix.mulVecLin_apply, RationalHermitianForm.hform_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
    exact h3
  · intro hx
    have h4 : ((B.zE ℓ Z)ᴴ * B.HV ℓ).mulVec x = 0 := by
      ext a
      have := hx ((B.zE ℓ Z).mulVec (Pi.single a 1)) (by
        rw [← hrange]; exact ⟨_, rfl⟩)
      rw [RationalHermitianForm.hform_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec] at this
      have e : star (Pi.single a (1 : K) : Fin (B.dZ ℓ Z) → K) = Pi.single a 1 := by
        ext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      rw [e, single_one_dotProduct] at this
      exact this
    show (((B.zE ℓ Z)ᴴ * B.HV ℓ * B.zE ℓ Z)⁻¹ * ((B.zE ℓ Z)ᴴ * B.HV ℓ)).mulVec x = 0
    rw [← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]
end Formalism.L2.DIV.BlockDat
