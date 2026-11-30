-- Prove2me | solution 1 for GlobalTheory.AnArc.IsConvLine.BwMat_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:50:18.854828+00:00
-- url     : https://prove2.me/submissions/a6d493bc-a56d-4d69-aa76-b01e2d6ac58b

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_6a.hex_37.Thm_GlobalTheory_ThetaCompare_posSemidef_of_int_nonneg
import Theorems.hex_0b.hex_47.Thm_GlobalTheory_AnArc_BwMat_apply
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_AnArc_Bw_eq
import Theorems.hex_39.hex_d2.Thm_GlobalTheory_AnArc_Bw_symm
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_ec.hex_f2.Thm_GlobalTheory_PolarisedLattice_real_pos_of_int_pos
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}
namespace GlobalTheory.AnArc
namespace IsConvLine
theorem _root_.solution {T₀ : ℝ} (hT : A.IsConvLine T₀) {w : ℂ} (hw : T₀ < w.im) : (A.BwMat w).PosDef := by
  classical
  let b := Module.Free.chooseBasis ℤ A.X
  let M : Matrix _ _ ℤ := Matrix.of fun i j => A.be (b i) (b j)
  have hM : (M.map (Int.cast : ℤ → ℝ)).PosDef := by
    refine PolarisedLattice.real_pos_of_int_pos M (fun i j => A.be_symm _ _) fun x hx => ?_
    have h0 : ∑ i, x i • b i ≠ 0 := fun h =>
      hx (funext (Fintype.linearIndependent_iff.1 b.linearIndependent x h))
    have := A.be_pos _ h0
    convert this using 1
    simp only [M, dotProduct, mulVec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hC : (A.BwMat (T₀ * Complex.I)).PosSemidef := by
    refine posSemidef_of_int_nonneg ?_ fun x => ?_
    · ext i j
      simp [BwMat_apply, A.Bw_symm _ (Module.Free.chooseBasis ℤ A.X i)]
    · have h1 : 0 ≤ A.Bw (T₀ * Complex.I) (∑ i, x i • b i) (∑ i, x i • b i) := by
        have := hT (∑ i, x i • b i)
        rw [Bw_eq]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
        linarith
      refine h1.trans_eq ?_
      simp only [dotProduct, mulVec, map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
        zsmul_eq_mul, Finset.mul_sum, BwMat_apply, b]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have := (hM.smul (sub_pos.2 hw)).add_posSemidef hC
  convert this using 1
  ext i j
  simp [BwMat_apply, Bw_eq, M, b]; ring
end IsConvLine
end GlobalTheory.AnArc
