-- Prove2me | solution 1 for GlobalTheory.FockDecay.exists_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:02:31.490119+00:00
-- url     : https://prove2.me/submissions/2fe3c680-3eb1-410e-b104-c737174db643

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DilMonomial
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembers
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Theorems.hex_ba.hex_f0.Thm_GlobalTheory_FockDecay_rectDiag_mul_ct
import Theorems.hex_cb.hex_d1.Thm_GlobalTheory_FockDecay_ct_mul_rectDiag
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDecay
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.FockSingularValues Matrix
variable {p q n : ℕ}
namespace GlobalTheory.FockDecay
theorem _root_.solution (σ : ℕ → ℝ) (hσ : ∀ i, min p q ≤ i → σ i = 0) (t : ℝ) :
    ∃ (B : Matrix (Fin p) (Fin q) ℂ) (C : Matrix (Fin q) (Fin p) ℂ),
      hypMat p q σ t * (diagP p q σ + tanhDiag p q σ t - Matrix.fromBlocks 0 0 C 0) =
        Matrix.fromBlocks 0 B 0 0 * hypMat p q σ t := by
  refine ⟨rectDiag p q fun i => σ i / Real.cosh (t * σ i) ^ 2,
    (rectDiag p q fun i => σ i * (1 + Real.tanh (t * σ i) ^ 2))ᴴ, ?_⟩
  have e : diagP p q σ + tanhDiag p q σ t -
      Matrix.fromBlocks 0 0 (rectDiag p q fun i => σ i * (1 + Real.tanh (t * σ i) ^ 2))ᴴ 0 =
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin p => ((σ i * Real.tanh (t * σ i) : ℝ) : ℂ))
        (rectDiag p q σ) (rectDiag p q fun i => -(σ i * Real.tanh (t * σ i) ^ 2))ᴴ
        (Matrix.diagonal fun i : Fin q => ((-(σ i * Real.tanh (t * σ i)) : ℝ) : ℂ)) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [diagP, tanhDiag, Matrix.diagonal_apply, posIx]
    · simp [diagP, tanhDiag]
    · simp only [diagP, tanhDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.fromBlocks_apply₂₁, rectDiag,
        Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Matrix.diagonal_apply_ne _ (by simp)]
      split_ifs with h1
      · simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      · simp
    · simp [diagP, tanhDiag, Matrix.diagonal_apply, posIx]
  have hs : ∀ i, min p q ≤ i → Real.sinh (t * σ i) = 0 := fun i hi => by simp [hσ i hi]
  have hb : ∀ i, min p q ≤ i → σ i / Real.cosh (t * σ i) ^ 2 = 0 := fun i hi => by simp [hσ i hi]
  have hch : ∀ i, Real.cosh (t * σ i) ≠ 0 := fun i => (Real.cosh_pos _).ne'
  rw [e]
  simp only [hypMat, Matrix.fromBlocks_multiply, Matrix.zero_mul, zero_add, add_zero,
    rectDiag_mul_ct _ _ hs, ct_mul_rectDiag _ _ hs, rectDiag_mul_ct _ _ hb, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add]
  congr 1
  · congr 1
    funext i
    norm_cast
    have := hch i
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    rw [Real.cosh_sq]; ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, rectDiag, Matrix.of_apply]
    split_ifs with h
    · rw [← h]
      norm_cast
      have := hch i
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      rw [Real.cosh_sq]; ring
    · simp
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, rectDiag, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.zero_apply]
    split_ifs with h
    · simp only [Complex.star_def, Complex.conj_ofReal, ← h]
      norm_cast
      have := hch j
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      ring
    · simp
  · rw [← Matrix.diagonal_zero]
    congr 1
    funext i
    norm_cast
    have := hch i
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
end GlobalTheory.FockDecay
