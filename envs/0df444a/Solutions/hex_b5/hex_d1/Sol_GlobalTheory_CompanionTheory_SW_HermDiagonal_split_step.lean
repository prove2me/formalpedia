-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermDiagonal.split_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:45.511342+00:00
-- url     : https://prove2.me/submissions/fcfac1d6-ba50-4c7a-b882-8fea880e4c86

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Theorems.hex_60.hex_07.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_cT_apply
import Theorems.hex_50.hex_dc.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_isUnit_det_congr
import Theorems.hex_9e.hex_dc.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_congr_mul
import Theorems.hex_6c.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_cT_fromBlocks
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (s : A →+* A)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s}
variable (hs : ∀ z, s (s z) = z) (hR : ∀ r, s (algebraMap R A r) = algebraMap R A r)
  (t : A →ₗ[R] R) (ht : ∀ r, t (algebraMap R A r) = r) (hfix : ∀ z, s z = z → algebraMap R A (t z) = z)
  {θ : A} (hθ : IsUnit θ) (hsθ : s θ = -θ) (h2 : IsUnit (2 : A))
include hs hR
namespace GlobalTheory.CompanionTheory.SW.HermDiagonal
theorem _root_.solution (ih : DiagProp (R := R) A s ι) {S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) A} (hS : cT s S = S)
    (hdet : IsUnit S.det) (r : Rˣ) (h0 : S (Sum.inl ()) (Sum.inl ()) = algebraMap R A r) :
    ∃ (g : Matrix (Unit ⊕ ι) (Unit ⊕ ι) A) (D : Unit ⊕ ι → Rˣ), IsUnit g.det ∧
      cT s g * S * g = diagonal fun i => algebraMap R A (D i : R) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, S = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks S).symm⟩
  set u := algebraMap R A (r : R) with hu
  set v := algebraMap R A ((r⁻¹ : Rˣ) : R) with hv
  have huv : u * v = 1 := by
    rw [hu, hv, ← map_mul, Units.mul_inv, map_one]
  have hsv : s v = v := hR _
  rw [cT_fromBlocks] at hS
  obtain ⟨-, hcb, hbc, hd⟩ := Matrix.fromBlocks_inj.1 hS
  have ha : a = u • (1 : Matrix Unit Unit A) := by
    ext i j
    cases i; cases j
    simpa using h0
  subst ha
  set P : Matrix (Unit ⊕ ι) (Unit ⊕ ι) A := fromBlocks 1 (-(v • b)) 0 1 with hP
  have hPdet : P.det = 1 := by
    rw [hP, Matrix.det_fromBlocks_zero₂₁]
    simp
  have hcP : cT s P = fromBlocks 1 0 (-(v • c)) 1 := by
    have z1 : cT s (0 : Matrix ι Unit A) = 0 := by
      ext i j
      simp [cT_apply]
    have z2 : cT s (-(v • b)) = -(v • c) := by
      rw [← hbc]
      ext i j
      simp [cT_apply, hsv]
    rw [hP, cT_fromBlocks, cT_one, cT_one, z1, z2]
  set d' : Matrix ι ι A := d - v • (c * b) with hd'
  have huv' : v * u = 1 := by rw [mul_comm, huv]
  have hcong : cT s P * fromBlocks (u • 1) b c d * P = fromBlocks (u • 1) 0 0 d' := by
    rw [hcP, hP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have e1 : (u • (1 : Matrix Unit Unit A)) * (-(v • b)) + b = 0 := by
      simp [smul_smul, huv']
    have e2 : -(v • c) * (u • (1 : Matrix Unit Unit A)) + c = 0 := by
      simp [smul_smul, huv, huv']
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, e2, e1]
    congr 1
    rw [hd']
    simp only [Matrix.neg_mul, Matrix.smul_mul]
    abel
  have hcb' : cT s (c * b) = c * b := by rw [cT_mul, hbc, hcb]
  have hherm : cT s d' = d' := by
    ext i j
    simp only [hd', cT_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, hsv]
    rw [← cT_apply, ← cT_apply, hd, hcb']
  have hdet' : IsUnit d'.det := by
    have h1 := isUnit_det_congr (s := s) _ P hdet (by rw [hPdet]; exact isUnit_one)
    rw [hcong, Matrix.det_fromBlocks_zero₂₁] at h1
    exact isUnit_of_mul_isUnit_right h1
  obtain ⟨g', D', hg', hgd⟩ := ih d' hherm hdet'
  set g3 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) A := fromBlocks 1 0 0 g' with hg3
  have hc3 : cT s g3 = fromBlocks 1 0 0 (cT s g') := by
    have z1 : cT s (0 : Matrix Unit ι A) = 0 := by
      ext i j
      simp [cT_apply]
    have z2 : cT s (0 : Matrix ι Unit A) = 0 := by
      ext i j
      simp [cT_apply]
    rw [hg3, cT_fromBlocks, cT_one, z1, z2]
  refine ⟨P * g3, Sum.elim (fun _ => r) D', ?_, ?_⟩
  · rw [Matrix.det_mul, hPdet, one_mul, hg3, Matrix.det_fromBlocks_zero₂₁]
    simpa using hg'
  · rw [congr_mul, hcong, hc3, hg3, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hgd]
    have hdiag : u • (1 : Matrix Unit Unit A) = diagonal fun _ => u := by
      ext i j
      cases i; cases j
      simp
    rw [hdiag, Matrix.fromBlocks_diagonal]
    congr 1
    funext i
    cases i <;> rfl
end GlobalTheory.CompanionTheory.SW.HermDiagonal
