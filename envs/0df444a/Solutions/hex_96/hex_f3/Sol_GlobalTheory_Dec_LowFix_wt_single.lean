-- Prove2me | solution 1 for GlobalTheory.Dec.LowFix.wt_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:34:16.404068+00:00
-- url     : https://prove2.me/submissions/26f4507f-1714-4446-abe5-166209dd9ec6

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangular
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_Dec_LowFix_one_add_mem
import Theorems.hex_e2.hex_b4.Thm_GlobalTheory_Dec_LowFix_nil_single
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
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.LowFix
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace GlobalTheory.Dec.LowFix
theorem _root_.solution {ε : Fin n → Bool} {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)}
    (hτ : IsCRepOn (KC ε) τ) {D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (W →L[ℂ] W)}
    (hD : ∀ N v, HasDerivAt (fun z : ℂ => τ (1 + z • N) v) (D N v) 0)
    {abelian₂ : Fin n → ℝ} {w : W} (hw : IsWtOn (Kset ε) τ (-abelian₂) w)
    {a b : Fin n} (hab : b < a) (he : ε a = ε b) :
    IsWtOn (Kset ε) τ (-(abelian₂ - root a b)) (D (Matrix.single a b 1) w) := by
  obtain ⟨_, hτ2⟩ := id hτ
  intro θ hθ
  obtain ⟨_, hθJ⟩ := id hθ
  have htw := hw θ hθ
  set t := Matrix.diagonal (fun i => Complex.exp ((θ i : ℂ) * Complex.I)) with ht
  set E : Matrix (Fin n) (Fin n) ℂ := Matrix.single a b 1 with hE
  set κ : ℂ := Complex.exp (((θ a - θ b : ℝ) : ℂ) * Complex.I) with hκ
  set c : ℂ := Complex.exp (((∑ i, (-abelian₂) i * θ i : ℝ) : ℂ) * Complex.I) with hc
  have hL : ∀ i j, (t * E) i j = Complex.exp ((θ a : ℂ) * Complex.I) * E i j := by
    intro i j
    rw [ht, Matrix.diagonal_mul]
    by_cases hi : i = a
    · rw [hi]
    · simp [hE, Matrix.single_apply, hi, Ne.symm hi]
  have hR : ∀ i j, (E * t) i j = E i j * Complex.exp ((θ b : ℂ) * Complex.I) := by
    intro i j
    rw [ht, Matrix.mul_diagonal]
    by_cases hj : j = b
    · rw [hj]
    · simp [hE, Matrix.single_apply, hj, Ne.symm hj]
  have hk : Complex.exp ((θ a : ℂ) * Complex.I) = κ * Complex.exp ((θ b : ℂ) * Complex.I) := by
    rw [hκ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcomm : ∀ z : ℂ, t * (1 + z • E) = (1 + (κ * z) • E) * t := by
    intro z
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hL, hR, hk]
    ring
  have hmem : ∀ z : ℂ, 1 + z • E ∈ KC ε := fun z => one_add_mem (nil_single hab he) z
  have htK : t ∈ KC ε := by
    simp only [KC, Set.mem_setOf_eq]
    refine ⟨?_, hθJ⟩
    rw [Matrix.isUnit_iff_isUnit_det, ht, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _)
  have hfun : ∀ z : ℂ, τ t (τ (1 + z • E) w) = c • τ (1 + (κ * z) • E) w := by
    intro z
    rw [← ContinuousLinearMap.comp_apply, ← hτ2 _ htK _ (hmem z), hcomm z, hτ2 _ (hmem _) _ htK,
      ContinuousLinearMap.comp_apply, htw, map_smul]
  have hD0 : HasDerivAt (fun z : ℂ => τ (1 + z • E) w) (D E w) (κ * 0) := by
    rw [mul_zero]
    exact hD E w
  have hk' : HasDerivAt (fun z : ℂ => κ * z) κ 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul κ
  have h2 := (HasDerivAt.scomp (h := fun z : ℂ => κ * z) 0 hD0 hk').const_smul c
  have h1 := (τ t).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hD E w)
  have h1' : HasDerivAt (fun y => c • ((fun z : ℂ => τ (1 + z • E) w) ∘ fun z => κ * z) y)
      (τ t (D E w)) 0 :=
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp only [Function.comp_apply]
      exact (hfun z).symm)
  have key := h1'.unique h2
  have hr : ∑ i, root a b i * θ i = θ a - θ b := by
    simp [root, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have hs : ∑ i, (-(abelian₂ - root a b)) i * θ i = ∑ i, (-abelian₂) i * θ i + (θ a - θ b) := by
    rw [← hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  rw [key, smul_smul]
  congr 1
  rw [hc, hκ, ← Complex.exp_add, hs]
  congr 1
  push_cast
  ring
end GlobalTheory.Dec.LowFix
