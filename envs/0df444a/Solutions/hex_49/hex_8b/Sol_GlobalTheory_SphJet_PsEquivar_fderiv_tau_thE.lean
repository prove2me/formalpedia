-- Prove2me | solution 1 for GlobalTheory.SphJet.PsEquivar.fderiv_tau_thE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:28.707835+00:00
-- url     : https://prove2.me/submissions/8cafd3c3-9eef-4392-942e-e289fdbd6a50

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOne
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_c1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivariance
import Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalence
import Theorems.hex_ad.hex_54.Thm_GlobalTheory_SphJet_PsEquivar_fderiv_tau_of_inK
import Theorems.hex_f3.hex_29.Thm_GlobalTheory_SphJet_PsEquivar_actM_single
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_SphJet_PsEquivar_actM_add
import Theorems.hex_79.hex_ff.Thm_GlobalTheory_SphJet_PsEquivar_actM_smul
import Theorems.hex_85.hex_0f.Thm_GlobalTheory_SphJet_PsEquivar_single_comm_Jm
import Theorems.hex_ff.hex_e1.Thm_GlobalTheory_SphJet_PsEquivar_inK_of_skew
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_SphJet_formOf_apply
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
attribute [local simp] GlobalTheory.SphJet.formOf_apply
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


section
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace GlobalTheory.SphJet.PsEquivar
open GlobalTheory.Dec.Local
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : Fin n → Fin n → Module.End ℂ V}
  {j : W →ₗᵢ[ℂ] V}
private lemma actM_mem_kSpan_of_block_diagonal {u : V} (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : ∀ c d, ε c ≠ ε d → Z c d = 0)
    {x : V} (hx : x ∈ kSpan ε E u) : actM E Z x ∈ kSpan ε E u := by
  unfold actM
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun d _ => ?_
  by_cases hcd : ε c = ε d
  · rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    simp only [kSpan, Submodule.mem_sInf] at hx ⊢
    exact fun S hS => hS.2 c d hcd x (hx S hS)
  · rw [hZ c d hcd, zero_smul, LinearMap.zero_apply]
    exact Submodule.zero_mem _
end GlobalTheory.SphJet.PsEquivar
end
end

set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet GlobalTheory.SphJet.PsEquivar
open GlobalTheory.Dec.Local
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : Fin n → Fin n → Module.End ℂ V}
  {j : W →ₗᵢ[ℂ] V}
namespace GlobalTheory.SphJet.PsEquivar
theorem _root_.solution {abelian₂ Λ : Fin n → ℝ} {u : V} (hτ : IsTau ε abelian₂ τ w) (hL : LowData ε E Λ u j)
    (hT : TauTie ε E j τ) {a b : Fin n} (hab : ε a = ε b) (v : W) :
    j (fderiv ℂ (fun y => τ (prJ ε y)) 1 (thE ε (a, b)) v) = E a b (j v) := by
  set D := fderiv ℂ (fun y => τ (prJ ε y)) 1 with hD
  set S : Matrix (Fin n) (Fin n) ℂ := Matrix.single b a 1 with hS
  set T : Matrix (Fin n) (Fin n) ℂ := Matrix.single a b 1 with hT'
  have hSh : Sᴴ = T := by simp [S, T]
  have hTh : Tᴴ = S := by simp [S, T]
  have hSJ : S * Jm ε = Jm ε * S := single_comm_Jm hab.symm
  have hTJ : T * Jm ε = Jm ε * T := single_comm_Jm hab
  have hA : inK ε (S - T) := inK_of_skew (by rw [Matrix.conjTranspose_sub, hSh, hTh, neg_sub])
    (by rw [sub_mul, mul_sub, hSJ, hTJ])
  have hB : inK ε (Complex.I • (S + T)) := inK_of_skew
    (by simp [Matrix.conjTranspose_smul, hSh, hTh, add_comm])
    (by rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hSJ, hTJ])
  have hS0 : ∀ c d, ε c ≠ ε d → S c d = 0 := by
    intro c d hcd
    simp only [S, Matrix.single_apply]
    split_ifs with h1
    · rcases h1 with ⟨rfl, rfl⟩
      exact absurd hab.symm hcd
    · rfl
  have hT0 : ∀ c d, ε c ≠ ε d → T c d = 0 := by
    intro c d hcd
    simp only [T, Matrix.single_apply]
    split_ifs with h1
    · rcases h1 with ⟨rfl, rfl⟩
      exact absurd hab hcd
    · rfl
  have hjv : j v ∈ kSpan ε E u := by
    rw [← hL.2.2.2.2]
    exact LinearMap.mem_range_self _ v
  have hmA : actM E ((S - T).map star) (j v) ∈ LinearMap.range j.toLinearMap := by
    rw [hL.2.2.2.2]
    exact actM_mem_kSpan_of_block_diagonal _ (fun c d hcd => by simp [hS0 c d hcd, hT0 c d hcd]) hjv
  have hmB : actM E ((Complex.I • (S + T)).map star) (j v) ∈ LinearMap.range j.toLinearMap := by
    rw [hL.2.2.2.2]
    exact actM_mem_kSpan_of_block_diagonal _ (fun c d hcd => by simp [hS0 c d hcd, hT0 c d hcd]) hjv
  obtain ⟨xA, hxA⟩ := LinearMap.mem_range.mp hmA
  obtain ⟨xB, hxB⟩ := LinearMap.mem_range.mp hmB
  have hDA : D (S - T) v = xA := fderiv_tau_of_inK hτ hT hA hxA
  have hDB : D (Complex.I • (S + T)) v = xB := fderiv_tau_of_inK hτ hT hB hxB
  have hAm : (S - T).map star = S + (-1 : ℂ) • T := by
    ext c d
    simp only [S, T, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply]
    split_ifs <;> simp <;> ring
  have hBm : (Complex.I • (S + T)).map star = (-Complex.I) • S + (-Complex.I) • T := by
    ext c d
    simp only [S, T, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp <;> ring
  have hthE : thE ε (a, b) = -((1 / 2 : ℂ) • ((S - T) - Complex.I • (Complex.I • (S + T)))) := by
    rw [smul_smul, Complex.I_mul_I]
    simp only [thE, Formalism.REAL.sgn, hab, if_true, Complex.ofReal_one]
    module
  rw [hthE, map_neg, map_smul, map_sub, map_smul]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  rw [hDA, hDB]
  simp only [map_neg, map_smul, map_sub]
  have hxA' : j xA = actM E ((S - T).map star) (j v) := hxA
  have hxB' : j xB = actM E ((Complex.I • (S + T)).map star) (j v) := hxB
  rw [hxA', hxB', hAm, hBm, actM_add, actM_add, actM_smul, actM_smul, actM_smul, actM_single,
    actM_single]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, mul_neg,
    Complex.I_mul_I]
  module
end GlobalTheory.SphJet.PsEquivar
