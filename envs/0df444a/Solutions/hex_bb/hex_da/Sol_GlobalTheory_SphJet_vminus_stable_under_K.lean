-- Prove2me | solution 1 for GlobalTheory.SphJet.vminus_stable_under_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:46.176659+00:00
-- url     : https://prove2.me/submissions/2470d5c1-996d-4279-b9bc-14a393e055ed

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
import Theorems.hex_8f.hex_2a.Thm_GlobalTheory_SphJet_vmstab_entry_zero
import Theorems.hex_62.hex_3f.Thm_GlobalTheory_SphJet_vmstab_inK_ct
import Theorems.hex_34.hex_78.Thm_GlobalTheory_SphJet_vmstab_inK_smul
import Theorems.hex_64.hex_de.Thm_GlobalTheory_SphJet_vmstab_mem_KC
import Theorems.hex_c7.hex_d8.Thm_GlobalTheory_SphJet_vmstab_conj_thE
import Theorems.hex_f7.hex_e7.Thm_GlobalTheory_SphJet_vmAct_apply
import Theorems.hex_8d.hex_97.Thm_GlobalTheory_SphJet_vmAct_one
import Theorems.hex_44.hex_06.Thm_GlobalTheory_SphJet_vmAct_mul
import Theorems.hex_b0.hex_0a.Thm_GlobalTheory_SphJet_vmAct_hasDerivAt
import Theorems.hex_86.hex_71.Thm_GlobalTheory_SphJet_familyArrayLinearMap_matrixUnitFamilyActionGenerator
import Theorems.hex_63.hex_22.Thm_GlobalTheory_SphJet_vmstab_Vminus_stable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_b5.hex_f1.Thm_Formalism_REAL_compact_exists_log_bounded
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
namespace GlobalTheory.SphJet
section VmStab
variable {n : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
private theorem mem_submodule_of_hasDerivAt_linear_of_invariant {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (S : Submodule ℂ P) (A : P →ₗ[ℂ] P) (hA : ∀ x ∈ S, A x ∈ S) (x : ℝ → P)
    (hx : ∀ t, HasDerivAt x (A (x t)) t) (h0 : x 0 ∈ S) (t : ℝ) : x t ∈ S := by
  haveI : IsClosed (S : Set P) := S.closed_of_finiteDimensional
  have hA' : S ≤ S.comap A := fun y hy => hA y hy
  let B : (P ⧸ S) →L[ℂ] (P ⧸ S) := LinearMap.toContinuousLinearMap (S.mapQ S A hA')
  have hf : ∀ s, HasDerivAt (fun s => S.mkQL (x s)) (B (S.mkQL (x s))) s := by
    intro s
    have := ((S.mkQL).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hx s)
    have e1 : B (S.mkQL (x s)) = (S.mkQL.restrictScalars ℝ) (A (x s)) := by simp [B]
    rw [e1]
    exact this
  have hu := ODE_solution_unique_univ (v := fun _ => (B : P ⧸ S → P ⧸ S)) (s := fun _ => Set.univ)
    (K := ‖B‖₊) (t₀ := 0) (f := fun s => S.mkQL (x s)) (g := fun _ => 0)
    (fun _ => B.lipschitz.lipschitzOnWith) (fun s => ⟨hf s, trivial⟩)
    (fun s => ⟨by simpa using hasDerivAt_const s (0 : P ⧸ S), trivial⟩)
    (by simpa using h0)
  have ht := congrFun hu t
  simpa using ht
end VmStab
end GlobalTheory.SphJet
end
end

set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
namespace GlobalTheory.SphJet
theorem _root_.solution : ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (Λ : Fin n → ℝ) (u : V) (j : W →ₗᵢ[ℂ] V) (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)) (w : W), LowData ε E Λ u j → IsTau ε Λ τ w → TauTie ε E j τ → ∀ G : Fin n × Fin n → W, arr1 j G ∈ Vminus ε E Λ u → ∀ k ∈ Kset ε, ∃ G' : Fin n × Fin n → W, arr1 j G' ∈ Vminus ε E Λ u ∧ ∑ p, ⟪τ k w, G p⟫_ℂ • (k⁻¹ * thE ε p * k) = ∑ p, ⟪w, G' p⟫_ℂ • thE ε p := by
  intro V W _ _ _ _ n ε E Λ u j τ w hL hT hTie G hG k hk
  obtain ⟨hfd, ⟨h1, hmul⟩, -, hadj, -⟩ := hT
  obtain ⟨-, -, -, -, hrange⟩ := hL
  obtain ⟨Y, hY, hYk, -⟩ := compact_exists_log_bounded ε k hk
  have hYc : Yᴴ = -Y := vmstab_inK_ct hY
  have hYz : ∀ a b, ε a ≠ ε b → Y a b = 0 := fun a b h => vmstab_entry_zero hY.2 h
  have hspan : ∀ x ∈ Formalism.REAL.kSpan ε E u, ∀ a b, ε a = ε b → E a b x ∈ Formalism.REAL.kSpan ε E u := by
    intro x hx a b hab
    unfold Formalism.REAL.kSpan at hx ⊢
    exact Submodule.mem_sInf.2 fun S' hS' => hS'.2 a b hab x (Submodule.mem_sInf.1 hx S' hS')
  have hex : ∀ v : W, ∃ v' : W, j v' = actM E ((-Y).map star) (j v) := by
    intro v
    have hjv : j v ∈ Formalism.REAL.kSpan ε E u := by
      rw [← hrange]
      exact LinearMap.mem_range_self _ v
    have hmem : actM E ((-Y).map star) (j v) ∈ Formalism.REAL.kSpan ε E u := by
      unfold actM
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [LinearMap.smul_apply]
      by_cases hab : ε a = ε b
      · exact Submodule.smul_mem _ _ (hspan _ hjv a b hab)
      · rw [Matrix.map_apply, Matrix.neg_apply, hYz a b hab, neg_zero, star_zero, zero_smul]
        exact Submodule.zero_mem _
    rw [← hrange] at hmem
    obtain ⟨v', hv'⟩ := LinearMap.mem_range.1 hmem
    exact ⟨v', hv'⟩
  choose f hf using hex
  let a₀ : W →ₗ[ℂ] W :=
    { toFun := f
      map_add' := fun v v' => j.injective (by simp only [map_add, hf])
      map_smul' := fun c v => j.injective (by simp only [map_smul, hf, RingHom.id_apply]) }
  have ha : ∀ v, j (a₀ v) = actM E ((-Y).map star) (j v) := hf
  have hJJ := Jm_mul_self ε
  have hJu : IsUnit (Formalism.REAL.Jm ε) := ⟨⟨_, _, hJJ, hJJ⟩, rfl⟩
  have hcomm : ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * Z →
      NormedSpace.exp Z * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * NormedSpace.exp Z := by
    intro Z hZ
    have h := Matrix.exp_conj (Formalism.REAL.Jm ε) Z hJu
    rw [Matrix.inv_eq_left_inv hJJ] at h
    have h' : Formalism.REAL.Jm ε * Z * Formalism.REAL.Jm ε = Z := by
      rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    rw [h'] at h
    calc NormedSpace.exp Z * Formalism.REAL.Jm ε
        = Formalism.REAL.Jm ε * NormedSpace.exp Z * Formalism.REAL.Jm ε * Formalism.REAL.Jm ε := by rw [← h]
      _ = Formalism.REAL.Jm ε * NormedSpace.exp Z := by
        rw [Matrix.mul_assoc (Formalism.REAL.Jm ε * NormedSpace.exp Z), hJJ, Matrix.mul_one]
  have hsm : ∀ t : ℝ, ((t : ℂ) • Y) * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * ((t : ℂ) • Y) :=
    fun t => (vmstab_inK_smul hY t).2
  have hct : ∀ t : ℝ, (NormedSpace.exp ((t : ℂ) • Y))ᴴ = NormedSpace.exp (((-t : ℝ) : ℂ) • Y) := by
    intro t
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hYc, Complex.star_def, Complex.conj_ofReal,
      smul_neg, ← neg_smul, Complex.ofReal_neg]
  have hKC : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • Y) ∈ KC ε := fun t => ⟨Matrix.isUnit_exp _, hcomm _ (hsm t)⟩
  have hKC' : ∀ t : ℝ, (NormedSpace.exp ((t : ℂ) • Y))ᴴ ∈ KC ε := fun t => by
    rw [hct]
    exact hKC (-t)
  let G₀ : PiLp 2 (fun _ : Fin n × Fin n => W) := WithLp.toLp 2 G
  have hadd : ∀ t s : ℝ, vmAct τ (NormedSpace.exp (((t + s : ℝ) : ℂ) • Y)) G₀ =
      vmAct τ (NormedSpace.exp ((s : ℂ) • Y)) (vmAct τ (NormedSpace.exp ((t : ℂ) • Y)) G₀) := by
    intro t s
    rw [Complex.ofReal_add, add_smul,
      Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left _).smul_right _)]
    exact vmAct_mul τ _ _ (hmul _ (hKC' s) _ (hKC' t)) G₀
  have hd : ∀ v, HasDerivAt (fun t : ℝ => τ (NormedSpace.exp ((t : ℂ) • Y))ᴴ v) (a₀ v) 0 := by
    intro v
    have hY' : Formalism.REAL.inK ε (-Y) := by simpa using vmstab_inK_smul hY (-1)
    have := hTie (-Y) hY' v (a₀ v) (ha v)
    convert this using 1
    funext t
    rw [hct, Complex.ofReal_neg, neg_smul, smul_neg]
  let A := vmGen a₀ Y
  have hxd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => vmAct τ (NormedSpace.exp ((s : ℂ) • Y)) G₀)
      (A (vmAct τ (NormedSpace.exp ((t : ℂ) • Y)) G₀)) t := by
    intro t
    have h0 := vmAct_hasDerivAt τ h1 a₀ Y hd (vmAct τ (NormedSpace.exp ((t : ℂ) • Y)) G₀)
    have h0' : HasDerivAt (fun s : ℝ => vmAct τ (NormedSpace.exp (((t + s : ℝ) : ℂ) • Y)) G₀)
        (A (vmAct τ (NormedSpace.exp ((t : ℂ) • Y)) G₀)) ((fun s : ℝ => s - t) t) := by
      simp only [hadd, sub_self]
      exact h0
    have hh : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h3 := HasDerivAt.scomp (h := fun s : ℝ => s - t) t h0' hh
    have hfun : (fun s : ℝ => vmAct τ (NormedSpace.exp ((s : ℂ) • Y)) G₀) =
        (fun s : ℝ => vmAct τ (NormedSpace.exp (((t + s : ℝ) : ℂ) • Y)) G₀) ∘ (fun s : ℝ => s - t) := by
      funext s
      simp
    rw [hfun]
    refine h3.congr_deriv ?_
    simp
  haveI := hfd
  let S : Submodule ℂ (PiLp 2 (fun _ : Fin n × Fin n => W)) := (Vminus ε E Λ u).comap (isometryArrayLinearMap n j)
  have hA : ∀ x ∈ S, A x ∈ S := by
    intro x hx
    show isometryArrayLinearMap n j (vmGen a₀ Y x) ∈ Vminus ε E Λ u
    rw [familyArrayLinearMap_matrixUnitFamilyActionGenerator E j a₀ Y hYc ha x]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun d _ => ?_
    by_cases hcd : ε c = ε d
    · exact Submodule.smul_mem _ _ (vmstab_Vminus_stable ε E Λ u c d hcd _ hx)
    · simp [hYz c d hcd]
  have hG0 : G₀ ∈ S := hG
  have hx0 : (fun s : ℝ => vmAct τ (NormedSpace.exp ((s : ℂ) • Y)) G₀) 0 ∈ S := by
    simpa [vmAct_one τ h1] using hG0
  have hx1 := mem_submodule_of_hasDerivAt_linear_of_invariant S A hA _ hxd hx0 1
  simp only [Complex.ofReal_one, one_smul, hYk] at hx1
  refine ⟨fun q => vmAct τ k G₀ q, hx1, ?_⟩
  simp only [vmstab_conj_thE hk, vmAct_apply, inner_sum, inner_smul_right, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [hadj k (vmstab_mem_KC hk).1 w (G p)]
  congr 1
  simp only [G₀, PiLp.toLp_apply]
  ring
end GlobalTheory.SphJet
