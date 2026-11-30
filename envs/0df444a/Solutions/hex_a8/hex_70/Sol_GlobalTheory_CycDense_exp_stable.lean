-- Prove2me | solution 1 for GlobalTheory.CycDense.exp_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:22:49.459788+00:00
-- url     : https://prove2.me/submissions/88a099c8-f26d-4514-beab-c998e99ba0d2

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_39.hex_75.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuadraticInequalityBoundHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ChainBound
import Theorems.hex_d1.hex_26.Thm_GlobalTheory_CycDense_chain_zero
import Theorems.hex_38.hex_7c.Thm_GlobalTheory_CycDense_sigma_add
import Theorems.hex_0d.hex_ea.Thm_GlobalTheory_CycDense_hasDerivAt_orbit
import Theorems.hex_ab.hex_c6.Thm_GlobalTheory_CycDense_act_growth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ
import Theorems.hex_49.hex_bd.Thm_Formalism_REAL_growthIter
import Theorems.hex_11.hex_e6.Thm_Formalism_REAL_pfilFacts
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.CycDense
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
private theorem exp_smul_mem_closure_cyc_of_small [CompleteSpace H] (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E)
    {u : V} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hgr : ∀ j : ℕ, ∀ w ∈ pfil ε E u j,
      act E X w ∈ pfil ε E u (j + 1) ∧ ‖act E X w‖ ≤ C * (B + j) * ‖w‖)
    {t : ℝ} (ht : 0 ≤ t) (hlt : C * t * Real.exp 1 < 1) :
    ∀ v ∈ ((cyc E u).map V.subtype).topologicalClosure,
      σ (NormedSpace.exp ((t : ℂ) • X)) v ∈ ((cyc E u).map V.subtype).topologicalClosure := by
  obtain ⟨-, -, -, -, hle, hex, -⟩ := pfilFacts (↥V) n ε E u hD.1
  set M : Submodule ℂ H := (cyc E u).map V.subtype with hM
  have hvan : ∀ y ∈ Mᗮ, ∀ x ∈ cyc E u,
      ⟪y, σ (NormedSpace.exp ((t : ℂ) • X)) (x : H)⟫_ℂ = 0 := by
    intro y hy x hx
    obtain ⟨j, hj⟩ := hex x hx
    have hmem : ∀ m : ℕ, ((act E X) ^ m) x ∈ pfil ε E u (j + m) := by
      intro m
      induction m with
      | zero => simpa using hj
      | succ m ihm =>
        rw [pow_succ', Module.End.mul_apply, ← add_assoc]
        exact (hgr (j + m) _ ihm).1
    have hnorm : ∀ m : ℕ, ‖((act E X) ^ m) x‖ ≤ C ^ m * (B + j + m) ^ m * ‖x‖ :=
      fun m => growthIter (↥V) (act E X) (pfil ε E u) B C hB hC hgr j m x hj
    have hd' : ∀ (m : ℕ) (s : ℝ), HasDerivAt
        (fun s : ℝ => ⟪y, σ (NormedSpace.exp ((s : ℂ) • X)) ((((act E X) ^ m) x : V) : H)⟫_ℂ)
        (⟪y, σ (NormedSpace.exp ((s : ℂ) • X)) ((((act E X) ^ (m + 1)) x : V) : H)⟫_ℂ) s := by
      intro m s
      have h := hasDerivAt_orbit hσ hD hX (((act E X) ^ m) x) s
      have h2 := ((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
      have e : act E X (((act E X) ^ m) x) = ((act E X) ^ (m + 1)) x := by
        rw [pow_succ', Module.End.mul_apply]
      rw [← e]
      exact h2
    have h0' : ∀ m : ℕ,
        ⟪y, σ (NormedSpace.exp (((0 : ℝ) : ℂ) • X)) ((((act E X) ^ m) x : V) : H)⟫_ℂ = 0 := by
      intro m
      rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, hσ.1.1, ContinuousLinearMap.one_apply]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem (hle _ (hmem m))) hy
    have hM' : ∀ (m : ℕ) (s : ℝ),
        ‖⟪y, σ (NormedSpace.exp ((s : ℂ) • X)) ((((act E X) ^ m) x : V) : H)⟫_ℂ‖ ≤
          (‖y‖ * ‖x‖) * (C ^ m * (B + j + m) ^ m) := by
      intro m s
      have hg : NormedSpace.exp ((s : ℂ) • X) ∈ UJset ε := expUJ n ε X hX s
      calc _ ≤ ‖y‖ * ‖σ (NormedSpace.exp ((s : ℂ) • X)) ((((act E X) ^ m) x : V) : H)‖ :=
            norm_inner_le_norm _ _
        _ = ‖y‖ * ‖((act E X) ^ m) x‖ := by rw [hσ.2.1 _ hg]; rfl
        _ ≤ ‖y‖ * (C ^ m * (B + j + m) ^ m * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hnorm m) (norm_nonneg _)
        _ = _ := by ring
    have h := chain_zero
      (fun m s => ⟪y, σ (NormedSpace.exp ((s : ℂ) • X)) ((((act E X) ^ m) x : V) : H)⟫_ℂ)
      C (B + j) (‖y‖ * ‖x‖) t hC (by positivity) ht hlt hd' h0' hM'
    simp only [pow_zero, Module.End.one_apply] at h
    exact h
  have hMM : ∀ z ∈ M, σ (NormedSpace.exp ((t : ℂ) • X)) z ∈ M.topologicalClosure := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro y hy
    exact hvan y hy x hx
  have hcl : M.topologicalClosure ≤
      M.topologicalClosure.comap (σ (NormedSpace.exp ((t : ℂ) • X))).toLinearMap :=
    Submodule.topologicalClosure_minimal M (fun z hz => hMM z hz)
      (M.isClosed_topologicalClosure.preimage (σ _).continuous)
  intro v hv
  exact hcl hv
end GlobalTheory.CycDense
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CycDense
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.CycDense
theorem _root_.solution [CompleteSpace H] (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E)
    {μ : Fin n → ℝ} {c : ℝ} {u : V} (hu : KHighest ε E μ u)
    (hfd : FiniteDimensional ℂ (kSpan ε E u)) (hc : Cas E u = (c : ℂ) • u)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    ∀ v ∈ ((cyc E u).map V.subtype).topologicalClosure,
      σ (NormedSpace.exp X) v ∈ ((cyc E u).map V.subtype).topologicalClosure := by
  obtain ⟨B, C, hB, hC, hgr⟩ := act_growth hD hu hfd hc X
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * Real.exp 1 < N := exists_nat_gt _
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (mul_nonneg hC (Real.exp_pos 1).le) hN
  have hδ : C * (1 / (N : ℝ)) * Real.exp 1 < 1 := by
    have e : C * (1 / (N : ℝ)) * Real.exp 1 = C * Real.exp 1 / N := by ring
    rw [e, div_lt_one hNpos]
    exact hN
  have hstep := exp_smul_mem_closure_cyc_of_small hσ hD hX hB hC hgr (by positivity) hδ
  have hk : ∀ k : ℕ, ∀ v ∈ ((cyc E u).map V.subtype).topologicalClosure,
      σ (NormedSpace.exp ((((k : ℝ) * (1 / (N : ℝ)) : ℝ) : ℂ) • X)) v ∈
        ((cyc E u).map V.subtype).topologicalClosure := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, hσ.1.1,
        ContinuousLinearMap.one_apply]
      exact hv
    | succ k ih =>
      intro v hv
      have e : ((k + 1 : ℕ) : ℝ) * (1 / (N : ℝ)) = (k : ℝ) * (1 / (N : ℝ)) + 1 / (N : ℝ) := by
        push_cast; ring
      rw [e, sigma_add hσ hX, ContinuousLinearMap.mul_apply]
      exact ih _ (hstep _ hv)
  intro v hv
  have h := hk N v hv
  have e : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
  rw [e, Complex.ofReal_one, one_smul] at h
  exact h
end GlobalTheory.CycDense
