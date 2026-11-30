-- Prove2me | solution 1 for GlobalTheory.Jet.Germ.exists_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:53:16.761786+00:00
-- url     : https://prove2.me/submissions/a6b3fa71-e1fc-4f02-834b-f09ffe54d03d

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraicStatement
import Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
import Theorems.hex_47.hex_6e.Thm_GlobalTheory_Jet_Germ_eword_local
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
namespace GlobalTheory.Jet.Germ
section Words
variable {n : ℕ} {ε : Fin n → Bool}
end Words
section Alg
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
end Alg
section Main
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
private theorem smoothOnG_sum_and_Eword_sum {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (φ : ι → Matrix (Fin n) (Fin n) ℂ → ℂ) (hφ : ∀ i, SmoothOnG ε (φ i)) (w : List (Fin n × Fin n)) :
    SmoothOnG ε (fun x => ∑ i ∈ s, c i * φ i x) ∧
      Eword ε w (fun x => ∑ i ∈ s, c i * φ i x) 1 = ∑ i ∈ s, c i * Eword ε w (φ i) 1 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact ⟨smooth_zero, by rw [eword_zero]⟩
  · intro j s hj ih
    have e : (fun x => ∑ i ∈ insert j s, c i * φ i x) = fun x => (∑ i ∈ s, c i * φ i x) + c j * φ j x := by
      funext x; rw [Finset.sum_insert hj, add_comm]
    rw [e, Finset.sum_insert hj]
    refine ⟨smooth_comb _ ih.1 (hφ j), ?_⟩
    rw [eword_comb ih.1 (hφ j) _ w 1 inUJ_one, ih.2, add_comm]
end Main
end GlobalTheory.Jet.Germ
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Germ
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Germ
theorem _root_.solution (W : Submodule ℂ V) [FiniteDimensional ℂ W] (F : Matrix (Fin n) (Fin n) ℂ → (H →ₗ[ℂ] H))
    (hF : ∀ g, inUJ ε g → ∀ x ∈ W.map V.subtype, F g x ∈ W.map V.subtype)
    (hs : ∀ x ∈ W.map V.subtype, ∀ y : H, SmoothOnG ε (fun g => ⟪y, F g x⟫_ℂ)) :
    ∃ J : W →ₗ[ℂ] (List (Fin n × Fin n) → V), ∀ (x : W) w, J x w ∈ W ∧
      ∀ y : H, ⟪y, (J x w : H)⟫_ℂ = Eword ε w (fun g => ⟪y, F g ((x : V) : H)⟫_ℂ) 1 := by
  classical
  let b := stdOrthonormalBasis ℂ W
  let φ : W → Fin (Module.finrank ℂ W) → Matrix (Fin n) (Fin n) ℂ → ℂ :=
    fun x i g => ⟪(((b i : W) : V) : H), F g (((x : W) : V) : H)⟫_ℂ
  have hmem : ∀ x : W, (((x : W) : V) : H) ∈ W.map V.subtype := fun x => Submodule.mem_map_of_mem x.2
  have hsm : ∀ x i, SmoothOnG ε (φ x i) := fun x i => hs _ (hmem x) _
  have hadd : ∀ (x x' : W) i, φ (x + x') i = fun g => φ x i g + 1 * φ x' i g := by
    intro x x' i; funext g; simp [φ, inner_add_right]
  have hsmul : ∀ (c : ℂ) (x : W) i, φ (c • x) i = fun g => 0 + c * φ x i g := by
    intro c x i; funext g; simp [φ, inner_smul_right]
  let J : W →ₗ[ℂ] (List (Fin n × Fin n) → V) :=
    { toFun := fun x w => ∑ i, Eword ε w (φ x i) 1 • ((b i : W) : V)
      map_add' := by
        intro x x'; funext w
        simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← add_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hadd, eword_comb (hsm x i) (hsm x' i) 1 w 1 inUJ_one, one_mul]
      map_smul' := by
        intro c x; funext w
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsmul, eword_comb smooth_zero (hsm x i) c w 1 inUJ_one, eword_zero, zero_add] }
  refine ⟨J, fun x w => ⟨?_, fun y => ?_⟩⟩
  · show ∑ i, Eword ε w (φ x i) 1 • ((b i : W) : V) ∈ W
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  · have key : ∀ g, inUJ ε g → ⟪y, F g (((x : W) : V) : H)⟫_ℂ =
        ∑ i ∈ Finset.univ, ⟪y, (((b i : W) : V) : H)⟫_ℂ * φ x i g := by
      intro g hg
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 (hF g hg _ (hmem x))
      have e2 := congrArg (fun t : W => ((t : V) : H)) (b.sum_repr' ⟨z, hz⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_mk] at e2
      rw [← hzx, Submodule.subtype_apply, ← e2, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, mul_comm]
      congr 1
      simp only [φ, Submodule.coe_inner, ← hzx, Submodule.subtype_apply]
    have hsum := (smoothOnG_sum_and_Eword_sum Finset.univ (fun i => ⟪y, (((b i : W) : V) : H)⟫_ℂ) (φ x) (hsm x) w).2
    rw [eword_local isOpen_univ (fun g _ hg => key g hg) w 1 trivial inUJ_one, hsum]
    show ⟪y, ((∑ i, Eword ε w (φ x i) 1 • ((b i : W) : V) : V) : H)⟫_ℂ = _
    simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
end GlobalTheory.Jet.Germ
