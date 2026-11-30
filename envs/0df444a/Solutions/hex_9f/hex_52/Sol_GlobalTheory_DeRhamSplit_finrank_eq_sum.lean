-- Prove2me | solution 1 for GlobalTheory.DeRhamSplit.finrank_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:31:20.305489+00:00
-- url     : https://prove2.me/submissions/2c1962fd-f518-4e22-a36a-d39af1b0bbc3

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Theorems.hex_e5.hex_e3.Thm_GlobalTheory_DeRhamSplit_evalEmb_tmul
import Theorems.hex_d9.hex_76.Thm_GlobalTheory_DeRhamSplit_evalEmb_bijective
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
open GlobalTheory GlobalTheory.DeRhamSplit
open Module TensorProduct
variable {F K L M : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  [AddCommGroup M] [Module L M] [Module F M] [IsScalarTower F L M]
namespace GlobalTheory.DeRhamSplit
theorem _root_.solution [FiniteDimensional F K]
    (hcard : Fintype.card (K →ₐ[F] L) = finrank F K) (m : K →ₐ[F] Module.End L M)
    (W : Submodule L M) [FiniteDimensional L W] (hW : ∀ c, ∀ x ∈ W, m c x ∈ W) :
    finrank L W = ∑ τ : K →ₐ[F] L,
      finrank L ↥(W ⊓ ⨅ c : K, LinearMap.ker (m c - τ c • LinearMap.id)) := by
  classical
  have hcomm : ∀ (a : L) (c : K), Commute (Algebra.ofId L (Module.End L M) a) (m c) :=
    fun a c => Algebra.commutes a (m c)
  let Ψ : L ⊗[F] K →ₐ[L] Module.End L M :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) m hcomm
  have hΨ : ∀ a c x, Ψ (a ⊗ₜ c) x = a • m c x := by
    intro a c x
    change (Algebra.TensorProduct.lift _ _ _ (a ⊗ₜ c) : Module.End L M) x = _
    rw [Algebra.TensorProduct.lift_tmul]
    simp [Algebra.ofId_apply]
  let Φ := AlgEquiv.ofBijective _ (evalEmb_bijective hcard)
  let e : (K →ₐ[F] L) → L ⊗[F] K := fun τ => Φ.symm (Pi.single τ 1)
  have he : ∀ τ, evalEmb F K L (e τ) = Pi.single τ 1 := fun τ => Φ.apply_symm_apply _
  let E : (K →ₐ[F] L) → Submodule L M := fun τ => ⨅ c : K, LinearMap.ker (m c - τ c • LinearMap.id)
  have hE : ∀ τ x, x ∈ E τ ↔ ∀ c, m c x = τ c • x := by
    intro τ x
    simp [E, Submodule.mem_iInf, sub_eq_zero]
  have hΨW : ∀ z, ∀ x ∈ W, Ψ z x ∈ W := by
    intro z x hx
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => rw [hΨ]; exact W.smul_mem _ (hW c x hx)
    | add y z hy hz => rw [map_add]; exact W.add_mem hy hz
  have hΨE : ∀ σ, ∀ x ∈ E σ, ∀ z, Ψ z x = evalEmb F K L z σ • x := by
    intro σ x hx z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => rw [hΨ, evalEmb_tmul, (hE σ x).1 hx, mul_smul]
    | add y z hy hz => simp [map_add, hy, hz, add_smul]
  have hsum : ∑ τ, e τ = 1 := by
    apply (evalEmb_bijective hcard).1
    rw [map_sum, map_one]
    simp only [he]
    exact Finset.univ_sum_single (fun _ => (1 : L))
  have hmul : ∀ τ c, (1 ⊗ₜ c) * e τ = τ c • e τ := by
    intro τ c
    apply (evalEmb_bijective hcard).1
    rw [map_mul, map_smul, he]
    funext σ
    by_cases h : σ = τ
    · subst h; simp [evalEmb_tmul]
    · simp [Pi.single_eq_of_ne h]
  have hpE : ∀ τ x, Ψ (e τ) x ∈ E τ := by
    intro τ x
    rw [hE]
    intro c
    have := congrArg (fun z => Ψ z x) (hmul τ c)
    simpa [map_mul, map_smul, hΨ] using this
  let f : W →ₗ[L] (∀ τ, ↥(W ⊓ E τ)) := LinearMap.pi fun τ =>
    LinearMap.codRestrict _ ((Ψ (e τ)) ∘ₗ W.subtype) fun x => ⟨hΨW _ _ x.2, hpE τ _⟩
  have hf : ∀ x τ, (f x τ : M) = Ψ (e τ) x := fun _ _ => rfl
  have hbij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : (x : M) = ∑ τ, Ψ (e τ) x := by
        rw [← LinearMap.sum_apply, ← map_sum, hsum, map_one]; rfl
      apply Subtype.ext
      rw [h1]
      simp [← hf, hx]
    · intro y
      refine ⟨⟨∑ σ, (y σ : M), W.sum_mem fun σ _ => (y σ).2.1⟩, ?_⟩
      funext τ
      apply Subtype.ext
      rw [hf, map_sum, Finset.sum_eq_single τ]
      · rw [hΨE τ _ (y τ).2.2, he]; simp
      · intro σ _ h
        rw [hΨE σ _ (y σ).2.2, he]; simp [Pi.single_eq_of_ne h]
      · simp
  have : ∀ τ, FiniteDimensional L ↥(W ⊓ E τ) := fun τ =>
    Submodule.finiteDimensional_of_le inf_le_left
  rw [(LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_pi_fintype]
end GlobalTheory.DeRhamSplit
