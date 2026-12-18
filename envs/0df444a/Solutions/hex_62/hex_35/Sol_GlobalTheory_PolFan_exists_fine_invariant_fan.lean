-- Prove2me | solution 1 for GlobalTheory.PolFan.exists_fine_invariant_fan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:58:10.023706+00:00
-- url     : https://prove2.me/submissions/cda1dd9b-0883-4745-8e70-82d6686e4917

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_35.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPolyhedralCoverBalancedFormsCMFieldStatement
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCmStatement
import Definitions.hex_0b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarisationBaseFunctionPropertiesStatement
import Definitions.hex_8f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteRationalPolyhedralCellsUptoAutStatement
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothProjectiveRefinementPolyFanStatement
import Definitions.hex_d0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransferStatement
import Definitions.hex_2c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearOnIsFineOfLinearOnPolarisationBaseFunctionStatement
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_7c.Thm_GlobalTheory_PolFan_baseFun_twist
import Theorems.hex_14.hex_95.Thm_GlobalTheory_PolFan_fineDen_pos
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_8c.hex_d2.Thm_GlobalTheory_T_dominatesLinearFormsOnBalancedForms_cm
import Theorems.hex_07.hex_3d.Thm_GlobalTheory_T_exists_finite_rational_polyhedral_cells_upto_aut
import Theorems.hex_9b.hex_0b.Thm_GlobalTheory_T_exists_homogeneous_positive_polFan_extension
import Theorems.hex_b2.hex_56.Thm_GlobalTheory_T_exists_invariant_smoothProjective_refinement_polyFan
import Theorems.hex_93.hex_95.Thm_GlobalTheory_T_hasPolyhedralCover_balancedForms_CMField
import Theorems.hex_f7.hex_32.Thm_GlobalTheory_T_linearOn_isFine_of_linearOn_polarisationBaseFunction
import Theorems.hex_65.hex_7a.Thm_GlobalTheory_T_polarisationBaseFunction_properties
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan
namespace GlobalTheory.PolFan
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {g q : ℕ} {φs : InvFun ℤ}
    (hφ : IsPolFan (id : ℤ → ℤ) g φs) (hq : Module.finrank ℚ E * q ≤ g) (𝒩 : Finset ℕ) (h𝒩 : ∀ N ∈ 𝒩, 1 ≤ N) :
    ∃ φ' : InvFun (𝓞 E), IsPolFan H.bar q φ' ∧ NoSelfInt H.bar q φ' ∧ IsTwInv H φ' ∧ IsPosFn H φ' ∧
      (∀ (n k : ℕ) (B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ), φ'.toFun n (fun a b => k * B a b) = k * φ'.toFun n B) ∧
      ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X],
        Module.finrank (𝓞 E) X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCone H.bar φ' γ →
          (restr (𝓞 E) φs).LinearOn γ ∧ ∀ N ∈ 𝒩, IsFine N γ := by
  classical

  have hpoly : IsPolyFan H.bar q (baseFun (𝓞 E) (fineDen g (𝒩.image (· - 1))) φs (𝒩.image (· - 1))) := by
    intro X _ _ _ _ hX
    obtain ⟨h1, h2, h3, h4⟩ := GlobalTheory.T.polarisationBaseFunction_properties E H g q φs (𝒩.image (· - 1)) X hφ hq hX
    exact ⟨h1, h2, h3, h4, GlobalTheory.T.exists_finite_rational_polyhedral_cells_upto_aut E H g q φs (𝒩.image (· - 1)) X hφ hq hX (GlobalTheory.T.hasPolyhedralCover_balancedForms_CMField E H X)⟩
  have htw : IsTwInv H (baseFun (𝓞 E) (fineDen g (𝒩.image (· - 1))) φs (𝒩.image (· - 1))) := by
    intro σ _ n B
    exact baseFun_twist _ _ _ σ n B
  have hdom : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X],
      Dominates H.bar X := by
    intro X _ _ _ _
    exact GlobalTheory.T.dominatesLinearFormsOnBalancedForms_cm E H X
  obtain ⟨φ', h1, h2, h3, hlin⟩ := GlobalTheory.T.exists_invariant_smoothProjective_refinement_polyFan E H q _ hdom hpoly htw
  obtain ⟨φ'', k1, k2, k3, k4, k5, kcone⟩ := GlobalTheory.T.exists_homogeneous_positive_polFan_extension E H q φ' h1 h2 h3
  refine ⟨φ'', k1, k2, k3, k4, k5, ?_⟩
  intro X _ _ _ _ hX m γ hγ
  have hc : IsCone H.bar φ' γ := kcone X hX m γ hγ
  obtain ⟨hr, hf⟩ := GlobalTheory.T.linearOn_isFine_of_linearOn_polarisationBaseFunction E H g q (fineDen g (𝒩.image (· - 1))) φs (𝒩.image (· - 1)) X
    (fineDen_pos g _) hφ hq hX m γ hc.mem hc.nonneg (hlin X hX m γ hc)
  refine ⟨hr, fun N hN => ?_⟩
  have hfN := hf (N - 1) (Finset.mem_image_of_mem _ hN)
  rwa [Nat.sub_add_cancel (h𝒩 N hN)] at hfN
end GlobalTheory.PolFan
