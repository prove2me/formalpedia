-- Prove2me | solution 1 for GlobalTheory.CMKernel.hasSigFrames_of_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:36:29.855828+00:00
-- url     : https://prove2.me/submissions/6b3e3c42-2d97-42eb-8cc1-952019de2813

import Mathlib
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamily
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesOfIsotropic
import Theorems.hex_91.hex_2d.Thm_GlobalTheory_CMKernel_W_eq_of_isotropic
import Theorems.hex_0a.hex_91.Thm_GlobalTheory_CMKernel_cokernelBound_patPoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_c9.hex_df.Thm_GlobalTheory_PointSig_conj_rt_ne
import Theorems.hex_bf.hex_8c.Thm_GlobalTheory_PointSig_hasSigFrames_of_rTau
import Theorems.hex_07.hex_33.Thm_GlobalTheory_PointSig_rTau_patPoint
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap GlobalTheory.FlatCM GlobalTheory.PointSig GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMKernel
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [hO : Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
variable (P : Point ℓ v O Λ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C)
namespace GlobalTheory.CMKernel
theorem _root_.solution (T : PAT H (Sp (𝓞 K))) {ρ : 𝓞 K} {m n : ℕ} (hT : HasType H T.t.act ρ m n)
    (τ : E →+* C) (hτ : τ (H.rt : E) = i (ρ : K)) : letI := H.starRing
    (∀ x ∈ Submodule.span C (Set.range (patPoint hv ε i T).bLie),
      ∀ y ∈ Submodule.span C (Set.range (patPoint hv ε i T).bLie), (patPoint hv ε i T).pairV x y = 0) →
    HasSigFrames (patPoint hv ε i T) H.rt τ m n := by
  letI := H.starRing
  intro h
  refine hasSigFrames_of_rTau _ (cokernelBound_patPoint hv ε i T)
    (W_eq_of_isotropic _ (cokernelBound_patPoint hv ε i T) h) H.rt τ (fun h0 => conj_rt_ne H ?_) fun χ => ?_
  · rw [← H.bar_eq]
    exact τ.injective h0
  · rw [hτ]
    exact rTau_patPoint hv ε i T hT χ
end GlobalTheory.CMKernel
