-- Prove2me | solution 1 for GlobalTheory.CMKernel.hasSigFrames_of_isGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:05:30.410482+00:00
-- url     : https://prove2.me/submissions/205d928d-bf4e-4c3c-be1b-88893a9bc27d

import Mathlib
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamily
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesOfIsotropic
import Theorems.hex_ef.hex_fe.Thm_GlobalTheory_CMKernel_isotropic_of_sum
import Theorems.hex_0a.hex_91.Thm_GlobalTheory_CMKernel_cokernelBound_patPoint
import Theorems.hex_c6.hex_26.Thm_GlobalTheory_CMKernel_isotropic_pure
import Theorems.hex_60.hex_31.Thm_GlobalTheory_CMKernel_hasSigFrames_of_isotropic
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_02.hex_98.Thm_GlobalTheory_GramAt_dims
import Theorems.hex_1f.hex_ec.Thm_GlobalTheory_GramAt_sumV_bijective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ} (X : CMObj H K ρ σ₁ p q)
    {gP : Matrix (Fin p) (Fin p) (𝓞 E)} {gQ : Matrix (Fin q) (Fin q) (𝓞 E)} (h : IsGram X gP gQ) (τ : E →+* C)
    (hτ : τ (H.rt : E) = i (ρ : K)) : letI := H.starRing
    HasSigFrames (pointB hv ε i X) H.rt τ p q ∧ HasSigFrames (pointA hv ε i X true) H.rt τ 1 0 ∧
      HasSigFrames (pointA hv ε i X false) H.rt τ 0 1 := by
  letI := H.starRing
  have iP := isotropic_pure hv ε i _ X.ρ_sq X.typeP (.inr rfl)
  have iQ := isotropic_pure hv ε i _ X.ρ_sq X.typeM (.inl rfl)
  obtain ⟨g₁, g₂, g₃⟩ := GramAt.gram_V hv ε i X h
  obtain ⟨d₁, d₂, -⟩ := GramAt.dims X
  refine ⟨hasSigFrames_of_isotropic hv ε i _ X.typeB τ hτ ?_, hasSigFrames_of_isotropic hv ε i _ X.typeP τ hτ iP,
    hasSigFrames_of_isotropic hv ε i _ X.typeM τ hτ iQ⟩
  refine isotropic_of_sum (A := pointA hv ε i X true) (A' := pointA hv ε i X false) (B := pointB hv ε i X)
    (phiVP hv ε i X) (phiVQ hv ε i X) (cokernelBound_patPoint hv ε i _) (cokernelBound_patPoint hv ε i _)
    (cokernelBound_patPoint hv ε i _) ?_ (fun a x => ⟨_, (patV_bLie (T := X.A true) hv ε i (X.lin (.inl a)) x).symm⟩)
    (fun a x => ⟨_, (patV_bLie (T := X.A false) hv ε i (X.lin (.inr a)) x).symm⟩)
    (GramAt.sumV_bijective hv ε i X).1 g₁ g₂ g₃ iP iQ
  change X.B.g = p * (X.A true).g + q * (X.A false).g
  rw [d₂, d₁, d₁]
  ring
end GlobalTheory.CMKernel
