-- Prove2me | solution 1 for GlobalTheory.FlagEmb.EigSpread.lift_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:08:31.217279+00:00
-- url     : https://prove2.me/submissions/ae839ea3-1952-4f25-a2e2-3584021bca5c

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_06.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasisStatement
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_cf.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenImmersionSpMapOfIsDiscreteValuationRing
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_60.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearImage
import Theorems.hex_da.hex_02.Thm_GlobalTheory_FlagEmb_EigSpread_eig_single
import Theorems.hex_6a.hex_d7.Thm_GlobalTheory_FlagEmb_EigSpread_eig_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open ReciprocityTheory.ChartRestriction.G.PullbackSections (IsEigV)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.EigSpread
variable {K O ι : Type} [Field K] [CommRing O] [Fintype ι] {χ : ι → O →+* K}
  {R M : Type} [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M] {ρ : O →+* Module.End R M}
  {k N : Type} [Field k] [Algebra K k] [AddCommGroup N] [Module k N] {ρ' : O →+* Module.End k N}
  {φ : R →+* k} (f : M →ₛₗ[φ] N)
namespace GlobalTheory.FlagEmb.EigSpread
theorem _root_.solution (hs : Splits χ) (hφ : ∀ y, φ (algebraMap K R y) = algebraMap K k y)
    (hρ : ∀ a m, f (ρ a m) = ρ' a (f m)) (hk : ∀ y : k, ∃ r s, φ s ≠ 0 ∧ φ s * y = φ r) {n : ℕ}
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin n) k N) (hb : ∀ i, f (b i) = b' i) {τ : ι} {w : N}
    (hw : IsEigV ρ' (χ τ) w) : ∃ (u : M) (s : kˣ), IsEigV ρ (χ τ) u ∧ f u = s • w := by
  classical
  choose r s hs0 hrs using fun i => hk (b'.repr w i)
  let w₀ : M := ∑ i, ((∏ j ∈ Finset.univ.erase i, s j) * r i) • b i
  have h0 : φ (∏ j, s j) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  have e : f w₀ = φ (∏ j, s j) • w := by
    conv_rhs => rw [← b'.sum_repr w, Finset.smul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, hb, smul_smul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hrs]
  obtain ⟨mm, h1, h2⟩ := (hs R M ρ).1 w₀
  have hw' : IsEigV ρ' (χ τ) (φ (∏ j, s j) • w) := fun a => by rw [map_smul, hw, smul_comm]
  have e' := (hs k N ρ').2 (fun τ' => f (mm τ')) (Pi.single τ _) (fun τ' => eig_map f hφ hρ (h1 τ'))
    (eig_single hw') (by rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _), ← map_sum, h2, e])
  exact ⟨mm τ, Units.mk0 _ h0, h1 τ, (congrFun e' τ).trans (Pi.single_eq_same _ _)⟩
end GlobalTheory.FlagEmb.EigSpread
