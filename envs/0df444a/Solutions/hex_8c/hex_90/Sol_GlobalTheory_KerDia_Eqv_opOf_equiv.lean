-- Prove2me | solution 1 for GlobalTheory.KerDia.Eqv.opOf_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:02:42.276633+00:00
-- url     : https://prove2.me/submissions/b2457dad-fa93-4318-bb15-b1069bafc58e

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_22.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_ENatEq
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Theorems.hex_89.hex_23.Thm_GlobalTheory_KerDia_Eqv_detPow_ne
import Theorems.hex_00.hex_74.Thm_GlobalTheory_KerDia_Eqv_opOf_move
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_8e.hex_e6.Thm_PI_KerTens_W_key
import Theorems.hex_9a.hex_1f.Thm_PI_TwoDivisibility_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.Eqv
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 MvPolynomial
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {n : ℕ}
namespace GlobalTheory.KerDia.Eqv
theorem _root_.solution {a b : ℕ} (s' s : ι → ℤ) (cD : ι → ℂ) {G G' : VCx ι a b → ℂ} (hG : ContDiff ℂ ⊤ G) (γ : GL (Fin a) E)
    (γ' : GL (Fin b) E) (c c' : Kˣ) {ρ ρ' : ℂ} (hρ : ρ' ≠ 0)
    (h : ∀ z, ρ' * G' z = (detPow emb σ γ s')⁻¹ * detPow emb σ γ' s * σ ((c' * c⁻¹ : Kˣ) : K) * ρ *
      G (TE.mulL (matAt emb σ γ'⁻¹) (matAt emb σ γ) z))
    {x : Fr emb σ a → ℂ} {P : Pol ℂ ι a} (hP : fnOf (Gr emb σ a) 0 1 P = fun y => (∏ τ, deFr y τ ^ s' τ) * x y) (y' : Fr emb σ b) :
    ρ' * opOf emb σ s' s cD G' (trFr emb σ γ c x) y' = σ c' * (ρ * opOf emb σ s' s cD G x (GlobalTheory.Mem.Col2.frMul emb σ γ'⁻¹ y')) := by
  have key := opOf_move emb σ s' s cD hG γ γ' c _
    (fun z => ((eq_inv_mul_iff_mul_eq₀ hρ).2 (h z)).trans (mul_assoc _ _ _).symm) hP y'
  have d1 := detPow_ne emb σ γ s'
  have d2 := detPow_ne emb σ γ' s
  have c1 : σ (c : K) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀] at key
  refine mul_left_cancel₀ d2 ?_
  rw [mul_left_comm, key]
  field_simp
end GlobalTheory.KerDia.Eqv
