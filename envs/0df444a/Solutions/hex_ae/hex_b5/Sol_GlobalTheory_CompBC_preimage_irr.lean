-- Prove2me | solution 1 for GlobalTheory.CompBC.preimage_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:47:13.982713+00:00
-- url     : https://prove2.me/submissions/6d9fb3aa-48a1-48df-b903-1e6fd7b98d54

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_87.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComplexModelsComponentsIsometriesDegre
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_89.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldBaseChangePullbackStatement
import Definitions.hex_42.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValues
import Theorems.hex_25.hex_ce.Thm_GlobalTheory_CompBC_fib_irr
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CompBC_surj_open
import Theorems.hex_82.hex_27.Thm_GlobalTheory_CompBC_isDomain_tensor_alg
import Theorems.hex_b9.hex_21.Thm_GlobalTheory_CompBC_isPullback_pF
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_CompBC_kap_closed
import Theorems.hex_23.hex_8c.Thm_GlobalTheory_CompBC_finite_incF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompBC
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l}
namespace GlobalTheory.CompBC
theorem _root_.solution (hle : c.F ≤ c'.F) (hac : FnAlgClosed Xo c) (Z : Comp Xo c) :
    IsIrreducible (pF Xo hle ⁻¹' (Z : Set (Xo.XF c))) := by
  letI : Algebra c.F c'.F := (incF c c' hle).toAlgebra
  haveI : Module.Finite c.F c'.F := finite_incF hle
  have hP : IsPullback (pF Xo hle) (pullback.snd Xo.s (spMap (IntermediateField.inclusion c'.le).toRingHom))
      (strK (Xo := Xo) (c := c)) (Spec.map (CommRingCat.ofHom (algebraMap c.F c'.F))) := isPullback_pF hle
  obtain ⟨hs, ho⟩ := surj_open c.F c'.F _ _ _ _ _ hP
  have hZ : (Z : Set (Xo.XF c)) = closure {genPt Z} := by
    rw [genPt, IsIrreducible.genericPoint_closure_eq, (isClosed_of_mem_irreducibleComponents _ Z.2).closure_eq]
  have hdom : IsDomain (kap Z ⊗[c.F] c'.F) := isDomain_tensor_alg (kap_closed hac Z)
  have hpre := fib_irr c.F c'.F _ _ _ _ _ hP (genPt Z) hdom
  rw [hZ, ho.preimage_closure_eq_closure_preimage (pF Xo hle).continuous]
  refine IsIrreducible.closure ⟨?_, hpre⟩
  obtain ⟨x, hx⟩ := hs (genPt Z)
  exact ⟨x, hx⟩
end GlobalTheory.CompBC
