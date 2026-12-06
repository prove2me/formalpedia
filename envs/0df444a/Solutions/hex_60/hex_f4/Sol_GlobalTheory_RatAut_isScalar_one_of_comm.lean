-- Prove2me | solution 1 for GlobalTheory.RatAut.isScalar_one_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:46:12.69404+00:00
-- url     : https://prove2.me/submissions/886dd081-e143-4a56-afcb-8adf9beebd11

import Mathlib
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussSumNondegenerateFiniteHermitianModuleStatement
import Definitions.hex_fc.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapNsmulComapEqAbsNormDetStatement
import Definitions.hex_e1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLatticeSelfDualFgFullIndexStatement
import Definitions.hex_41.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGaussianRealIsometryNoFixedStatement
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormulaStatement
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_c5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegralStatement
import Definitions.hex_b6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacterStatement
import Definitions.hex_4a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSubstitutionThetaHeisenbergUnitaryStatement
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPairStatement
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionInvariantRationalTarget
import Theorems.hex_9c.hex_3c.Thm_GlobalTheory_RatAut_scalar_const
import Theorems.hex_44.hex_67.Thm_GlobalTheory_RatAut_of_oi_comm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a6.hex_ab.Thm_GlobalTheory_IdemSupport_inv_mem_iff
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_23.hex_b2.Thm_GlobalTheory_RatAut_exists_isScalar
import Theorems.hex_22.hex_84.Thm_GlobalTheory_RatAut_exists_of_unitary
import Theorems.hex_e9.hex_fe.Thm_GlobalTheory_RatAut_finite_det_smul_sub_one
import Theorems.hex_d8.hex_9b.Thm_GlobalTheory_RatAut_infinite_norm_one
import Theorems.hex_86.hex_08.Thm_GlobalTheory_RatAut_isRat_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatAut
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.SplitScalar
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {η : (AE D)ˣ →* Circle} {of oi : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.RatAut
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (hη : IsEtaTilde D η) (hf : IsFinWeil ψ S T ΛS ΛT (η ^ S.rank) (η ^ T.rank) of) (hi : IsInfWeil ψ θ S T oi)
    (cS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (cT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ))
    {g : GA D S} {h : GA D T} {a b} (ha : IsRat S g a) (hb : IsRat T h⁻¹ b)
    (sa : ∀ τ, sS τ * a.map (tauE D τ) = a.map (tauE D τ) * sS τ)
    (sb : ∀ τ, sT τ * b.map (tauE D τ) = b.map (tauE D τ) * sT τ) : IsScalar ψ of oi (g, h) 1 := by
  obtain ⟨e, s, hs, H⟩ := scalar_const hψ hθ hS hT hη hf hi cS cT
  obtain ⟨t, ht, ht'⟩ := (infinite_norm_one D).exists_notMem_finite
    ((finite_det_smul_sub_one (b ⊗ₖ aᵀ)).union (finite_det_smul_sub_one
      ((1 : Matrix (Fin T.rank) (Fin T.rank) D.host.E) ⊗ₖ (1 : Matrix (Fin S.rank) (Fin S.rank) D.host.E)ᵀ)))
  rw [Set.mem_union, not_or] at ht'
  obtain ⟨k, hk, rk⟩ := exists_of_unitary T (a := t • 1) (by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, show t * star t = 1 from ht, one_smul])
  have hsm : ∀ (m : Matrix (Fin T.rank) (Fin T.rank) D.host.E) τ,
      (t • m).map (tauE D τ) = tauE D τ t • m.map (tauE D τ) := fun m τ => by
    ext i j
    exact (tauE D τ).map_mul _ _
  have hone : ∀ (n : ℕ) τ, (1 : Matrix (Fin n) (Fin n) D.host.E).map (tauE D τ) = 1 := fun n τ =>
    Matrix.map_one _ (tauE D τ).map_zero (tauE D τ).map_one
  have hh : h ∈ GQ T := (inv_mem_iff).1 hb.mem
  obtain ⟨c, hc, sc⟩ := exists_isScalar (p := (g, h)) hψ hf hi ha.mem hh
  obtain ⟨c', hc', sc'⟩ := exists_isScalar (p := (1, k⁻¹)) hψ hf hi (one_mem _) (inv_mem hk)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc ▸ one_ne_zero)
  have hc0' : c' ≠ 0 := norm_ne_zero_iff.1 (hc' ▸ one_ne_zero)
  obtain ⟨r', p', e'⟩ := H 1 k⁻¹ 1 (t • 1) (isRat_one S) (by rwa [inv_inv])
    (fun τ => by rw [hone, Matrix.mul_one, Matrix.one_mul])
    (fun τ => by rw [hsm, hone, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
    (by rw [Matrix.smul_kronecker]; exact ht'.2) c' hc0' sc'
  obtain ⟨r, p, e''⟩ := H (g * 1) (h * k⁻¹) a (t • b) (by rwa [mul_one])
    (by
      have := rk.mul hb
      rwa [Matrix.smul_mul, Matrix.one_mul, ← inv_inv k, ← _root_.mul_inv_rev] at this)
    sa (fun τ => by rw [hsm, Matrix.mul_smul, Matrix.smul_mul, sb])
    (by rw [Matrix.smul_kronecker]; exact ht'.1) (c * c') (mul_ne_zero hc0 hc0')
    (sc.mul hψ hi (of_oi_comm hψ hS hT hη hf hi) sc' (one_mem _) (inv_mem hk))
  have q' : (r' : ℂ) ≠ 0 := by exact_mod_cast p'.ne'
  have e1 : c = ((r / r' : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff q']
    refine mul_right_cancel₀ hs ?_
    rw [← e'', mul_assoc, ← e', mul_assoc]
  have e2 : r / r' = 1 := by
    rw [e1, Complex.norm_real, Real.norm_of_nonneg (div_pos p p').le] at hc
    exact hc
  rwa [e1, e2, Complex.ofReal_one] at sc
end GlobalTheory.RatAut
