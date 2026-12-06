-- Prove2me | solution 1 for GlobalTheory.EisMidHtScale.finite_mulSupport_normFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:14.034006+00:00
-- url     : https://prove2.me/submissions/c3579f6d-fb04-4b79-b5e7-d67725078932

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_EisMidHtScale_eventually_nnnorm_norm_le_one
import Theorems.hex_ce.hex_81.Thm_GlobalTheory_EisMidHtScale_compFin_adVec
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_AdelicU_SelfDual_eventually_latLoc_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_Doubling_absEw_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.EisMidHtScale
open GlobalTheory.Doubling (absEv absEw absE_apply absEv_apply absEw_apply unitFin unitInf finite_mulSupport_absEv absE_inclR)
open GlobalTheory.EisMidHt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.EisMidHtScale
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) (z : Fin n → E)
    (hz : z ≠ 0) :
    (Function.mulSupport fun v => GlobalTheory.EisMidHt.normFin F L v (fun i => compFin F E v (adVec F z i))).Finite := by
  obtain ⟨i0, hi0⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz (funext h)
  haveI := hL
  haveI := isLattice_stdLattice (E := E) (n := n)
  have hev : ∀ᶠ v in cofinite, GlobalTheory.EisMidHt.normFin F L v (fun i => compFin F E v (adVec F z i)) = 1 := by
    filter_upwards [eventually_latLoc_eq F L (stdLattice E n),
      eventually_all.2 fun i => eventually_one_tmul_mem_intLoc (F := F) (z i),
      eventually_one_tmul_mem_intLoc (F := F) (z i0)⁻¹, eventually_nnnorm_norm_le_one (F := F) (E := E)]
      with v h1 h2 h3 h4
    have hu : (fun i => compFin F E v (adVec F z i)) = fun i => (1 : Fv F v) ⊗ₜ[F] z i :=
      funext fun i => compFin_adVec v z i
    rw [hu]
    refine IsLeast.csInf_eq ⟨⟨1, ?_, (map_one _).symm⟩, ?_⟩
    · rw [inv_one, Units.val_one, one_smul, h1, mem_latLoc_stdLattice]
      exact h2
    · rintro _ ⟨l, hl, rfl⟩
      rw [h1, mem_latLoc_stdLattice] at hl
      have h5 : ((l⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) ∈ intLoc F E v := by
        have := mul_mem (hl i0) h3
        convert this using 1
        rw [Pi.smul_apply, smul_eq_mul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_inv_cancel₀ hi0, ← Algebra.TensorProduct.one_def, mul_one]
      have h6 : absEv F E v l⁻¹ ≤ 1 := (absEv_apply _ _).trans_le (h4 _ h5)
      have e : absEv F E v l * absEv F E v l⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact e.symm.le.trans (mul_le_of_le_one_right' h6)
  exact Filter.eventually_cofinite.1 hev
end GlobalTheory.EisMidHtScale
