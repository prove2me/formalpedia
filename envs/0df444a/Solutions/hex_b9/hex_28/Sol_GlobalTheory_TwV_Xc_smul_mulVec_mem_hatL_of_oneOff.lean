-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.smul_mulVec_mem_hatL_of_oneOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:46:15.730379+00:00
-- url     : https://prove2.me/submissions/f9398578-fa64-45fb-aa8c-1aef0f051648

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_dc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsFurther
import Definitions.hex_51.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicLatticeSmulMemOfAgreeAwayFromPlace
import Theorems.hex_a1.hex_21.Thm_GlobalTheory_TwV_Xc_exists_nsmul_mulVec_mem_hatL
import Theorems.hex_2d.hex_4f.Thm_GlobalTheory_TwV_Xc_exists_pow_div_mem
import Theorems.hex_14.hex_fc.Thm_GlobalTheory_TwV_Xc_inclE_algebraMap
import Theorems.hex_01.hex_50.Thm_GlobalTheory_TwV_Xc_prV_inclE
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9e.hex_0d.Thm_GlobalTheory_LatticeStabLocal_mem_latS_adele_iff
import Theorems.hex_bb.hex_5f.Thm_GlobalTheory_LatticeStabLocal_prV_mulVec
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
open Matrix
namespace GlobalTheory.TwV.Xc
theorem _root_.solution {N : ℕ} (Lb : Submodule (𝓞 E) (Fin N → E)) (hfin : Module.Finite (𝓞 E) Lb)
    (hspan : Submodule.span E (Lb : Set (Fin N → E)) = ⊤) (w : HeightOneSpectrum (𝓞 F))
    (K : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) (hK : ∀ w', w' ≠ w → K.map (prV (E := E) w') = 1) :
    ∃ m : ℕ, ∀ c : 𝓞 F, c ∈ w.asIdeal ^ m → ∀ u ∈ Formalism.L2.Herm.hatL (F := F) Lb,
      inclE (F := F) 𝔸 (algebraMap F E (c : F)) • (K *ᵥ u) ∈ Formalism.L2.Herm.hatL (F := F) Lb := by
  haveI := hfin
  obtain ⟨D, hD, hDK⟩ := exists_nsmul_mulVec_mem_hatL Lb hfin hspan K
  obtain ⟨m, hm⟩ := exists_pow_div_mem w hD
  refine ⟨m, fun c hc u hu => ?_⟩
  have hu' := (GlobalTheory.LatticeStabLocal.mem_latS_adele_iff Lb u).1 hu
  have hy' := (GlobalTheory.LatticeStabLocal.mem_latS_adele_iff Lb _).1 (hDK u hu)
  have hcE : IsIntegral ℤ (algebraMap F E (c : F)) := c.2.map (algebraMap F E).toIntAlgHom
  refine (GlobalTheory.LatticeStabLocal.mem_latS_adele_iff Lb _).2 fun v => ?_
  by_cases hv : v = w
  · subst hv
    set t := algebraMap F (v.adicCompletion F) (c : F) / (D : v.adicCompletion F)
    have ht : t ∈ v.adicCompletionIntegers F := hm c hc
    have hDw : (D : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
    have e1 : (fun i => prV (E := E) v ((inclE (F := F) 𝔸 (algebraMap F E (c : F)) • (K *ᵥ u)) i)) =
        (⟨(1 : E) ⊗ₜ[F] t, Subring.subset_closure (Or.inr ⟨⟨t, ht⟩, rfl⟩)⟩ :
          tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) •
        (fun i => prV (E := E) v ((D • (K *ᵥ u)) i)) := by
      funext i
      show _ = ((1 : E) ⊗ₜ[F] t) * prV (E := E) v ((D • (K *ᵥ u)) i)
      rw [Pi.smul_apply, smul_eq_mul, map_mul, prV_inclE, inclE_algebraMap, Pi.smul_apply, map_nsmul,
        nsmul_eq_mul, ← mul_assoc]
      congr 1
      rw [Algebra.TensorProduct.natCast_def', Algebra.TensorProduct.tmul_mul_tmul, one_mul, div_mul_cancel₀ _ hDw]
    rw [e1]
    exact Submodule.smul_mem _ _ (hy' v)
  · have e1 : (fun i => prV (E := E) v ((inclE (F := F) 𝔸 (algebraMap F E (c : F)) • (K *ᵥ u)) i)) =
        (⟨inclE (F := F) (v.adicCompletion F) (algebraMap F E (c : F)),
          Subring.subset_closure (Or.inl ⟨⟨_, ⟨⟨_, hcE⟩, rfl⟩⟩, rfl⟩)⟩ :
          tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring) •
        (fun i => prV (E := E) v (u i)) := by
      funext i
      show _ = inclE (F := F) (v.adicCompletion F) (algebraMap F E (c : F)) * prV (E := E) v (u i)
      rw [Pi.smul_apply, smul_eq_mul, map_mul, prV_inclE]
      congr 1
      have h2 := congrFun (GlobalTheory.LatticeStabLocal.prV_mulVec v K u) i
      rw [h2, hK v hv, Matrix.one_mulVec]
    rw [e1]
    exact Submodule.smul_mem _ _ (hu' v)
end GlobalTheory.TwV.Xc
