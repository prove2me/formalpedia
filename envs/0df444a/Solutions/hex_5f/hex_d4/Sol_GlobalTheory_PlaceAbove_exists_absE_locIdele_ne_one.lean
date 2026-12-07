-- Prove2me | solution 1 for GlobalTheory.PlaceAbove.exists_absE_locIdele_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:49.814397+00:00
-- url     : https://prove2.me/submissions/1b1d1f66-4bfe-4e9f-9df7-b04ddd958da8

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Theorems.hex_95.hex_22.Thm_GlobalTheory_PlaceAbove_valued_eq_one
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_PlaceAbove_absE_locIdele_of_unit
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_PlaceAbove_exists_sep
import Theorems.hex_08.hex_3f.Thm_GlobalTheory_PlaceAbove_nnnorm_lt_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_0c.hex_0d.Thm_GlobalTheory_Doubling_absE_ideleAt
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_e2.hex_0b.Thm_GlobalTheory_Doubling_norm_inclR
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_67.hex_2e.Thm_GlobalTheory_LFun_ideleAt_eq_prod_locIdele
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaceAbove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaceAbove
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) :
    ∃ x : (w.adicCompletion E)ˣ, absE F E (locIdele F w x) ≠ 1 := by
  classical
  obtain ⟨a, ha0, haw, hao⟩ := exists_sep (w.under (𝓞 F)) w
  have hE0 : (a : E) ≠ 0 := fun h => ha0 (by exact_mod_cast h)
  let y : (Fv F (w.under (𝓞 F)) ⊗[F] E)ˣ :=
    Units.map (inclR (F := F) (Fv F (w.under (𝓞 F)))).toMonoidHom (Units.mk0 (a : E) hE0)
  have hval : ∀ (w' : HeightOneSpectrum (𝓞 E)) (h : w'.under (𝓞 F) = w.under (𝓞 F)),
      ((Units.map (toCompl h).toMonoidHom y : (w'.adicCompletion E)ˣ) : w'.adicCompletion E) =
        algebraMap E _ (a : E) := by
    intro w' h
    show toCompl h ((1 : Fv F (w.under (𝓞 F))) ⊗ₜ[F] (a : E)) = _
    rw [toCompl_tmul, map_one, one_mul]
  have key := congrArg (absE F E) (ideleAt_eq_prod_locIdele (w.under (𝓞 F)) y)
  rw [GlobalTheory.Doubling.absE_ideleAt, map_prod] at key
  have hmem : w ∈ (Formalism.L2.Host.finite_aboveF (L := E) F (w.under (𝓞 F))).toFinset :=
    (Formalism.L2.Host.finite_aboveF (L := E) F (w.under (𝓞 F))).mem_toFinset.2 rfl
  rw [Finset.prod_eq_single_of_mem ⟨w, hmem⟩ (Finset.mem_attach _ _) (fun b _ hb => by
    have hbv : b.1.under (𝓞 F) = w.under (𝓞 F) :=
      (Formalism.L2.Host.finite_aboveF (L := E) F (w.under (𝓞 F))).mem_toFinset.1 b.2
    have hne : b.1 ≠ w := fun e => hb (Subtype.ext e)
    have hv1 := valued_eq_one b.1 a (hao b.1 hbv hne)
    refine absE_locIdele_of_unit b.1 _ ?_ ?_
    · rw [hval]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv1.le
    · rw [Units.val_inv_eq_inv_val, hval]
      refine (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ?_
      rw [map_inv₀, hv1, inv_one])] at key
  refine ⟨Units.map (toCompl (rfl : w.under (𝓞 F) = w.under (𝓞 F))).toMonoidHom y, ?_⟩
  have key' : absE F E (locIdele F w (Units.map (toCompl (rfl : w.under (𝓞 F) = w.under (𝓞 F))).toMonoidHom y)) =
      GlobalTheory.Doubling.absEv F E (w.under (𝓞 F)) y := key.symm
  rw [key']
  refine ne_of_lt ?_
  rw [GlobalTheory.Doubling.absEv_apply]
  show ‖Algebra.norm (Fv F (w.under (𝓞 F))) (inclR (F := F) (Fv F (w.under (𝓞 F))) (a : E))‖₊ < 1
  rw [GlobalTheory.Doubling.norm_inclR, ← Algebra.algebraMap_intNorm (L := E) (A := 𝓞 F) (B := 𝓞 E) a]
  refine nnnorm_lt_one _ _ ?_
  have h1 := Ideal.spanNorm_le_comap (𝓞 F) w.asIdeal (Ideal.intNorm_mem_spanNorm (𝓞 F) haw)
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def]
  exact h1
end GlobalTheory.PlaceAbove
