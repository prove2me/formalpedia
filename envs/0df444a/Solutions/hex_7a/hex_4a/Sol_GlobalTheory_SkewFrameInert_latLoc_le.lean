-- Prove2me | solution 1 for GlobalTheory.SkewFrameInert.latLoc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:04.855722+00:00
-- url     : https://prove2.me/submissions/85e6e6d6-fd7b-4d19-901b-6b39732e7191

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSig
import Definitions.hex_45.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceSeesawWScalarFrame
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_43.hex_44.Thm_GlobalTheory_LFun_InertChart_mem_latLoc_iff
import Theorems.hex_36.hex_f6.Thm_GlobalTheory_LocalConjugacy_mem_latLoc_iff
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.InertCoord
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SkewFrameInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.SkewFrameInert
theorem _root_.solution (hw : Formalism.UG.IsInertAt F E v w) (h : w.under (𝓞 F) = v) {n : ℕ}
    {L L' : Submodule (𝓞 E) (Fin n → E)} {t : 𝓞 E} (ht : t ∉ w.asIdeal) (hL : ∀ y ∈ L, t • y ∈ L') :
    latLoc F L v ≤ latLoc F L' v := by
  have key : GlobalTheory.LFun.latAt w L ≤ GlobalTheory.LFun.latAt w L' := by
    unfold GlobalTheory.LFun.latAt
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have htx := hL x hx
    have hv : Valued.v (algebraMap E (w.adicCompletion E) (t : E)) = 1 := by
      have e1 := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) (t : E)
      refine e1.trans ?_
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := E) w).2 ht
    have hne : algebraMap E (w.adicCompletion E) (t : E) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv
      exact zero_ne_one hv
    have hu : (algebraMap E (w.adicCompletion E) (t : E))⁻¹ ∈ w.adicCompletionIntegers E := by
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv, inv_one]
    have heq : (fun i => algebraMap E (w.adicCompletion E) (x i)) = (⟨_, hu⟩ : Formalism.UG.Ov E w) •
        (fun i => algebraMap E (w.adicCompletion E) ((t • x) i)) := by
      funext i
      have hc : ((t • x) i : E) = (t : E) * x i := rfl
      show _ = (algebraMap E (w.adicCompletion E) (t : E))⁻¹ * algebraMap E (w.adicCompletion E) ((t • x) i)
      rw [hc, map_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [SetLike.mem_coe]
    show (fun i => algebraMap E (w.adicCompletion E) (x i)) ∈ _
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t • x, htx, rfl⟩)
  intro y hy
  rw [GlobalTheory.LFun.InertChart.mem_latLoc_iff (L := L) hw h] at hy
  rw [GlobalTheory.LFun.InertChart.mem_latLoc_iff (L := L') hw h]
  exact key hy
end GlobalTheory.SkewFrameInert
