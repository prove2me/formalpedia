-- Prove2me | solution 1 for GlobalTheory.UnrTate.mem_locId_of_count_le_ordAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:36.003392+00:00
-- url     : https://prove2.me/submissions/99c66ff9-795c-4e89-99f2-d2eb13ad7923

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalIdealOfCountLeOrder
import Theorems.hex_be.hex_ea.Thm_GlobalTheory_UnrTate_one_tmul_mem_locId
import Theorems.hex_50.hex_77.Thm_GlobalTheory_UnrTate_val_le_of_mem_locId
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_0c.hex_a3.Thm_GlobalTheory_AdelicU_exists_sub_mem_intLoc
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_BaseIdeleTriv_mem_aboveF
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_Mem_EtaExt_mem_aboveF
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_8e.hex_27.Thm_GlobalTheory_UnrTate_valAt_of_under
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
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrTate
theorem _root_.solution (v : Pl F) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) (h𝔞 : 𝔞 ≠ 0)
    (x : (Fv F v ⊗[F] E)ˣ)
    (hx : ∀ w ∈ Formalism.L2.Host.aboveF (L := E) F v, FractionalIdeal.count E w 𝔞 ≤ ordAt v w x) :
    (x : Fv F v ⊗[F] E) ∈ GlobalTheory.SnMass.locId v 𝔞 := by
  obtain ⟨a, ha0, ha⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger h𝔞
  set b : E := algebraMap (𝓞 E) E a with hb
  have hb0 : b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 ha0
  obtain ⟨x0, hx0⟩ := exists_sub_mem_intLoc v (((1 : Fv F v) ⊗ₜ[F] b⁻¹) * (x : Fv F v ⊗[F] E))
  have hmul : ∀ y ∈ intLoc F E v, ((1 : Fv F v) ⊗ₜ[F] b) * y ∈ GlobalTheory.SnMass.locId v 𝔞 := by
    intro y hy
    refine intLoc_induction (p := fun y => ((1 : Fv F v) ⊗ₜ[F] b) * y ∈ GlobalTheory.SnMass.locId v 𝔞)
      (fun c hc o => ?_) (by rw [mul_zero]; exact zero_mem _)
      (fun y z hy hz => by rw [mul_add]; exact add_mem hy hz) (fun y hy => by rw [mul_neg]; exact neg_mem hy) hy
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    refine AddSubgroup.subset_closure ⟨c, hc, b * o, ?_, rfl⟩
    have : (o : 𝓞 E) • b ∈ 𝔞 := Submodule.smul_mem _ o ha
    rwa [Algebra.smul_def, mul_comm] at this
  have hd : (x : Fv F v ⊗[F] E) - (1 : Fv F v) ⊗ₜ[F] (b * x0) ∈ GlobalTheory.SnMass.locId v 𝔞 := by
    have := hmul _ hx0
    convert this using 1
    rw [mul_sub, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_inv_cancel₀ hb0, ← Algebra.TensorProduct.one_def, one_mul]
  have hz : (1 : Fv F v) ⊗ₜ[F] (b * x0) ∈ GlobalTheory.SnMass.locId v 𝔞 := by
    refine one_tmul_mem_locId h𝔞 _ fun w hw => ?_
    have e1 : w.valuation E (b * x0) = Valued.v (toCompl hw ((1 : Fv F v) ⊗ₜ[F] (b * x0))) := by
      rw [toCompl_tmul, map_one, one_mul]
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).symm
    have e2 : Valued.v (toCompl hw (x : Fv F v ⊗[F] E)) ≤ WithZero.exp (-FractionalIdeal.count E w 𝔞) := by
      rw [← valAt_of_under hw, valAt_eq_exp, WithZero.exp_le_exp, neg_le_neg_iff]
      exact hx w (GlobalTheory.LFun.mem_aboveF.2 hw)
    have e3 := val_le_of_mem_locId hw hd
    rw [e1, show (1 : Fv F v) ⊗ₜ[F] (b * x0) =
      (x : Fv F v ⊗[F] E) - ((x : Fv F v ⊗[F] E) - (1 : Fv F v) ⊗ₜ[F] (b * x0)) by abel, map_sub]
    exact (Valuation.map_sub _ _ _).trans (max_le e2 e3)
  have := add_mem hd hz
  rwa [sub_add_cancel] at this
end GlobalTheory.UnrTate
