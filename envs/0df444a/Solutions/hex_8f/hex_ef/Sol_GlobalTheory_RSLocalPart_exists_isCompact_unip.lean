-- Prove2me | solution 1 for GlobalTheory.RSLocalPart.exists_isCompact_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:45:02.365361+00:00
-- url     : https://prove2.me/submissions/4d8a0a56-1a5f-4393-af40-25bae6fe3b4c

import Mathlib
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Theorems.hex_da.hex_db.Thm_GlobalTheory_RSLocalPart_NE_le
import Theorems.hex_1d.hex_a9.Thm_GlobalTheory_RSLocalPart_det_eq_one
import Theorems.hex_cb.hex_30.Thm_GlobalTheory_RSLocalPart_exists_rat_mul_entries_mem
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_29.hex_26.Thm_GlobalTheory_IdeleCovolume_continuous_toGL
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_e8.hex_b7.Thm_GlobalTheory_Mem_VolExists_exists_compact_adele
import Theorems.hex_ae.hex_4c.Thm_GlobalTheory_MixedSignature_continuous_toGL
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_StabCompact_exists_compact_adele
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_5e.hex_1b.Thm_GlobalTheory_UnitaryFrames_continuous_toGL
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CellDec GlobalTheory.RSTheta GlobalTheory.ThetaPoisson
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
open scoped ComplexConjugate nonZeroDivisors ENNReal Pointwise ComplexOrder
open GlobalTheory GlobalTheory.RSLocalPart
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.RSLocalPart
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a : ℕ) :
    ∃ D : Set (GA E a), IsCompact D ∧ ∀ u ∈ NA E a, ∃ γ ∈ NE E a, γ * u ∈ D := by
  obtain ⟨K, hK, hc⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele E
  have hK' : IsCompact (insert 0 (insert 1 K)) := (hK.insert 1).insert 0
  have hM : IsCompact (Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin a => insert 0 (insert 1 K) :
      Set (Matrix (Fin a) (Fin a) (Ad E))) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hK'
  have hcl : Topology.IsClosedEmbedding (Subtype.val : SpecialLinearGroup (Fin a) (Ad E) → Matrix (Fin a) (Fin a) (Ad E)) :=
    (isClosed_eq (continuous_id.matrix_det) continuous_const).isClosedEmbedding_subtypeVal
  refine ⟨_, (hcl.isCompact_preimage hM).image SpecialLinearGroup.continuous_toGL, fun u hu => ?_⟩
  obtain ⟨γ, hγ, h⟩ := exists_rat_mul_entries_mem hc hu a
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨h1, h2⟩ := (GlobalTheory.SmGL.mem_unipB _).1 (mul_mem (NE_le hγ) hu)
  refine ⟨⟨(γ * u).val, det_eq_one (mul_mem (NE_le hγ) hu)⟩, fun i _ j _ => ?_, Units.ext rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact .inr (.inr (h i j hij j.2))
  · exact .inr (.inl (h2 i))
  · exact .inl (h1 i j hij)
end GlobalTheory.RSLocalPart
