-- Prove2me | solution 1 for GlobalTheory.VacShiftB.smul_y_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:11:17.761404+00:00
-- url     : https://prove2.me/submissions/129980f6-203d-4fbb-b625-98117caeefdb

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
import Definitions.hex_70.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocalIdealMem
import Theorems.hex_54.hex_5c.Thm_GlobalTheory_VacShiftB_form_swap_herm
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_b9.hex_9f.Thm_GlobalTheory_AdaptedPlaneIdeal_form_smul_left
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SgSpan_form_add_right
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right
import Theorems.hex_4a.hex_82.Thm_GlobalTheory_SkewPlaneIdeal_form_add_right
import Theorems.hex_57.hex_3f.Thm_GlobalTheory_SkewPlaneIdeal_form_smul_left
import Theorems.hex_9d.hex_f4.Thm_GlobalTheory_SkewPlaneIdeal_form_smul_right
import Theorems.hex_cb.hex_69.Thm_GlobalTheory_SplitUnitary_form_add_right
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_VacShift_form_add_right
import Theorems.hex_bd.hex_8c.Thm_GlobalTheory_VacShift_form_smul_left
import Theorems.hex_d9.hex_a9.Thm_GlobalTheory_VacShift_form_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open scoped Classical
open scoped GlobalTheory.VacAny
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.VacShiftB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.VacShiftB
theorem _root_.solution {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {n n₁ : ℕ} {V : Spc F E n}
    {V₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ} (hV : V.IsHerm σ B r s)
    (hH : H.IsAdapted σ B V V₁ i₀ i₁) {p : E} (hp : p ∈ H.𝔟⁻¹) : σ p • H.y ∈ V.L := by
  by_cases h0 : H.𝔟 = 0
  · rw [h0, inv_zero, FractionalIdeal.mem_zero_iff] at hp
    rw [hp, map_zero, zero_smul]
    exact V.L.zero_mem
  refine (hV.dual _).2 fun x hx => ?_
  obtain ⟨s, t, u, hs, -, -, rfl⟩ := hH.split x hx
  have hs' : s ∈ H.𝔟 := (hH.ideal s).2 hs
  have hyx : form σ V.J H.y H.x = 1 := by rw [form_swap_herm hσ _ hV.herm, hH.xy, map_one]
  have hyι : form σ V.J H.y (H.ι *ᵥ u) = 0 := by
    rw [form_swap_herm hσ _ hV.herm, (hH.orth u).2, map_zero]
  have e : form σ V.J (σ p • H.y) (s • H.x + H.ι *ᵥ u + t • H.y) = σ (p * s) := by
    rw [GlobalTheory.VacShift.form_smul_left, GlobalTheory.VacShift.form_add_right, GlobalTheory.VacShift.form_add_right,
      GlobalTheory.VacShift.form_smul_right, GlobalTheory.VacShift.form_smul_right, hyx, hyι, hH.yy, map_mul]
    ring
  have hmem : p * s ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    have h2 := FractionalIdeal.mul_mem_mul hp hs'
    rwa [inv_mul_cancel₀ h0] at h2
  obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  rw [e, ← ho]
  exact (o.isIntegral_coe).map (σ : E →+* E).toIntAlgHom
end GlobalTheory.VacShiftB
