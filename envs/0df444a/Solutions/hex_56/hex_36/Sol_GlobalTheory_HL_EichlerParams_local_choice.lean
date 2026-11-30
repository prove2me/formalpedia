-- Prove2me | solution 1 for GlobalTheory.HL.EichlerParams.local_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:16.884079+00:00
-- url     : https://prove2.me/submissions/730ab1e7-ca56-46f0-999b-4c71ea1ff756

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerIsometry
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfQuad
import Definitions.hex_f7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationAdditiveQuadraticExtensionStatement
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemCoord
import Definitions.hex_6a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulIntegral
import Definitions.hex_fc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianSymplecticBasisLocalExtension
import Theorems.hex_27.hex_79.Thm_GlobalTheory_HL_EichlerParams_sm_add
import Theorems.hex_16.hex_13.Thm_GlobalTheory_HL_EichlerParams_sm_sub
import Theorems.hex_f1.hex_51.Thm_GlobalTheory_HL_EichlerParams_sm_mul
import Theorems.hex_19.hex_ea.Thm_GlobalTheory_HL_EichlerParams_sm_of_eq
import Theorems.hex_c4.hex_09.Thm_GlobalTheory_HL_EichlerParams_sm_sum
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_HL_EichlerParams_hf_sm
import Theorems.hex_26.hex_3b.Thm_GlobalTheory_HL_EichlerParams_hf_add_l
import Theorems.hex_e2.hex_07.Thm_GlobalTheory_HL_EichlerParams_hf_add_r
import Theorems.hex_d4.hex_08.Thm_GlobalTheory_HL_EichlerParams_hf_sub_l
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e3.hex_8a.Thm_GlobalTheory_HL_Eichler_hf_add_r
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_HL_Eichler_hf_sub_l
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory.HL.SAN
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.EichlerParams
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
variable {R : Type} [CommRing R] [Algebra K R] [TopologicalSpace R]
variable (L : LocE K R)
namespace GlobalTheory.HL.EichlerParams
theorem _root_.solution {N r : ℕ} (Hm : Matrix (Fin N) (Fin N) R) (X Y : Fin r → Fin N → R)
    (T : Finset (Fin r)) (up : Fin N → R)
    (horth : ∀ a ∈ T, hf L Hm up (X a) = 0 ∧ hf L Hm up (Y a) = 0)
    {e d' : K} (he : e ∈ 𝒪[K]) (he0 : e ≠ 0) (hd' : d' ∈ 𝒪[K])
    (bH : ∀ i j, Sm L e⁻¹ (Hm i j)) (bX : ∀ a j, Sm L e⁻¹ (X a j)) (bY : ∀ a j, Sm L e⁻¹ (Y a j))
    (bu : ∀ j, Sm L e⁻¹ (up j)) (v : Fin N → R) (hv : ∀ j, Sm L (2 * d' * e ^ 5) (v j - up j)) :
    (∀ j, Sm L (2 * d') (piL L Hm X Y T v j - up j)) ∧
      Sm L (2 * d') (hf L Hm (piL L Hm X Y T v) (piL L Hm X Y T v) - hf L Hm up up) := by
  have h2 : (2 : K) ∈ 𝒪[K] := by simpa using (𝒪[K]).natCast_mem 2
  have hv' : ∀ a ∈ T, hf L Hm v (Y a) = hf L Hm (v - up) (Y a) ∧
      hf L Hm v (X a) = hf L Hm (v - up) (X a) := by
    intro a ha
    rw [hf_sub_l, hf_sub_l, (horth a ha).1, (horth a ha).2, sub_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  have hmv : ∀ j, Sm L (2 * d' * e ^ 5) ((v - up) j) := fun j => by simpa using hv j
  have hm' : ∀ j, Sm L (2 * d' * e ^ 2) (piL L Hm X Y T v j - up j) := by
    intro j
    have e1 : piL L Hm X Y T v j - up j = (v j - up j) -
        ∑ a ∈ T, (hf L Hm (v - up) (Y a) * X a j + hf L Hm (v - up) (X a) * Y a j) := by
      simp only [piL]
      rw [Finset.sum_congr rfl (fun a ha => by rw [(hv' a ha).1, (hv' a ha).2])]
      ring
    rw [e1]
    refine sm_sub L (sm_of_eq L (hv j) (by ring) (pow_mem he 3)) (sm_sum L _ _ fun a _ => ?_)
    have hk : 2 * d' * e ^ 5 * e⁻¹ * e⁻¹ * e⁻¹ = 2 * d' * e ^ 2 * 1 := by field_simp
    exact sm_add L
      (sm_of_eq L (sm_mul L (hf_sm L hmv bH (bY a)) (bX a j)) hk (𝒪[K]).one_mem)
      (sm_of_eq L (sm_mul L (hf_sm L hmv bH (bX a)) (bY a j)) hk (𝒪[K]).one_mem)
  refine ⟨fun j => sm_of_eq L (hm' j) (by ring) (pow_mem he 2), ?_⟩
  set m' : Fin N → R := fun j => piL L Hm X Y T v j - up j with hm'def
  have hpv : piL L Hm X Y T v = up + m' := by funext j; simp [m']
  have hm'' : ∀ j, Sm L (2 * d' * e ^ 2) (m' j) := hm'
  rw [hpv, hf_add_l, hf_add_r, hf_add_r]
  have e2 : hf L Hm up up + hf L Hm up m' + (hf L Hm m' up + hf L Hm m' m') - hf L Hm up up =
      hf L Hm up m' + hf L Hm m' up + hf L Hm m' m' := by ring
  rw [e2]
  refine sm_add L (sm_add L ?_ ?_) ?_
  · exact sm_of_eq L (hf_sm L bu bH hm'') (by field_simp) (𝒪[K]).one_mem
  · exact sm_of_eq L (hf_sm L hm'' bH bu) (by field_simp) (𝒪[K]).one_mem
  · exact sm_of_eq L (hf_sm L hm'' bH hm'') (by field_simp)
      ((𝒪[K]).mul_mem ((𝒪[K]).mul_mem h2 hd') (pow_mem he 3))
end GlobalTheory.HL.EichlerParams
