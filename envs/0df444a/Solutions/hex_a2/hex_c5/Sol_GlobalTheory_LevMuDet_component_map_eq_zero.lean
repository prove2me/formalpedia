-- Prove2me | solution 1 for GlobalTheory.LevMuDet.component_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:51:31.301176+00:00
-- url     : https://prove2.me/submissions/696e96d1-e894-43f8-ba26-fa846c61f8e7

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_f6.hex_96.Thm_GlobalTheory_LevMuDet_exists_mem_only
import Theorems.hex_f7.hex_b4.Thm_GlobalTheory_LevMuDet_component_tmul_one
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_LevMuDet_ext_evP
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LevMuDet
theorem _root_.solution {F' E' : Type} [Field F'] [NumberField F'] [Field E'] [NumberField E'] [Algebra F' E']
    (φ : AfE F E →+* AfE F' E') (hφ : ∀ y ∈ RInt F E, φ y ∈ RInt F' E') {P : HeightOneSpectrum (𝓞 E)} {P' : HeightOneSpectrum (𝓞 E')}
    (hP : ∀ b ∈ P.asIdeal, ∃ b' ∈ P'.asIdeal, φ ((b : E) ⊗ₜ[F] 1) = (b' : E') ⊗ₜ[F'] 1) {z : AfE F E} (hz : evP F P z = 0) :
    evP F' P' (φ z) = 0 := by
  obtain ⟨s, hs, hs0, hsQ⟩ := exists_mem_only P
  obtain ⟨s', hs', e⟩ := hP s hs
  set ε : AfE F E := (afIso F E).symm (1 - Formalism.UG.P.afsplitI P 1) with hε
  have hεv : ∀ Q, evP F Q ε = 1 - Formalism.UG.P.afsplitI P 1 Q := fun Q => by
    change afIso F E ε Q = _
    rw [hε, RingEquiv.apply_symm_apply]
    rfl
  have h0 : evP F P ε = 0 := by rw [hεv, Formalism.UG.P.afsplitI_self, sub_self]
  have h1 : ∀ Q, Q ≠ P → evP F Q ε = 1 := fun Q hQ => by rw [hεv, Formalism.UG.P.afsplitI_ne P Q hQ, sub_zero]
  have hmul : ∀ w : AfE F E, evP F P w = 0 → ε * w = w := fun w hw => ext_evP fun Q => by
    rw [map_mul]
    by_cases hQ : Q = P
    · subst hQ
      rw [hw, mul_zero]
    · rw [h1 Q hQ, one_mul]
  have hc : ((s : E)⁻¹ ⊗ₜ[F] 1) * ε ∈ RInt F E := by
    refine (mem_rInt_iff F E _).2 fun Q => ?_
    change Valued.v (evP F Q (((s : E)⁻¹ ⊗ₜ[F] 1) * ε)) ≤ 1
    rw [map_mul, component_tmul_one]
    by_cases hQ : Q = P
    · subst hQ
      rw [h0, mul_zero, map_zero]
      exact zero_le'
    · rw [h1 Q hQ, mul_one, Formalism.UG.P.levelaf_valued_algebraMap, map_inv₀, GlobalTheory.NormOneUnit.val_eq_one (hsQ Q hQ), inv_one]
  have hεs : ε = ((s : E) ⊗ₜ[F] 1) * (((s : E)⁻¹ ⊗ₜ[F] 1) * ε) := by
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hs0, one_mul, ← Algebra.TensorProduct.one_def, one_mul]
  have hlt : Valued.v (evP F' P' (φ ε)) < 1 := by
    rw [hεs, map_mul, map_mul, map_mul, e, component_tmul_one, Formalism.UG.P.levelaf_valued_algebraMap]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((mem_rInt_iff F' E' _).1 (hφ _ hc) P'))
      ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 hs')
  have hid : evP F' P' (φ ε) * evP F' P' (φ ε) = evP F' P' (φ ε) := by
    rw [← map_mul, ← map_mul, hmul ε h0]
  have hz0 : evP F' P' (φ ε) = 0 := by
    by_contra hne
    rw [mul_eq_left₀ hne] at hid
    rw [hid, map_one] at hlt
    exact lt_irrefl _ hlt
  rw [← hmul z hz, map_mul, map_mul, hz0, zero_mul]
end GlobalTheory.LevMuDet
