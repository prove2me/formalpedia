-- Prove2me | solution 1 for GlobalTheory.WpFam.homogeneity_of_isTauOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:38.393525+00:00
-- url     : https://prove2.me/submissions/a0b08ebb-d322-4928-bf42-4f379922ef8d

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOf
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_WpFam_derivWeierstrassP_eq_of_lattice_eq
import Theorems.hex_b2.hex_d2.Thm_GlobalTheory_WpFam_derivWeierstrassP_scalePair
import Theorems.hex_96.hex_7b.Thm_GlobalTheory_WpFam_lattice_eq_scalePair_tauPair
import Theorems.hex_f7.hex_21.Thm_Formalism_L2_Th1_F_Homog_area_scale
import Theorems.hex_87.hex_53.Thm_Formalism_L2_Th1_F_Homog_quasiPeriodConst_scale
import Theorems.hex_45.hex_dd.Thm_Formalism_L2_Th1_F_Homog_wp_scale
import Theorems.hex_20.hex_a2.Thm_Formalism_L2_Th1_F_LatOnly_area_eq
import Theorems.hex_36.hex_e4.Thm_Formalism_L2_Th1_F_LatOnly_quasiPeriodConst_eq
import Theorems.hex_ed.hex_3e.Thm_Formalism_L2_Th1_F_LatOnly_wp_eq
import Theorems.hex_21.hex_b7.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_area_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory GlobalTheory.WpFam
namespace GlobalTheory.WpFam
theorem _root_.solution : ∀ (L : PeriodPair) (c : ℂ) (τ : ℍ), IsTauOf L c τ → (∀ z, c * z ∈ L.lattice ↔ z ∈ (tauPair τ).lattice) ∧ (∀ z, L.weierstrassP (c * z) = (c ^ 2)⁻¹ * (tauPair τ).weierstrassP z) ∧ (∀ z, L.derivWeierstrassP (c * z) = (c ^ 3)⁻¹ * (tauPair τ).derivWeierstrassP z) ∧ s2 L = (c ^ 2)⁻¹ * s2 (tauPair τ) ∧ area L = ‖c‖ ^ 2 * area (tauPair τ) := by
  intro L c τ h
  have hl := lattice_eq_scalePair_tauPair h
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, ?_, ?_⟩
  · rw [hl, Formalism.L2.Th1.F.Homog.mem_scale, ← mul_assoc, inv_mul_cancel₀ h.1, one_mul]
  · rw [Formalism.L2.Th1.F.LatOnly.wp_eq hl, Formalism.L2.Th1.F.Homog.wp_scale]
  · rw [derivWeierstrassP_eq_of_lattice_eq hl, derivWeierstrassP_scalePair]
  · rw [Formalism.L2.Th1.F.LatOnly.quasiPeriodConst_eq hl, Formalism.L2.Th1.F.Homog.quasiPeriodConst_scale]
  · rw [Formalism.L2.Th1.F.LatOnly.area_eq hl, Formalism.L2.Th1.F.Homog.area_scale]
end GlobalTheory.WpFam
