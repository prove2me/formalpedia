-- Prove2me | solution 1 for GlobalTheory.RegularisedIntegral.dilate_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:46:21.001188+00:00
-- url     : https://prove2.me/submissions/dcd59e2b-26c0-464b-83f6-f7f73450c40c

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_95.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrandAestronglyMeasurable
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaInfEqIntegralOfIntegrableCoefficient
import Theorems.hex_27.hex_04.Thm_Formalism_FourierDecayAlt_P_B6_dilation_action_measurable
import Theorems.hex_3a.hex_af.Thm_Formalism_FourierDecayAlt_P_B6_map_measure_dilation_pair_eq_smul
import Theorems.hex_ef.hex_fc.Thm_Formalism_FourierDecayAlt_P_dilation_jacobian_every_setting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegularisedIntegral
open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B6
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.RegularisedIntegral
theorem _root_.solution (D : RealPlaceData k r Wp Wq) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SS k r → E} (hf : Integrable f D.μSS) {t : ℝ × ℝ} (h1 : 0 < t.1) (h2 : 0 < t.2) :
    Integrable (fun p => f (dilation₂ t p)) D.μSS ∧
      (∫ p, f (dilation₂ t p) ∂D.μSS) = ((t.1 * t.2) ^ kap k r)⁻¹ • ∫ p, f p ∂D.μSS := by
  have hm := map_measure_dilation_pair_eq_smul (dilation_jacobian_every_setting k r Wp Wq D) h1 h2
  have hf' : Integrable f (D.μSS.map (dilation₂ t)) := by
    rw [hm]
    exact hf.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine ⟨hf'.comp_measurable (dilation_action_measurable t), ?_⟩
  rw [← integral_map (dilation_action_measurable t).aemeasurable hf'.1, hm, integral_smul_measure, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow, mul_inv]
end GlobalTheory.RegularisedIntegral
