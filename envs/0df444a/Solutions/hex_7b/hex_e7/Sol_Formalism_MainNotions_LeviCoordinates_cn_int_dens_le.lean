-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_int_dens_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:04:29.994444+00:00
-- url     : https://prove2.me/submissions/d253dd51-dbb9-4a32-b5ce-e7da54edaf45

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_f7.hex_b7.Thm_Formalism_MainNotions_LeviCoordinates_cn_hT_nonneg
import Theorems.hex_ff.hex_52.Thm_Formalism_MainNotions_LeviCoordinates_cn_dens_wt_le
import Theorems.hex_3b.hex_30.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_hT_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1f.hex_8d.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_tau
import Theorems.hex_b7.hex_78.Thm_Formalism_MainNotions_LeviCoordinates_cn_lint_prod
import Theorems.hex_c0.hex_e6.Thm_Formalism_MainNotions_LeviCoordinates_cn_measurableSet_Reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) (hf : 1 ≤ f) (hj : ∀ x, 1 ≤ j x) (hn : 1 ≤ n0) :
    ∫⁻ t in cn_Reg a, ENNReal.ofReal (cn_dens j n0 f t * cn_wt j f t) ≤ 1 := by
  have s1 : ∫⁻ t in cn_Reg a, ENNReal.ofReal (cn_dens j n0 f t * cn_wt j f t) ≤
      ∫⁻ t in cn_Reg a, ENNReal.ofReal (∏ x, cn_hT f n0 (j x) (t x)) :=
    setLIntegral_mono' (cn_measurableSet_Reg a) fun t ht => ENNReal.ofReal_le_ofReal (cn_dens_wt_le j n0 f ht)
  have s2 : ∫⁻ t in cn_Reg a, ENNReal.ofReal (∏ x, cn_hT f n0 (j x) (t x)) ≤
      ∫⁻ t : Fin a → ℝ, ENNReal.ofReal (∏ x, cn_hT f n0 (j x) (t x)) := setLIntegral_le_lintegral _ _
  have s3 := cn_lint_prod (fun x => cn_hT f n0 (j x)) (fun x => (cn_int_tau f (j x) n0 hf (hj x) hn).1)
    (fun x s => cn_hT_nonneg f n0 (j x) s)
  have s4 : ENNReal.ofReal (∏ x, ∫ s, cn_hT f n0 (j x) s) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Finset.prod_le_one (fun x _ => integral_nonneg (cn_hT_nonneg f n0 (j x)))
      fun x _ => cn_int_hT_le f n0 (j x) hf (hj x) hn)
  exact s1.trans (s2.trans (s3.le.trans s4))
end Formalism.MainNotions.LeviCoordinates
