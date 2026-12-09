-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.leQ_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:28.626192+00:00
-- url     : https://prove2.me/submissions/75014e5b-743a-49c5-80d0-e5a41c9eb247

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero
import Theorems.hex_2d.hex_8c.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_mul_alt
import Theorems.hex_11.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_natCast_padicVal
import Theorems.hex_23.hex_b8.Thm_Formalism_MainNotions_G_Joints_vK_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hp : p.Prime) (S : UniformizedDVR p O) (x : KK O) (κ Dn : ℕ) (hD : Dn ≠ 0) {t : ℝ}
    (hx : leQ (vK p x) t) :
    leQ (vK p ((p : KK O) ^ κ * x / (Dn : KK O))) (t + κ - (padicValNat p Dn : ℝ)) := by
  have := dvr_fraction_field_char_zero hp S
  have hD' : (Dn : KK O) ≠ 0 := by exact_mod_cast hD
  obtain ⟨b, hb, h3⟩ := hx
  have h1 : (p : KK O) ^ κ * x / (Dn : KK O) * (Dn : KK O) = (p : KK O) ^ κ * x := by field_simp
  have h2 := congrArg (vK p) h1
  rw [valuation_mul_alt, Formalism.MainNotions.G.Joints.vK_pow_mul S, valuation_natCast_padicVal hp S Dn hD, hb, ← WithTop.coe_add] at h2
  obtain ⟨q, c, hq, hc, hqc⟩ := WithTop.add_eq_coe.1 h2
  refine ⟨q, hq.symm, ?_⟩
  have h4 : c = (padicValNat p Dn : ℚ) := by exact_mod_cast hc
  have h5 : ((q + c : ℚ) : ℝ) = (((κ : ℚ) + b : ℚ) : ℝ) := by rw [hqc]
  push_cast at h5
  rw [h4] at h5
  push_cast at h5
  linarith
end Formalism.MainNotions.Proposition5Numerics
