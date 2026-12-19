-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.RatSlash.ofReal_reAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T15:28:46.657481+00:00
-- url     : https://prove2.me/submissions/0aa2420a-2d05-4f38-bf42-7cbb28010c9f

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Theorems.hex_8b.hex_47.Thm_GlobalTheory_HilbertThetaSeries_RatSlash_ofReal_rhom
import Theorems.hex_1b.hex_a5.Thm_GlobalTheory_HilbertThetaSeries_RatSlash_rhom_apply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.RatSlash
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
namespace GlobalTheory.HilbertThetaSeries.RatSlash
theorem _root_.solution (v : InfinitePlace F) (x : F) : ((reAt v x : ℝ) : ℂ) = v.embedding x := by
  rw [← rhom_apply, ofReal_rhom]
end GlobalTheory.HilbertThetaSeries.RatSlash
