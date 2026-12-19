-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.Growth.hilbertModerateGrowth_unnormalizedSlash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T18:21:19.833671+00:00
-- url     : https://prove2.me/submissions/ce8779b7-4f30-4a3d-a7a4-ba08ca4b280e

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_53.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertModerateGrowthUnnormalizedSlash
import Theorems.hex_7e.hex_ad.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_mul
import Theorems.hex_9d.hex_fd.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_act
import Theorems.hex_c8.hex_3e.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_denom
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_37.hex_79.Thm_Formalism_L2_SG_TermOp_Vanish_gr_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1d.hex_6e.Thm_GlobalTheory_SS_Dil_gr_mul
import Theorems.hex_d5.hex_9b.Thm_WlocSk_PtD_gr_mul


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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.Growth
open UpperHalfPlane hiding I
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.Growth
theorem _root_.solution (k : ℕ) (h : GL (Fin 2) (InfinitePlace F → ℝ)) {f : Hn F → ℂ} (hf : Gr f) : Gr (sl0 k h f) :=
  gr_mul (gr_denom k h) (gr_act h hf)
end GlobalTheory.HilbertThetaSeries.Growth
