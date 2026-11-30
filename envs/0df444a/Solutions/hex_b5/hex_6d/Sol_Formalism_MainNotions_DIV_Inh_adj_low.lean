-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.adj_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:54.543609+00:00
-- url     : https://prove2.me/submissions/28285e38-b901-434f-be07-6c51507bf658

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Theorems.hex_68.hex_5c.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_smul
import Theorems.hex_2b.hex_bc.Thm_Formalism_MainNotions_DIV_Inh_eps_star
import Theorems.hex_cb.hex_4e.Thm_Formalism_MainNotions_DIV_Inh_eps_sq
import Theorems.hex_bf.hex_e3.Thm_Formalism_MainNotions_DIV_Inh_adj_rai

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
open MvPolynomial
variable {p q r s : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H)
variable {ι}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (hIP : FockIP ι) (l : Ln p q r s) : IsAdj ι (lowB l) (eps l • raiB l) := by
  have := ((adj_rai hIP l).symm).smul (eps l)
  rw [smul_smul, eps_sq, one_smul, eps_star] at this
  exact this
end Formalism.MainNotions.DIV.Inh
