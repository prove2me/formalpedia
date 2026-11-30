-- Prove2me | solution 1 for Formalism.BasicNotions.TH.cartan1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:56:21.188086+00:00
-- url     : https://prove2.me/submissions/eb7dfa5f-6400-43a4-8c9b-d1066b6e5603

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Theorems.hex_ae.hex_25.Thm_Formalism_BasicNotions_TH_fockAct1_Eab
import Theorems.hex_9d.hex_7f.Thm_Formalism_BasicNotions_TH_omE_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.TH
open Matrix MeasureTheory
attribute [instance] GKMod.acg GKMod.mod
attribute [instance] GrpData.grp GrpData.top GrpData.tgrp GrpData.ms GrpData.bs GrpData.isHaar
attribute [instance] URep.nacg URep.ips URep.cs
open MvPolynomial
namespace Formalism.BasicNotions.TH
theorem _root_.solution {p q r s : ℕ} (a : Ix p q) (α : Ln p q r s →₀ ℕ) :
    fockAct1 p q r s (Eab a a) (monomial α 1) =
      (∑ c, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) • monomial α 1 := by
  rw [fockAct1_Eab, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ => omE_diag a c α
end Formalism.BasicNotions.TH
