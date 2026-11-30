-- Prove2me | solution 1 for Formalism.BasicNotions.TH.cartan2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:57:11.377002+00:00
-- url     : https://prove2.me/submissions/76237673-deab-4e77-a6e0-b046042449e4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Theorems.hex_b9.hex_77.Thm_Formalism_BasicNotions_TH_fockAct2_Eab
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
theorem _root_.solution {p q r s : ℕ} (c : Ix r s) (α : Ln p q r s →₀ ℕ) :
    fockAct2 p q r s (Eab c c) (monomial α 1) =
      (∑ a, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) • monomial α 1 := by
  rw [fockAct2_Eab, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => omE_diag a c α
end Formalism.BasicNotions.TH
