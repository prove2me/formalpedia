-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_provision_of_cusp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:02:15.080959+00:00
-- url     : https://prove2.me/submissions/64cf3cb2-c7db-4d63-8dac-d44410e87c25

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Theorems.hex_42.hex_ed.Thm_Formalism_MainNotions_DIV_Inh_nonempty_piece_of_cusp_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) (hB : ∀ j, CuspZero B j)
    (hP : ∀ j, 1 ≤ j → j ≤ D.R.m → HasDat P j) : Nonempty (WeightAlgebra.Prov D B P) :=
  ⟨fun j h1 h2 => (nonempty_piece_of_cusp_zero D B P j (hB j) (hP j h1 h2)).some⟩
end Formalism.MainNotions.DIV.Inh
