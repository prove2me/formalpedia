-- Prove2me | solution 1 for GlobalTheory.DefU.AutSub.mult_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:36.246967+00:00
-- url     : https://prove2.me/submissions/0ee18e71-86c6-440e-8431-1331bace9d53

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Theorems.hex_dc.hex_c9.Thm_GlobalTheory_DefU_AutSub_incl_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.DefU.AutSub
variable (π π' : AutSub E n)
namespace GlobalTheory.DefU.AutSub
theorem _root_.solution [FiniteDimensional ℂ (π.rep.IntertwiningMap (autRep E n))] : 0 < π.mult :=
  Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, π.incl_ne_zero⟩
end GlobalTheory.DefU.AutSub
