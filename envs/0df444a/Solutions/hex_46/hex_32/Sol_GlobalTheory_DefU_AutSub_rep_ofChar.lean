-- Prove2me | solution 1 for GlobalTheory.DefU.AutSub.rep_ofChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:31:08.757752+00:00
-- url     : https://prove2.me/submissions/f7810a8f-6ace-4b12-8eb4-e1af05da45fc

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin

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
namespace GlobalTheory.DefU
namespace AutSub
theorem _root_.solution (χ : Formalism.L2.Host.HChar E) (x : UA E n) (φ : (AutSub.ofChar n χ).V) :
    (AutSub.ofChar n χ).rep x φ = (detChar n χ x : ℂ) • φ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 φ.2
  refine Subtype.ext ?_
  change RU E n x φ.1 = _ • φ.1
  rw [← hc, map_smul, RU_detFn, smul_comm]
end AutSub
end GlobalTheory.DefU
