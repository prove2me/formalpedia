-- Prove2me | solution 1 for GlobalTheory.LagrFrame.finrank_ker_pairMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:45.957559+00:00
-- url     : https://prove2.me/submissions/99867db4-47c1-4c29-a169-2c50eb4c3255

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_15.hex_56.Thm_GlobalTheory_LagrFrame_pairMap_surjective
import Theorems.hex_c0.hex_e9.Thm_GlobalTheory_LagrFrame_finrank_space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) (hg : LinearIndependent k g) :
    Module.finrank k (LinearMap.ker (pairMap g)) + m = Fintype.card κ + Fintype.card κ := by
  have h := LinearMap.finrank_range_add_finrank_ker (pairMap g)
  rw [LinearMap.range_eq_top.2 (pairMap_surjective g hg), finrank_top, Module.finrank_fin_fun,
    finrank_space] at h
  omega
end GlobalTheory.LagrFrame
