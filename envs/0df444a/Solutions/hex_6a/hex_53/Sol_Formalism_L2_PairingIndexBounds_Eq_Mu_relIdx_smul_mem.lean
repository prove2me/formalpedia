-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.relIdx_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:42:08.705652+00:00
-- url     : https://prove2.me/submissions/96c43cd3-5523-4263-86b8-9e0373648711

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution {M Λ : AddSubgroup V} {x : V} (hx : x ∈ Λ) : relIdx M Λ • x ∈ M := by
  have := AddSubgroup.nsmul_index_mem (M.addSubgroupOf Λ) (⟨x, hx⟩ : Λ)
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at this
  exact this
end Formalism.L2.PairingIndexBounds.Eq.Mu
