-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisSupp.inM_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:36.521539+00:00
-- url     : https://prove2.me/submissions/ed7bc059-1193-4e7d-b702-a1cd99e60be9

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_02.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabOfInvCol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing Nat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSupp
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
namespace GlobalTheory.CompanionTheory.RgEisSupp
theorem _root_.solution {k : Type} [Field k] [NumberField k] {M N : ℕ} (h : M ∣ N)
    {x : FiniteAdeleRing (𝓞 k) k} (hx : InM N x) : InM M x := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(c : FiniteAdeleRing (𝓞 k) k) * y, (OH k).mul_mem (natCast_mem _ c) hy, ?_⟩
  push_cast
  ring
end GlobalTheory.CompanionTheory.RgEisSupp
