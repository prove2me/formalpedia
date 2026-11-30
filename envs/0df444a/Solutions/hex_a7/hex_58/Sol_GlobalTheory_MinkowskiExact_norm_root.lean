-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.norm_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:09:06.615804+00:00
-- url     : https://prove2.me/submissions/2aebc9e2-e560-4556-8f70-3301867612d3

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {m : ℕ} (hm : m ≠ 0) (h : A ^ m = 1)
    {z : ℂ} (hz : z ∈ A.charpoly.roots) : ‖z‖ = 1 := by
  have h1 : z ∈ spectrum ℂ A :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz)
  haveI : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    rw [spectrum.of_subsingleton] at h1
    exact h1
  have h2 := spectrum.pow_mem_pow A m h1
  rw [h, spectrum.one_eq, Set.mem_singleton_iff] at h2
  exact Complex.norm_eq_one_of_pow_eq_one h2 hm
end GlobalTheory.MinkowskiExact
