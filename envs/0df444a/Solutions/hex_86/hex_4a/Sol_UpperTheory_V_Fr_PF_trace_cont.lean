-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.trace_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:37:26.462741+00:00
-- url     : https://prove2.me/submissions/f0bd8de4-f076-436d-ab59-1f8623dfe8a1

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}
namespace UpperTheory.V.Fr.PF
theorem _root_.solution [TopologicalSpace G] [ContinuousMul G] (I : Ideal C) (t : G → C) (hc : AdicCont I t)
    (ht : ∀ g, algebraMap C K (t g) = (r g).trace) {m : Matrix (Fin n) (Fin n) K}
    (hm : m ∈ Submodule.span C (Set.range r)) :
    ∃ c : G → C, AdicCont I c ∧ ∀ g, algebraMap C K (c g) = (m * r g).trace := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact ⟨fun g => t (h * g), fun N => (hc N).comp_continuous (continuous_const_mul h), fun g => by
      rw [ht, map_mul]⟩
  | zero => exact ⟨fun _ => 0, fun N => IsLocallyConstant.const _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, h1, h2⟩ := hx
    obtain ⟨d, h3, h4⟩ := hy
    refine ⟨fun g => c g + d g, fun N => ?_, fun g => by rw [map_add, h2, h4, add_mul, trace_add]⟩
    simp only [map_add]
    exact (h1 N).add (h3 N)
  | smul a x _ hx =>
    obtain ⟨c, h1, h2⟩ := hx
    refine ⟨fun g => a * c g, fun N => ?_, fun g => by
      rw [map_mul, h2, Matrix.smul_mul, trace_smul, Algebra.smul_def]⟩
    simp only [map_mul]
    exact (IsLocallyConstant.const _).mul (h1 N)
end UpperTheory.V.Fr.PF
