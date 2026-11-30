-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.single_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:40:35.208492+00:00
-- url     : https://prove2.me/submissions/b5d2459a-839f-4337-8ffb-e6aca3988c73

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Theorems.hex_c7.hex_a9.Thm_UpperTheory_V_Fr_PF_span_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}
namespace UpperTheory.V.Fr.PF
theorem _root_.solution (hE : ∀ i, Matrix.single i i (1 : K) ∈ Submodule.span C (Set.range r)) {i j : Fin n} {x : K}
    (hx : x ∈ Submodule.span C (Set.range fun g => r g i j)) :
    Matrix.single i j x ∈ Submodule.span C (Set.range r) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have h := span_mul r (span_mul r (hE i) (Submodule.subset_span ⟨g, rfl⟩)) (hE j)
    rwa [Matrix.single_mul_mul_single, one_mul, mul_one] at h
  | zero => rw [Matrix.single_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.single_add]; exact add_mem hx hy
  | smul c x _ hx => rw [← Matrix.smul_single]; exact Submodule.smul_mem _ c hx
end UpperTheory.V.Fr.PF
