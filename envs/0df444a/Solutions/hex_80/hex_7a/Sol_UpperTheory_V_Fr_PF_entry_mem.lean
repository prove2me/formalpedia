-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.entry_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:26:53.810752+00:00
-- url     : https://prove2.me/submissions/af14ae3d-6369-4386-9dbf-86e944cf323f

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod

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
namespace UpperTheory.V.Fr.PF
theorem _root_.solution {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ Submodule.span C (Set.range r)) (i j : Fin n) :
    a i j ∈ Submodule.span C (Set.range fun g => r g i j) := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact Submodule.subset_span ⟨g, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx
end UpperTheory.V.Fr.PF
