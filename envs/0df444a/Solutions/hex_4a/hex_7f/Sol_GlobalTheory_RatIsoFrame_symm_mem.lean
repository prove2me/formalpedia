-- Prove2me | solution 1 for GlobalTheory.RatIsoFrame.symm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:37:16.736144+00:00
-- url     : https://prove2.me/submissions/2b838f8e-e043-4563-a390-7e0d239ee44f

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.RatIsoFrame
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ}
namespace GlobalTheory.RatIsoFrame
theorem _root_.solution [FiniteDimensional K V] (m : V ≃ₗ[K] V) (S : Submodule K V)
    (hS : S ≤ S.comap (m : V →ₗ[K] V)) : ∀ x ∈ S, m.symm x ∈ S := by
  have hle : S.map (m : V →ₗ[K] V) ≤ S := Submodule.map_le_iff_le_comap.2 hS
  have heq : S.map (m : V →ₗ[K] V) = S :=
    Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq m S)
  intro x hx
  rw [← heq] at hx
  exact (Submodule.mem_map_equiv S).1 hx
end GlobalTheory.RatIsoFrame
