-- Prove2me | solution 1 for GlobalTheory.RatIsoFrame.tri_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:37:19.011203+00:00
-- url     : https://prove2.me/submissions/5928d9e1-e494-41f6-b78a-a00baee1ba05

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
theorem _root_.solution (e e' : Fin r → V) (h : ∀ a, e' a - e a ∈ Submodule.span K (e '' {b | b < a})) :
    ∀ a, e a ∈ Submodule.span K (Set.range e') := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  have hsub : Submodule.span K (e '' {b | b < a}) ≤ Submodule.span K (Set.range e') :=
    Submodule.span_le.2 (by rintro _ ⟨b, hb, rfl⟩; exact ih b hb)
  have : e a = e' a - (e' a - e a) := by abel
  rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, rfl⟩) (hsub (h a))
end GlobalTheory.RatIsoFrame
