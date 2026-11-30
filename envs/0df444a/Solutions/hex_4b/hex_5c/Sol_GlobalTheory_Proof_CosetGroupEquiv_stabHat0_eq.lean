-- Prove2me | solution 1 for GlobalTheory.Proof.CosetGroupEquiv.stabHat0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:37.116131+00:00
-- url     : https://prove2.me/submissions/6bf3ae66-5bf2-40e3-81de-a32c5afa9e01

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassesDoubleCosets
import Definitions.hex_d8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CosetGroupEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.CosetGroupEquiv
open NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.Proof.CosetGroupEquiv
theorem _root_.solution {R : Ranks} (sp : Spaces R F E) (N : Submodule (𝓞 E) (sp.X 0).V) :
    CosetGroupMembership.stabHat0 sp N = (levelAfL sp.cm.sig sp.gram0 (sp.crdLat0 N)).subgroupOf
      (UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) := by
  ext x
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
end GlobalTheory.Proof.CosetGroupEquiv
