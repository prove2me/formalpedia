-- Prove2me | solution 1 for GlobalTheory.HilbAff.Locus.goodSet_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:31:40.171083+00:00
-- url     : https://prove2.me/submissions/e9400dc8-1cb5-4ace-a8ce-7836d19cce5f

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_6a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeModuleComplementSupportCompact
import Definitions.hex_0d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalkStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushoutStatement
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlatStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenAffineHilbertChartBasicLocus
import Theorems.hex_33.hex_9b.Thm_GlobalTheory_HilbAff_Locus_bad_nat
import Theorems.hex_37.hex_1a.Thm_GlobalTheory_HilbAff_Locus_mem_goodSet_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff GlobalTheory.HilbAff.Locus
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r N : ℕ}
namespace GlobalTheory.HilbAff.Locus
theorem _root_.solution (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {T T' : Scheme.{0}}
    (a : T' ⟶ T) (y : (functor A B r).obj (op T)) (x : T') :
    x ∈ goodSet e σ ((functor A B r).map a.op y) ↔ a x ∈ goodSet e σ y := by
  obtain ⟨U, hU, hxU, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens) (show a x ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨U', hU', hxU', hle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp T'.isBasis_affineOpens) (show x ∈ a ⁻¹ᵁ U from hxU)
  rw [mem_goodSet_iff e σ _ U' hU' x hxU', mem_goodSet_iff e σ y U hU (a x) hxU,
    bad_nat e σ a y U hU U' hU' hle x hxU']
end GlobalTheory.HilbAff.Locus
