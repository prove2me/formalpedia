-- Prove2me | solution 2 for GlobalTheory.RgGu.prodIrrFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:37:03.140198+00:00
-- url     : https://prove2.me/submissions/f7b9c6c8-98fc-4b89-a90c-0a90531f399c

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_e7.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerRankHeredity_ProdFL
import Theorems.hex_f7.hex_0b.Thm_GlobalTheory_RgGu_irreducibleAdmissibleGL
import Theorems.hex_86.hex_b6.Thm_GlobalTheory_T_product_irreducible_finite_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.RgGu
namespace GlobalTheory.RgGu
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZSeg.ProdIrrFiniteLength k :=
  fun _ _ _ _ _ _ _ x hd => GlobalTheory.T.product_irreducible_finite_length irreducibleAdmissibleGL x hd
end GlobalTheory.RgGu
