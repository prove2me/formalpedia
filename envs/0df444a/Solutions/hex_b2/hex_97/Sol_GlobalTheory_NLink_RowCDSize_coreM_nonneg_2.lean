-- Prove2me | solution 2 for GlobalTheory.NLink.RowCDSize.coreM_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:34.402582+00:00
-- url     : https://prove2.me/submissions/de472c7c-68b6-4e36-a562-ade7bc906ef2

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_8c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableFromDataRowBRowEntries
import Definitions.hex_34.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableRowsCDAdmissible
import Theorems.hex_a8.hex_54.Thm_GlobalTheory_NLink_RowCDSize_coreE_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.RowCDSize
open Classical
namespace GlobalTheory.NLink.RowCDSize
theorem _root_.solution {D : D7} (L : SizeData₂ D) (l : ℕ) (lam : HeightOneSpectrum (𝓞 D.host.E)) :
    0 ≤ coreM L l lam := by
  unfold coreM
  have := coreE_nonneg L l
  positivity
end GlobalTheory.NLink.RowCDSize
