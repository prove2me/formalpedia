-- Prove2me | solution 1 for GlobalTheory.T.padic_integers_finite_extension_open
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:00:29.850747+00:00
-- url     : https://prove2.me/submissions/cd99db20-fc72-4a81-ad1b-71dbd48a734a

import Mathlib
import Definitions.hex_02.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpen
import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Theorems.hex_3d.hex_ec.Thm_GlobalTheory_isOpen_integers_finExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l), IsOpen ((OL LL : Subalgebra ℤ_[l] ↥LL.1) : Set ↥LL.1) := by
  first | exact @GlobalTheory.isOpen_integers_finExt | (intros; apply GlobalTheory.isOpen_integers_finExt <;> all_goals assumption)
