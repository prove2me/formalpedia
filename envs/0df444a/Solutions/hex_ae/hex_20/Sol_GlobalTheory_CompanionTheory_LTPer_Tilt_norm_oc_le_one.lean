-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.Tilt.norm_oc_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:51.182562+00:00
-- url     : https://prove2.me/submissions/fa7370e8-8c91-4a83-acae-848578ccae85

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Theorems.hex_6e.hex_fb.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_oc_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LTPer.Tilt
theorem _root_.solution (K : FinExt l) (c : ↥(OL K)) : ‖oc K c‖ ≤ 1 := by
  have h := (GlobalTheory.CompanionTheory.LTHodge.CharEx.mem_integer_iff K (c : ↥K.1)).1 (GlobalTheory.CompanionTheory.LTHodge.CharEx.intEquiv K c).2
  rw [oc_apply, PadicComplex.norm_extends]
  exact h
end GlobalTheory.CompanionTheory.LTPer.Tilt
