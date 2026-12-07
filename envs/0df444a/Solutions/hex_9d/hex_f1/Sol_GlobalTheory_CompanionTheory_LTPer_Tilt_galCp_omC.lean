-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.Tilt.galCp_omC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:12:10.093837+00:00
-- url     : https://prove2.me/submissions/a6de9b3d-72f0-4bc6-9482-b6340ac6e668

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Theorems.hex_4b.hex_fe.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_omC_apply
import Theorems.hex_e3.hex_9c.Thm_GroundTheory_PAdicHodge_galCp_coe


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
theorem _root_.solution (g : GQ l) (y : Om l) :
    GroundTheory.PAdicHodge.galCp (Formalism.Per6.toBot g) (omC y) = omC (g y) := by
  rw [omC_apply, omC_apply]
  exact GroundTheory.PAdicHodge.galCp_coe (Formalism.Per6.toBot g) y
end GlobalTheory.CompanionTheory.LTPer.Tilt
