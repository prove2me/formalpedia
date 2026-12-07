-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasePsi.md_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:27.388778+00:00
-- url     : https://prove2.me/submissions/497c508e-8b42-40e2-a171-d902e882598f

import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_ec.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormThetaMul
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.BasePsi
theorem _root_.solution (a : (AF F)ˣ) : 0 < md a := (IdeleGroup.ideleModule F a).2
end GlobalTheory.CompanionTheory.BasePsi
