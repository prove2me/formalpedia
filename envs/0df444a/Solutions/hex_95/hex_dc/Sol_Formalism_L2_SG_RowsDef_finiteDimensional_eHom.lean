-- Prove2me | solution 1 for Formalism.L2.SG.RowsDef.finiteDimensional_eHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:58:44.820488+00:00
-- url     : https://prove2.me/submissions/2a666a79-14de-4246-98b1-c326909eed4e

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsDef
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable {I : AutInst} {μf : Measure I.Gf} [SigmaFinite μf] {fund : Set I.GA}
  {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {σs : I.Ginf → (Hs →L[ℂ] Hs)} {R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)}
  {Re T : I.L2 μf fund →L[ℂ] I.L2 μf fund} {w₀ : Hs}
namespace Formalism.L2.SG.RowsDef
theorem _root_.solution (hinj : Function.Injective (evAt I μf fund σs R Re w₀))
    (hran : LinearMap.range (evAt I μf fund σs R Re w₀) = HH I μf fund Re T)
    [hfin : FiniteDimensional ℂ (HH I μf fund Re T)] :
    FiniteDimensional ℂ (I.eHom σs μf fund R Re) :=
  LinearEquiv.finiteDimensional (eHomEquivHH hinj hran).symm
end Formalism.L2.SG.RowsDef
