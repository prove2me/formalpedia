-- Prove2me | solution 1 for Formalism.MainNotions.N.Inst.span_lemma_of_charpoly_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:03:37.47199+00:00
-- url     : https://prove2.me/submissions/f4ee67ee-d86e-4a68-9d8e-972ce61284f8

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_eb.hex_e5.Thm_Formalism_MainNotions_N_Inst_span_lemma_of_charpoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {i : N.Loc} (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
namespace Formalism.MainNotions.N.Inst
theorem _root_.solution
    (hG1 : ∀ (g : GE N) (k : ℕ), (fun x : N.X i => ((rO N i r x g).charpolyRev).coeff k) ∈ N.T i) :
    CharpolyCoeffsInSubalgebra N i (N.T i) (rO N i r) := span_lemma_of_charpoly N i (N.T i) (rO N i r) hG1
end Formalism.MainNotions.N.Inst
