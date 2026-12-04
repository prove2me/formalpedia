-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.datumCoef_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:42.614062+00:00
-- url     : https://prove2.me/submissions/16332159-2833-457a-bd09-5f25852a7814

import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
open Formalism.QuantumDeterminants
open scoped ComplexConjugate Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
  (v : Fin S.f) (a a' : B.Mat S.G.k S.G.r → (Fin (2 * S.G.r + S.G.k + 1) → ℂ))
  (ι : B.Mat S.G.k S.G.r → B.Mat S.G.k S.G.r)
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (Φ : FMap S v) {g : B.Mat S.G.k S.G.r} (hg : g ∈ B.GPos (T v).base) :
    datumCoef S T v Φ a a' ι g = Φ (a g) (a' g) (ι g) := by
  unfold datumCoef; rw [if_pos hg]
end Formalism.FourierDecayAlt.P.CutMP.JA
