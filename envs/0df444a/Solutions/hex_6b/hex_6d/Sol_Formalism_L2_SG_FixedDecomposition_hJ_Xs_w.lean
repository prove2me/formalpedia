-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.hJ_Xs_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:46.342802+00:00
-- url     : https://prove2.me/submissions/936bb0a1-4c0d-471a-b4ef-d1fd6afb716a

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_29.hex_43.Thm_Formalism_L2_SG_FixedDecomposition_X_span
import Theorems.hex_e5.hex_b2.Thm_Formalism_HermitianLatticeCounting_P_S4aux_orth_span
import Theorems.hex_40.hex_51.Thm_PI_SchurPlaces_Geo_orth_span
import Theorems.hex_58.hex_64.Thm_PI_SchurPlaces_Geo_spanAt_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
  (q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution {w : Fin X.B.I.n → ℂ} (hw : ∀ a, hJ (X.B.I.ε v) (rvc X v (X.eX a)) w = 0) :
    ∀ s ∈ spanAt X v (lf D (X.Fu u)).fl.X, hJ (X.B.I.ε v) s w = 0 := by
  refine spanAt_orth X v _ w fun p hp => ?_
  rw [X_span] at hp
  refine orth_span X v w ?_ p hp
  rintro _ ⟨a, rfl⟩
  exact hw a
end Formalism.L2.SG.FixedDecomposition
