-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.pNe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:49:06.41816+00:00
-- url     : https://prove2.me/submissions/c501792e-39b2-43df-8001-7408bd1f8a02

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids
import Theorems.hex_00.hex_84.Thm_Formalism_L2_SG_Pf_CarrierSz_P_ne_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hDel : 0 < S.G.Del) (hv0 : ∀ x, 0 ≤ S.G.vlast x)
    (hb : ∀ x j, 1 ≤ j → j ≤ 2 * S.G.r + 2 → 1 ≤ S.G.b x j) (hl : S.l + 2 ≤ S.G.k) :
    ∀ v, ∀ Y ∈ (S.G.place (S.pl v)).cutI S.l, (S.G.place (S.pl v)).P Y ≠ 0 :=
  fun v Y hY => P_ne_cut (S.G.place (S.pl v)) hDel (hv0 _) (fun j h1 h2 => hb _ j h1 h2) S.l hl Y hY
end Formalism.L2.SG.Pf.CarrierSz
