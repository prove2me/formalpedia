-- Prove2me | solution 1 for GlobalTheory.T.tangent_sections_form_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:41:42.88519+00:00
-- url     : https://prove2.me/submissions/e01e3ff5-9234-45bd-b873-92a901e6d2bd

import Mathlib
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_2a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrameStatement
import Theorems.hex_40.hex_76.Thm_GlobalTheory_TanSec_Frame_isFrame_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : GlobalTheory.LocM.Mdl Y i₀) (r : ℕ) (x : Fin r → Letter Dw), Function.Bijective x → ∀ a : Fin Z.m, GlobalTheory.VB.IsFrame (fun i => GlobalTheory.TanSec.sec Z a (Z.fr a (x i).1 (x i).2)) := by
  first | exact @GlobalTheory.TanSec.Frame.isFrame_sec | exact GlobalTheory.TanSec.Frame.isFrame_sec | (intros; apply GlobalTheory.TanSec.Frame.isFrame_sec <;> assumption)
end _root_.GlobalTheory.T
