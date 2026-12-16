-- Prove2me | solution 1 for GlobalTheory.DetLine.WedgePer.im_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:32:47.312407+00:00
-- url     : https://prove2.me/submissions/c78cbe8f-674f-4a4e-9735-653b2ed834c7

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Theorems.hex_85.hex_00.Thm_GlobalTheory_DetLine_WedgePer_herm_sum
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_3f.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_herm_sum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open scoped Matrix
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.WedgePer
open GlobalTheory.DetLine.WedgeCoord GlobalTheory.ShFam.HodgeSeq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
  {c : Coeff l} {e : c.F →+* ℂ} {τ : E →+* ℂ} {Di : Datum H} {x : Hor.Idx D τ → Di.La}
  {hm : Matrix (Hor.Idx D τ) (Hor.Idx D τ) E} {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} {P : Di.La →+ (Fin g → ℂ)}
  {W : Pad.Letter D → Fin g → ℂ} {Q : Di.La →+ (Pad.Letter D → ℂ)}
namespace GlobalTheory.DetLine.WedgePer
theorem _root_.solution (h : PerData c e Di Hm P W Q) (a b : Di.La) :
    (form (fun z w => herm Hm (W z) (W w)) (Q a) (Q b)).im = Di.EF a b := by
  obtain ⟨-, -, -, hEF, -, hPQ, -⟩ := h
  rw [← hEF, hPQ, hPQ, herm_sum]
  rfl
end GlobalTheory.DetLine.WedgePer
