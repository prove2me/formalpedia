-- Prove2me | solution 1 for P2M_PositivityTheory_Xgf_sesq_zero_left__b13afed2eb4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:59.876051+00:00
-- url     : https://prove2.me/submissions/9f9df994-31fa-4ede-8735-ba8ff4fdffad

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_6c.hex_72.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsNsmulMemSpanFullFamily
import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
import Theorems.hex_06.hex_e5.Thm_GlobalTheory_T_sesq_sesquilinear_skew_hermitian
import Theorems.hex_1e.hex_bc.Thm_PositivityTheory_Xgf_sesq_sesquilinear_skew_hermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
namespace PositivityTheory.Xgf
theorem _root_.solution (y : D.La) : sesq D 0 y = 0 := by
  have h := (GlobalTheory.T.sesq_sesquilinear_skew_hermitian E H D).2.1 0 0 y
  rw [add_zero] at h
  linear_combination -h
end PositivityTheory.Xgf
