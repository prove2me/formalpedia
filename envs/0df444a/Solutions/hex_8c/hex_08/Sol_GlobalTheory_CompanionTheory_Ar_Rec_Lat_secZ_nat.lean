-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.Lat.secZ_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:30:39.935214+00:00
-- url     : https://prove2.me/submissions/346e98bb-9e2f-4f03-8825-8591bba3ca37

import Mathlib
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_f5.hex_30.Def_Formalism_LocalToGlobal_Divisibility_Frames
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Theorems.hex_7f.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Rec_Lat_secWZ_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MeasureTheory
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.Lat
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.CompanionTheory.Ar.Rec.Lat
theorem _root_.solution (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : secZ Xo c (fun x => (a x : ℤ)) n = sec Xo c a n := by
  have he : exZ Dw (fun x => (a x : ℤ)) n = fun i => (ex Dw a n i : ℤ) := funext fun i => by cases i <;> rfl
  unfold secZ sec
  rw [he, secWZ_nat]
end GlobalTheory.CompanionTheory.Ar.Rec.Lat
