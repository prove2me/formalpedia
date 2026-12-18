-- Prove2me | solution 1 for GlobalTheory.T.exists_thetaSetup_regular_over_moduliPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:57:56.437371+00:00
-- url     : https://prove2.me/submissions/4e3f7e4c-3f3f-4952-8238-e06605fb5703

import Mathlib
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupRegularOverModuliPoint
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_6b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupRegularOverModuliPointStatement
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_UPoinc_SetupAt_exists_uSetup_regular_at
import Theorems.hex_a2.hex_1d.Thm_GlobalTheory_UPoinc_exists_uSetup_regular_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (x : Xo.XF c), ∃ (X' : USetup C) (w : X'.M.Z), X'.π w = C.i x ∧ X'.S.R ≤ X'.M.O w := by
  first | exact @GlobalTheory.UPoinc.SetupAt.exists_uSetup_regular_at | exact GlobalTheory.UPoinc.SetupAt.exists_uSetup_regular_at | (intros; apply GlobalTheory.UPoinc.SetupAt.exists_uSetup_regular_at <;> assumption)
end _root_.GlobalTheory.T
