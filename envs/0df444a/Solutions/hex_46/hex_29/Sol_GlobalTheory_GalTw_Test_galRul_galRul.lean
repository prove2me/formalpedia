-- Prove2me | solution 1 for GlobalTheory.GalTw.Test.galRul_galRul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:31:37.409345+00:00
-- url     : https://prove2.me/submissions/6d85e227-144c-4e46-b6ea-725e79b016d3

import Mathlib
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_cd.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjugateSectionValuesSemilinear
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_fa.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GalRulGalRul
import Theorems.hex_4e.hex_04.Thm_GlobalTheory_GalTw_Test_allTest
import Theorems.hex_aa.hex_18.Thm_GlobalTheory_GalTw_Test_valueWD
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_dd.hex_17.Thm_GlobalTheory_GalTw_Rule_evR_galRul
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_GalTw_Rule_fromT_tw_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.GalTw GlobalTheory.GalTw.Test
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD map_trans evR_spec evR_not evR_map)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.GalTw.Test
theorem _root_.solution {s t : c.F ≃+* c.F} (hs : Fixes c s) (ht : Fixes c t) {f : Rul Xo c} (hf : Natural c f) :
    galRul ht (galRul hs f) = galRul (fixes_trans hs ht) f := by
  funext p y
  have hWD : ValueWD Xo c := valueWD
  have hA : AllTest Xo c := allTest
  show (evR Xo c (galRul hs f) (twPt ht y)).val = (evR Xo c f (twPt (fixes_trans hs ht) y)).val
  rw [GlobalTheory.GalTw.Rule.evR_galRul hs hWD hA hf (twPt ht y)]
  obtain ⟨q, φ, y₀, hm, -⟩ := evR_spec (GlobalTheory.GalTw.Rule.fromT_tw_test (fixes_trans hs ht) hA p y)
  let φ' : q.R →ₐ[c.F] Tw s (Tw t p.R) := { φ.toRingHom with commutes' := fun a => φ.commutes a }
  have hm' : FrMap φ' y₀ (twPt hs (twPt ht y)) := hm
  rw [GlobalTheory.CoefChangeCompare.evR_of_map hWD hf hm', GlobalTheory.CoefChangeCompare.evR_of_map hWD hf hm]
  rfl
end GlobalTheory.GalTw.Test
