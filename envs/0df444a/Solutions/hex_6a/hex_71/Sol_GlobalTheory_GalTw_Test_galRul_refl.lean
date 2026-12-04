-- Prove2me | solution 1 for GlobalTheory.GalTw.Test.galRul_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:31:38.272974+00:00
-- url     : https://prove2.me/submissions/1e27f366-f381-46e5-876e-a2fef82c4d14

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
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_GalTw_Rule_fromT_tw_test
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_GalTw_fixes_refl
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {f : Rul Xo c} (hf : Natural c f) : galRul fixes_refl f = f := by
  funext p y
  obtain ⟨q, φ, y₀, hm, -⟩ := evR_spec (GlobalTheory.GalTw.Rule.fromT_tw_test fixes_refl allTest p y)
  show (evR Xo c f (twPt fixes_refl y)).val = f p y
  rw [GlobalTheory.CoefChangeCompare.evR_of_map valueWD hf hm]
  let φ' : q.R →ₐ[c.F] p.R := { φ.toRingHom with commutes' := fun a => φ.commutes a }
  have hm' : FrMap φ' y₀ y := hm
  have h1 := GlobalTheory.CoefChangeCompare.evR_of_map valueWD hf hm'
  rw [GlobalTheory.CoefChangeCompare.evR_test hf p y] at h1
  exact h1.symm
end GlobalTheory.GalTw.Test
