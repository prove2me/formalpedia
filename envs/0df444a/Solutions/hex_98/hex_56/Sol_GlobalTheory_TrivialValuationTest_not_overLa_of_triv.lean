-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.not_overLa_of_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:20.889495+00:00
-- url     : https://prove2.me/submissions/0e8dcd69-b18a-4ab1-b7ce-97ecaa0eade4

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
import Theorems.hex_ad.hex_5c.Thm_GlobalTheory_TrivialValuationTest_vV_eq_zero_of_triv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.TrivialValuationTest
theorem _root_.solution {T : CDVR} {ι : c.F →+* T.Fr} {y : IntFr Xo c T ι} (h : trivCls Xo c T ι y)
    (la : HeightOneSpectrum (𝓞 c.F)) (e : ℕ) : ¬ OverLa la T.V ι e := by
  rintro ⟨he, hv⟩
  obtain ⟨π, hπ⟩ := la.valuation_exists_uniformizer c.F
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ; exact absurd hπ.symm WithZero.exp_ne_zero
  have h1 := hv π
  rw [vV_eq_zero_of_triv h hπ0, vLa, hπ] at h1
  simp at h1
  omega
end GlobalTheory.TrivialValuationTest
