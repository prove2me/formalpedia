-- Prove2me | solution 1 for GlobalTheory.Adelic.HermSys.isHeight_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:08:51.747222+00:00
-- url     : https://prove2.me/submissions/a17823d1-28cf-45f8-bbdf-f09463da2856

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_ff.hex_e2.Thm_GlobalTheory_ChowHt_IsChowForm_isChowFormInt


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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)
namespace GlobalTheory.Adelic.HermSys
theorem _root_.solution {h : ℝ} : T.IsHeight h ↔ ∃ (d : ℕ) (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F),
    IsChowForm T.imageIdeal T.D d f ∧ ((T.D : ℝ) + 1) * d * h = formHeight d T.w T.A f :=
  ⟨fun ⟨d, f, _, hf⟩ => ⟨d, f, hf⟩, fun ⟨d, f, hf, e⟩ => ⟨d, f, hf.isChowFormInt.pos, hf, e⟩⟩
end GlobalTheory.Adelic.HermSys
