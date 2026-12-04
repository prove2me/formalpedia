-- Prove2me | solution 1 for GlobalTheory.FlagTan.KSIso.wedgeOrd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:31.817008+00:00
-- url     : https://prove2.me/submissions/1c8eea7b-50a9-46d4-9aaa-8d8c65d91a39

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_18.hex_e4.Thm_GlobalTheory_FlagTan_KSIso_existsUnique_isWedgeVal
import Theorems.hex_d8.hex_37.Thm_GlobalTheory_FlagTan_wedgeOrd_eq_of_unique
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open TrivSqZeroExt hiding map lift
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {T : CDVR} {io : c.F →+* T.Fr} {K₀ : Type} [CommRing K₀] [Algebra c.F K₀] {ι : Type} [Fintype ι]
variable (Φ : Finset (E →+* ℂ))
variable {Φ}
namespace GlobalTheory.FlagTan
namespace KSIso
theorem _root_.solution {y : IntFr Xo c T io} (h : letI := io.toAlgebra; KSIso Φ y.1) (n : ℕ)
    {φ : CoefHom c io K₀} {e : Ix Dw → ℤ} {s : ι → RulK Xo c K₀} (hs : ∀ i, s i ∈ secK Xo c K₀ e)
    {o : ι ≃ TIx Dw Φ} {d : T.Fr} (hd : letI := io.toAlgebra; IsWedgeVal Φ o φ y.1 s d) :
    wedgeOrd Φ n φ y s = nval T.V n d :=
  letI := io.toAlgebra
  wedgeOrd_eq_of_unique n (h.existsUnique_isWedgeVal o φ hs hd.1) hd
end KSIso
end GlobalTheory.FlagTan
