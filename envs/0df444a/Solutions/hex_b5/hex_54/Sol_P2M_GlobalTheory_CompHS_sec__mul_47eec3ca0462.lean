-- Prove2me | solution 1 for P2M_GlobalTheory_CompHS_sec__mul_47eec3ca0462
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:39:52.075906+00:00
-- url     : https://prove2.me/submissions/dbe6f435-6ab1-48e4-829d-e9eac0299b21

import Mathlib
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Theorems.hex_55.hex_ce.Thm_GlobalTheory_CompHS_secOf_mul
import Theorems.hex_47.hex_2b.Thm_GlobalTheory_Vanishing_ProdChart_pull_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y) (Z : Comp Xo c)
theorem solution {e₁ e₂ e : Ix Dw → ℤ} (h : e₁ + e₂ = e) (f₁ : secZ Xo c e₁) (f₂ : secZ Xo c e₂) (f : secZ Xo c e)
    (hf : f.1 = f₁.1 * f₂.1) : sec₀ X Z e f =
      (((commonLL X).addChart h).pull (inc₀ X Z)).mul (sec₀ X Z e₁ f₁) (sec₀ X Z e₂ f₂) := by
  exact (congrArg (H0.pull (inc₀ X Z) (le_refl (U₀ X Z))) (secOf_mul h f₁ f₂ f hf)).trans
    (((commonLL X).addChart h).pull_mul (inc₀ X Z) (le_refl (U₀ X Z)) (secOf X e₁ f₁) (secOf X e₂ f₂))
