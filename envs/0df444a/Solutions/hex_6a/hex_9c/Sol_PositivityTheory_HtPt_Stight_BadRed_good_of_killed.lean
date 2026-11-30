-- Prove2me | solution 1 for PositivityTheory.HtPt.Stight.BadRed.good_of_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:41.887315+00:00
-- url     : https://prove2.me/submissions/61112080-56bb-430f-b136-f0f6bd2158a3

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_de.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbFactorProdRetract
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Definitions.hex_92.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrdersOfZmodPExtremesStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_30.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductTightHopfOrdersStatement
import Definitions.hex_ea.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TorsionPointsHopfOrderStatement
import Definitions.hex_4a.hex_cb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_StightBad
import Theorems.hex_c4.hex_74.Thm_PositivityTheory_HtPt_Stight_BadRed_good_trS
import Theorems.hex_d5.hex_26.Thm_PositivityTheory_HtPt_Stight_BadRed_good_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Stight PositivityTheory.HtPt.Stight.BadRed
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) {R : Type} [CommRing R] [Algebra R C]
variable {p v}
namespace PositivityTheory.HtPt.Stight.BadRed
theorem _root_.solution (L : ∀ (N : Type) [AddCommGroup N], Submodule R (N → C))
    (hv : v.Integers R) (hp : v (p : C) < 1)
    (hprod : ∀ d, L (ZMod p × (Fin d → ZMod p)) = tens (L (ZMod p)) (L (Fin d → ZMod p)))
    (htr : ∀ (N N' : Type) [AddCommGroup N] [AddCommGroup N'] (e : N ≃+ N'), trS (L N) e = L N')
    (h₁ : Good p v (ZMod p) (L (ZMod p))) (h₀ : Good p v (Fin 0 → ZMod p) (L (Fin 0 → ZMod p)))
    (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N] (hN : ∀ x : N, p • x = 0) :
    Good p v N (L N) := by
  letI : Module (ZMod p) N := AddCommGroup.zmodModule hN
  haveI h₂ : Module.Finite (ZMod p) N := Module.Finite.of_finite
  haveI h₃ : Module.Free (ZMod p) N := Module.Free.of_divisionRing _ _
  have b : Module.Basis (Fin (Module.finrank (ZMod p) N)) (ZMod p) N :=
    @Module.finBasis (ZMod p) N _ _ _ h₃ _ h₂
  have e : (Fin (Module.finrank (ZMod p) N) → ZMod p) ≃+ N := b.equivFun.symm.toAddEquiv
  have h := good_trS hv hp e (good_pow L hv hp hprod htr h₁ h₀ _)
  rwa [htr] at h
end PositivityTheory.HtPt.Stight.BadRed
