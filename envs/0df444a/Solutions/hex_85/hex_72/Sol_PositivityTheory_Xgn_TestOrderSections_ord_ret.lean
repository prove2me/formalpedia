-- Prove2me | solution 1 for PositivityTheory.Xgn.TestOrderSections.ord_ret
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:55.845727+00:00
-- url     : https://prove2.me/submissions/b4781ed1-8a5d-4e27-a578-6bee01ed546b

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_0d.hex_da.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsIntegrallyClosedOfDenom
import Definitions.hex_6a.hex_05.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderRetractRestrictionStatement
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_a0.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyIdempotent
import Definitions.hex_5d.hex_c8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestOrderSections
import Theorems.hex_35.hex_6e.Thm_PositivityTheory_Xgn_TestOrderSections_ord_mul
import Theorems.hex_87.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_mul
import Theorems.hex_59.hex_60.Thm_GlobalTheory_AbLaw_SecBC_Rep_sec_eq
import Theorems.hex_02.hex_03.Thm_GlobalTheory_ThetaFn_IsFnT_sec_eq
import Theorems.hex_55.hex_1b.Thm_GlobalTheory_UU_PullSec_sec_eq
import Theorems.hex_db.hex_b9.Thm_PositivityTheory_Xgn_FunctionFamilyIdempotent_sec_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestOrderSections
open ReciprocityTheory.PGsh.L2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {F : Type} [Field F] {𝔐 : HodgeCpt Y S y} {p : ℕ} {G : GenTors 𝔐 p} {O : Type} [CommRing O] [Algebra O Ω]
  {c' : ∀ k, J k}
namespace PositivityTheory.Xgn.TestOrderSections
theorem _root_.solution [IsNoetherianRing (CR O y c')] [IsIntegrallyClosed (CR O y c')] [IsFractionRing (CR O y c') Ω]
    [Finite (TorsT E (D.p + D.q) p)] (P : ChartPack G O c') {C : Type} [Field C]
    [Algebra O C] [Algebra Ω C] (RC : Subalgebra O C) {pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F}
    {sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})} (hsec : IsSec pq sc) :
    ∀ h ∈ TestPt.testOrd P RC,
      (fun x => h (TestPt.toNAdd sc (TestPt.fromNAdd pq x))) ∈ TestPt.testOrd P RC := by
  intro h hh
  have e : (fun x => h (TestPt.toNAdd sc (TestPt.fromNAdd pq x))) =
      fun x : TestPt.NAdd E (D.p + D.q) p => h (fun k => sc 1 * x k) :=
    funext fun x => congrArg h (funext fun k => FunctionFamilyIdempotent.sec_eq pq sc hsec.1 hsec.2 (x k))
  rw [e]
  exact ord_mul P RC (sc 1) h hh
end PositivityTheory.Xgn.TestOrderSections
