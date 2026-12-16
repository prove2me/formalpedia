-- Prove2me | solution 1 for GlobalTheory.FlatModel.EigSpan.phi_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:00:51.60779+00:00
-- url     : https://prove2.me/submissions/3d816943-f812-46c6-bf8b-1094903f0de2

import Mathlib
import Definitions.hex_2e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroTraceElementStatement
import Definitions.hex_3d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomIntegersInjectiveOfCharZero
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_73.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDataTateSpan
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.EigSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {p : ℕ} [Fact p.Prime] [StarRing (𝓞 E)] {P : PtP E p} {V : Type} [CommRing V]
namespace GlobalTheory.FlatModel.EigSpan
theorem _root_.solution (β : V →+* 𝓞_ℂ_[p]) (tι : Dw.La →+ P.T) (v : V) (b : Dw.La) :
    phi β tι (v ⊗ₜ b) = ((β v : 𝓞_ℂ_[p]) : ℂ_[p]) ⊗ₜ[ℤ_[p]] tι b := by
  unfold phi
  erw [TensorProduct.lift.tmul]; rfl
end GlobalTheory.FlatModel.EigSpan
