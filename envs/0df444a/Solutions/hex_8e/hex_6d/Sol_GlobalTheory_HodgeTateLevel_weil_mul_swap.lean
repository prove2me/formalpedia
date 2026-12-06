-- Prove2me | solution 1 for GlobalTheory.HodgeTateLevel.weil_mul_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:33:17.25052+00:00
-- url     : https://prove2.me/submissions/ead851b7-7fdd-43b3-9a59-dc0126294d85

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelReductionHolds
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_5d.hex_1e.Thm_GlobalTheory_HTLat_weil_self
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeTateLevel
open GlobalTheory.KernelNoTorsion GlobalTheory.TangentPow GlobalTheory.TorsionCharacter GlobalTheory.HTLat.OmegaRank GlobalTheory.GmPoints
open GlobalTheory.CompHt.FormalChar GlobalTheory.RaynaudTorsionMap GlobalTheory.HodgeTateImage
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
namespace GlobalTheory.HodgeTateLevel
theorem _root_.solution [IsAlgClosed C] [CharZero C] {A : Out.PolAV (Sp C)} {k : ℕ} (hk : 1 ≤ k) {z s : ChTor.Pts A.A}
    (hz : z ^ k = 1) (hs : s ^ k = 1) : weil A k z s * weil A k s z = 1 := by
  have hzs : (z * s) ^ k = 1 := by rw [mul_pow, hz, hs, _root_.mul_one]
  have h := weil_self hk hzs
  rwa [weil_mul_left hk hz hs hzs, weil_mul_right hk hz hs hz, weil_mul_right hk hz hs hs, weil_self hk hz,
    weil_self hk hs, _root_.one_mul, _root_.mul_one] at h
end GlobalTheory.HodgeTateLevel
