-- Prove2me | solution 1 for P2M_GlobalTheory_OpenOmega_cn__apply_51f91a1d6a99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:00:56.458291+00:00
-- url     : https://prove2.me/submissions/57c063c3-352f-48d9-932e-de8a7cdc17d3

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_75.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiInjectiveCriterion
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OpenOmega
variable {p : ℕ} {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {GG : PDivGroup p R}
namespace GlobalTheory.OpenOmega
theorem _root_.solution (θ : TorsionMap G GG) (n : ℕ) (hs : PtSurj θ n) (w : Wmod G) :
    cnθ θ n hs w = Phi (univPt θ n hs).1 (univPt_spec θ n hs).1 w := rfl
end GlobalTheory.OpenOmega
