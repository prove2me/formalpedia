-- Prove2me | solution 1 for GlobalTheory.T.cotangent_rank_eq_omega_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:37:24.966243+00:00
-- url     : https://prove2.me/submissions/20054998-05a9-4065-8714-56c46cf549ab

import Mathlib
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentRankEqOmegaRank
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentRankEqOmegaRankStatement
import Theorems.hex_c8.hex_1c.Thm_GlobalTheory_GroupBplus_CotRank_finrank_cot_one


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
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (GG : PDivGroup p R) (θ : TorsionMap A GG) (c : Pdiv.omega A →ₗ[R] GG.omega), θ.IsOmega c → ∀ (k : Type) [Field k] [Algebra R k] [CharP k p], Module.finrank k (k ⊗[R] Cot R (GG.A 1)) = Module.finrank k (k ⊗[R] Pdiv.omega A) := by
  first | exact @GlobalTheory.GroupBplus.CotRank.finrank_cot_one | exact GlobalTheory.GroupBplus.CotRank.finrank_cot_one | (intros; apply GlobalTheory.GroupBplus.CotRank.finrank_cot_one <;> assumption)
end _root_.GlobalTheory.T
