-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.range_vE_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:23:41.965494+00:00
-- url     : https://prove2.me/submissions/56724cce-4331-481e-a806-56c40b77e921

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_2b.hex_f5.Thm_Formalism_L2_DIV_good_part_spec
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_7c.hex_fd.Thm_Formalism_L2_DIV_level_part_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
variable {B ℓ} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
  (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ)
include hv0 h hX
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution : LinearMap.range (B.vE ℓ).mulVecLin ≤
    LinearMap.range (B.S.lvlE B.r ℓ.P ℓ.ψ).mulVecLin := by
  have h1 := good_part_spec K B.S G B.r ℓ.X hX ℓ.P ℓ.ψ
  have h2 := level_part_spec K B.S G B.r ℓ.P ℓ.ψ
  have h3 := (image_idempotent_spec K B.S.dim (B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ))).2
  calc LinearMap.range (B.vE ℓ).mulVecLin ≤ B.S.lvlPart B.r ℓ.P ℓ.ψ := by
        rw [show B.vE ℓ = B.S.V0E B.r ℓ.X ℓ.P ℓ.ψ from rfl, h1]; exact inf_le_right
    _ = LinearMap.range (B.S.lvlE B.r ℓ.P ℓ.ψ).mulVecLin := by rw [← h2, ← h3]; rfl
end Formalism.L2.DIV.BlockDat
