-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.lPr_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:54:14.491005+00:00
-- url     : https://prove2.me/submissions/20fc80a9-397b-4755-be49-cb8814de8d26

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
import Theorems.hex_18.hex_de.Thm_Formalism_L2_DIV_BlockDat_vPr_orth
import Theorems.hex_4f.hex_1a.Thm_Formalism_L2_DIV_BlockDat_Pq_orth
import Theorems.hex_4d.hex_8c.Thm_Formalism_L2_DIV_BlockDat_range_vE_le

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
theorem _root_.solution : Function.Surjective (B.lPr ℓ Z).mulVec := by
  intro y
  obtain ⟨u, hu⟩ := range_vE_le hv0 h hX (⟨(B.zE ℓ Z).mulVec y, rfl⟩ :
    (B.vE ℓ).mulVecLin ((B.zE ℓ Z).mulVec y) ∈ LinearMap.range (B.vE ℓ).mulVecLin)
  refine ⟨u, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hu
  unfold lPr
  rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (B.vPr ℓ),
    (vPr_orth hv0 h hX).1, Matrix.one_mulVec, Matrix.mulVec_mulVec, (Pq_orth hv0 h hX).1,
    Matrix.one_mulVec]
end Formalism.L2.DIV.BlockDat
