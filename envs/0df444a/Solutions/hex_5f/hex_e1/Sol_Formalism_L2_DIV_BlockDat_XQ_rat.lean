-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.XQ_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:50:23.016771+00:00
-- url     : https://prove2.me/submissions/49f45298-4470-49d2-86cb-8250f442502d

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
import Theorems.hex_7b.hex_2f.Thm_Formalism_L2_DIV_BlockDat_HV_rat
import Theorems.hex_19.hex_f2.Thm_Formalism_L2_DIV_BlockDat_HV_pos
import Theorems.hex_4f.hex_1a.Thm_Formalism_L2_DIV_BlockDat_Pq_orth
import Theorems.hex_9e.hex_e5.Thm_Formalism_DivisionValues_ConjugateWeightGram_star_mem_cmMax
import Theorems.hex_07.hex_32.Thm_Formalism_L2_DIV_quotEqRestrRat
import Theorems.hex_fa.hex_7d.Thm_Formalism_L2_DIV_restrFrameRatHerm
import Theorems.hex_ed.hex_9b.Thm_Formalism_L2_DIV_star_mem_cmMax
import Theorems.hex_d0.hex_ce.Thm_Formalism_L2_DIV_subE_rat
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_L2_DIV_isCMSub_cmMax__3b92c5b81347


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
theorem _root_.solution (hr : SubHasRatBasis (B.Z0 ℓ Z)) : IsRatHerm (cmMax K) (B.HZ ℓ Z) (B.XQ ℓ Z) := by
  have hE : ∀ i a, B.zE ℓ Z i a ∈ cmMax K := fun i a => subE_rat (B.Z0 ℓ Z) hr i a
  have e : B.XQ ℓ Z = restrFrame (B.zE ℓ Z) (B.HV ℓ) :=
    quotEqRestrRat K (cmMax K) (isCMSub_cmMax' K) _ _ (B.HV ℓ) (HV_pos hv0 h hX) (B.zE ℓ Z) (B.Pq ℓ Z) hE
      (Pq_orth hv0 h hX)
  rw [e]
  exact (restrFrameRatHerm K (cmMax K) (isCMSub_cmMax' K) (fun a ha => star_mem_cmMax ha) _ _ (B.HV ℓ)
    (HV_rat hv0 h hX) (HV_pos hv0 h hX) (B.zE ℓ Z) (subspace_image_spec K _ (B.Z0 ℓ Z)).1 hE).1
end Formalism.L2.DIV.BlockDat
