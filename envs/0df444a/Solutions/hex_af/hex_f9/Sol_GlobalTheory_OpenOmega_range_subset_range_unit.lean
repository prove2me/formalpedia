-- Prove2me | solution 1 for GlobalTheory.OpenOmega.range_subset_range_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:37:02.779758+00:00
-- url     : https://prove2.me/submissions/20bf2cf0-e214-479e-8343-2ee0f200bec9

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_c8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqZeroPointEqOfCotangentFormEq
import Definitions.hex_44.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsInjectiveOpenNearZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fc.hex_c5.Thm_GlobalTheory_SqZeroPt_surjective_sec_zeroSec
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open GlobalTheory.OpenOmega
open GlobalTheory GlobalTheory.OpenOmega
namespace GlobalTheory.OpenOmega
theorem _root_.solution {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {M : Type} [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (z : SpAlg R (TrivSqZeroExt R M) ⟶ G)
    (hz : zeroSec R M ≫ z = η[G]) : Set.range z.left ⊆ Set.range η[G].left := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, rfl⟩ := GlobalTheory.SqZeroPt.surjective_sec_zeroSec R M t
  refine ⟨s, ?_⟩
  rw [← hz]
  exact Scheme.Hom.comp_apply (zeroSec R M).left z.left s
end GlobalTheory.OpenOmega
