-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.PtBasic.two_mul_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:09:52.849947+00:00
-- url     : https://prove2.me/submissions/b315b82b-4e9c-4498-9055-6e6b4cd63058

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
import Theorems.hex_53.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_ht_surjective
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_e_skew
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_finite_V
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open GlobalTheory.CompanionTheory.Ar.HT.PtBasic
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)
include P
namespace GlobalTheory.CompanionTheory.Ar.HT.PtBasic
theorem _root_.solution : 2 * finrank C Ω = finrank C V := by
  haveI := finite_V P
  have hrefl : LinearMap.BilinForm.IsRefl P.e := fun x y h => by rw [e_skew P y x, h, neg_zero]
  have horth : LinearMap.BilinForm.orthogonal P.e (LinearMap.ker P.ht) = LinearMap.ker P.ht := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def,
      LinearMap.mem_ker]
    rw [P.lagr x]
    refine forall₂_congr fun y _ => ?_
    rw [e_skew P y x, neg_eq_zero]
  have htop : LinearMap.BilinForm.orthogonal P.e ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx
    exact (Submodule.mem_bot C).mpr (P.nondeg x fun y => hx y Submodule.mem_top)
  have h1 := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl (LinearMap.ker P.ht)
  rw [horth, htop, inf_bot_eq, finrank_bot, add_zero] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker P.ht
  rw [LinearMap.range_eq_top.mpr (ht_surjective P), finrank_top] at h2
  omega
end GlobalTheory.CompanionTheory.Ar.HT.PtBasic
