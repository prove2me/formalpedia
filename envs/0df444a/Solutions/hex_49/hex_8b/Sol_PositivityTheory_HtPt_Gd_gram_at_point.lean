-- Prove2me | solution 1 for PositivityTheory.HtPt.Gd.gram_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:41:24.429047+00:00
-- url     : https://prove2.me/submissions/8025375c-41dc-4d87-b8e9-a0b1cdf8c2f6

import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
import Theorems.hex_22.hex_87.Thm_PositivityTheory_HtPt_Gd_tate_single
import Theorems.hex_d8.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_HT_different_generator_dualInt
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
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {C O : Type} [Field C] [CommRing O]
  [Algebra O C] {E : Type} [Field E] [NumberField E]
variable {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω' : Type} [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
variable [CharZero K] [CharZero C] {κ : O} {P : HTPoint C O c κ N V Ω'} {φ : A →+* O}
  {ι : D.om →ₛₗ[φ] Ω'}
namespace PositivityTheory.HtPt.Gd
theorem _root_.solution (hAK : Function.Injective (algebraMap A K)) (ψ : K →+* C)
    (h : ∀ a, ψ (algebraMap A K a) = algebraMap O C (φ a)) (hred : D.ReducesTo φ P ι)
    {σ : E →+* K} (hσ : ∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap A K).range) {d : A}
    (hd : GeneratesDiff σ d) (l j : Fin N) :
    ∃ z : O, P.e (φ d • eigProj P.ρ (ψ.comp σ) (P.t l)) (P.t j) =
      ψ (D.gram σ d l j) + algebraMap O C ((p : O) ^ R * z) := by
  obtain ⟨-, hdk, -⟩ := different_generator_dualInt A K E σ d hAK hσ hd
  choose u hu using hdk
  choose z hz using hred.e_eq
  refine ⟨∑ k, φ (u k) * z (Pi.single l (RingOfIntegers.basis E k)) (Pi.single j 1), ?_⟩
  rw [← algebraMap_smul C (φ d)]
  simp only [eigProj, HTChart.gram, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, map_sum,
    map_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := hz (Pi.single l (RingOfIntegers.basis E k)) (Pi.single j 1)
  rw [tate_single, tate_single, map_one, Module.End.one_apply] at h1
  have h2 := congrArg ψ (hu k)
  rw [h, map_mul, h] at h2
  simp only [h1, smul_eq_mul, map_mul, map_add, map_natCast, h, h2, RingHom.comp_apply]
  ring
end PositivityTheory.HtPt.Gd
