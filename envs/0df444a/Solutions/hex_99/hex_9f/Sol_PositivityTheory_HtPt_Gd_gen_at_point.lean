-- Prove2me | solution 1 for PositivityTheory.HtPt.Gd.gen_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:41:23.456771+00:00
-- url     : https://prove2.me/submissions/5267b541-2c96-4525-96f3-74fc1c4cd2a5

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
theorem _root_.solution (hAK : Function.Injective (algebraMap A K))
    (hOC : Function.Injective (algebraMap O C)) (hφ : Function.Injective φ) (ψ : K →+* C)
    (h : ∀ a, ψ (algebraMap A K a) = algebraMap O C (φ a)) (hred : D.ReducesTo φ P ι)
    {σ : E →+* K} (hσ : ∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap A K).range) {d : A}
    (hd : GeneratesDiff σ d) {π : O} (hπ : κ * π ∣ (p : O) ^ R) (J : D.omHT σ → Ω')
    (hJ : ∀ (z : D.omHT σ) (y : D.om), (y : Ω) = d • (z : Ω) → φ d • J z = ι y) (l : Fin N) :
    ∃ y ∈ P.omHT (ψ.comp σ), J ⟨_, qgen_mem D σ l⟩ =
      eigProj P.ρΩ (ψ.comp σ) (P.ht (P.t l)) + π • y := by
  obtain ⟨hd0, hdk, -⟩ := different_generator_dualInt A K E σ d hAK hσ hd
  choose u hu using hdk
  let y0 : D.om := ⟨D.h (Pi.single l 1), D.h_mem _⟩
  let y : D.om := ∑ k, u k • ⟨D.ρΩ (RingOfIntegers.basis E k) y0, D.om_stable _ _ y0.2⟩
  have h1 := hJ ⟨_, qgen_mem D σ l⟩ y (by
    simp only [y, eigProj, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← algebraMap_smul K (u k), hu, ← algebraMap_smul K d, smul_smul])
  have h2 : ι y = φ d • eigProj P.ρΩ (ψ.comp σ) (ι y0) := by
    simp only [y, eigProj, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, map_sum,
      LinearMap.map_smulₛₗ, hred.lin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← algebraMap_smul C (φ (u k)), ← h, hu, ← algebraMap_smul C (φ d), smul_smul, map_mul, h]
    rfl
  have hd1 : algebraMap O C (φ d) ≠ 0 := by
    rw [← h]
    exact (map_ne_zero ψ).2 hd0
  have h3 : J ⟨_, qgen_mem D σ l⟩ = eigProj P.ρΩ (ψ.comp σ) (ι y0) := by
    rw [h2, ← algebraMap_smul C (φ d), ← algebraMap_smul C (φ d)] at h1
    exact smul_right_injective Ω' hd1 h1
  obtain ⟨y1, hy1, e1⟩ := hred.ht_eq (Pi.single l 1)
  obtain ⟨x1, hx1, e2⟩ := P.κ_mem y1 hy1
  obtain ⟨r, hr⟩ := hπ
  refine ⟨r • eigProj P.ρΩ (ψ.comp σ) (P.ht x1), Submodule.smul_mem _ _ (proj_ht_mem P _ hx1), ?_⟩
  rw [h3, e1, tate_single, map_one, Module.End.one_apply, map_add, e2, ← Nat.cast_smul_eq_nsmul O,
    Nat.cast_pow, hr, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul, smul_smul]
  congr 2
  ring
end PositivityTheory.HtPt.Gd
