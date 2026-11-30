-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.PLAux.pl_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:10:07.480335+00:00
-- url     : https://prove2.me/submissions/eb63ca73-bbff-469c-a06b-9f530dc30734

import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
import Theorems.hex_f2.hex_21.Thm_ReciprocityTheory_AnForm_M_PLAux_prod_sigma
import Theorems.hex_08.hex_c2.Thm_ReciprocityTheory_AnForm_M_PLAux_sum_sigma
import Theorems.hex_f2.hex_6a.Thm_ReciprocityTheory_AnForm_M_PLAux_mInt_zero_fun
import Theorems.hex_73.hex_6e.Thm_ReciprocityTheory_AnForm_M_PLAux_pl_chart
import Theorems.hex_79.hex_4c.Thm_ReciprocityTheory_AnForm_M_PLAux_slice_mInt
import Theorems.hex_8a.hex_a6.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_isClosed_divisorComponent
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
namespace ReciprocityTheory.AnForm.M.PLAux
theorem _root_.solution (A : FinHolAtlas (e + 1) X) (L : LocPot X) (s : X → X → ℂ) {r : ℕ} (m : Fin r → ℕ)
    (W : Fin r → Set X) (B : ∀ k, FinHolAtlas e (W k)) (hL : IsPotential A L)
    (hs : IsSection A L s) (hSNC : IsSNC A L s m W) (hB : ∀ k, HoloMap (B k) A Subtype.val)
    (Φ : Fin e → LocPot X) (hΦ : ∀ k, IsPotential A (Φ k)) (x : X)
    (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (hψ : IsCompatChart A ψ)
    (hψL : ψ.source ⊆ L.U x) (σ : Fin r → Option (Fin (e + 1)))
    (hWψ : ∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0})
    (u : X → ℂ) (hu : A.HoloOn ψ.source u) (hu0 : ∀ y ∈ ψ.source, u y ≠ 0)
    (hsu : ∀ y ∈ ψ.source, s x y = u y * ∏ k, (σ k).elim 1 (fun i => ψ y i ^ m k))
    {V : Set X} (hV : IsOpen V) (hVψ : V ⊆ ψ.source) (hVΦ : ∀ k, V ⊆ (Φ k).U x)
    (hxW : ∀ k, x ∉ W k → V ∩ W k = ∅) {v : X → ℝ} (hv : A.Smooth v) (hvV : tsupport v ⊆ V) :
    mInt A (Fin.cons (LocPot.ofFun v) Φ) (logNormSec L s) =
      ∑ k, (m k : ℝ) * mInt (B k) (fun i => (Φ i).pullback Subtype.val continuous_subtype_val)
          (v ∘ Subtype.val) - mInt A (Fin.cons L Φ) v := by
  classical
  have hℓ : ∀ Φ' : Fin (e + 1) → LocPot X, (∀ i, IsPotential A (Φ' i)) →
      MIntegrable A Φ' (logNormSec L s) :=
    fun Φ' hΦ' => logNormIntegrable A L s m W hL hs hSNC Φ' hΦ'
  have hsu' : ∀ p ∈ ψ.source, s x p =
      u p * ∏ i, ψ p i ^ (((∑ k, if σ k = some i then m k else 0 : ℕ) : ℤ)) := by
    intro p hp
    rw [hsu p hp, prod_sigma σ m (ψ p) (fun k => (σ k).elim 1 (fun i => ψ p i ^ m k)) (fun k => rfl)]
  rw [pl_chart A L s hL hs hℓ Φ hΦ x ψ hψ hψL u hu hu0
    (fun i => ((∑ k, if σ k = some i then m k else 0 : ℕ) : ℤ)) hsu' hV hVψ hVΦ hv hvV]
  congr 1
  rw [sum_sigma σ m (fun i => ∫ w, chartExt ψ v (hypInclAt i w) *
    densHypAt i (fun k => (Φ k).φ x ∘ ψ.symm) w)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  cases hσ : σ k with
  | none =>
    simp only [reduceCtorEq, if_false, Finset.sum_const_zero]
    refine (mInt_zero_fun (B k) _ (fun p => ?_)).symm
    show v p.1 = 0
    by_contra hne
    have hp : p.1 ∈ tsupport v := subset_tsupport _ hne
    have hpψ := hVψ (hvV hp)
    have hmem : p.1 ∈ W k ∩ ψ.source := ⟨p.2, hpψ⟩
    rw [hWψ k] at hmem
    obtain ⟨i, hi, -⟩ := hmem.2
    rw [hσ] at hi
    exact absurd hi (by simp)
  | some i =>
    simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    haveI : CompactSpace (W k) :=
      isCompact_iff_compactSpace.1 (SimpleNormalCrossingSliceCharts.isClosed_divisorComponent A L s m W hSNC k).isCompact
    have hWψ' : W k ∩ ψ.source = {p ∈ ψ.source | ψ p i = 0} := by
      rw [hWψ k, hσ]
      ext y
      simp
    exact (slice_mInt (B k) (hB k) Φ hΦ hψ hWψ' x hV hVψ hVΦ (hxW k) hv hvV).symm
end ReciprocityTheory.AnForm.M.PLAux
