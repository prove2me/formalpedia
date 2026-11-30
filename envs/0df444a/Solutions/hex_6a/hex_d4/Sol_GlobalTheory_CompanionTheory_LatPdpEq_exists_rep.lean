-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatPdpEq.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:59:23.7963+00:00
-- url     : https://prove2.me/submissions/7f5762c2-b6fe-4607-8fdf-f6fe5747b68b

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_5c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPow
import Definitions.hex_06.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeXiMulDpowSucc
import Definitions.hex_b1.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationComapSpanPow
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_CompanionTheory_LatPdpEq_dpE_eq_zero
import Theorems.hex_65.hex_95.Thm_GlobalTheory_CompanionTheory_LatSpan_mem_sub_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPdpEq
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l M}
namespace GlobalTheory.CompanionTheory.LatPdpEq
theorem _root_.solution {m : ℕ} (hm : f ξ ^ m = 0) {y : B} (hy : y ∈ Lat.sub f ξ l M) :
    ∃ c : ℕ → W, y = ∑ i ∈ Finset.Ico 0 (m + 1), f (c i) * Lat.dpE f ξ l M i := by
  obtain ⟨n, c, rfl⟩ := (GlobalTheory.CompanionTheory.LatSpan.mem_sub_iff f ξ l M y).1 hy
  refine ⟨fun i => if h : i < n then c ⟨i, h⟩ else 0, ?_⟩
  have h1 : ∑ i : Fin n, f (c i) * Lat.dpE f ξ l M i =
      ∑ i ∈ Finset.range n, f (if h : i < n then c ⟨i, h⟩ else 0) * Lat.dpE f ξ l M i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (if h : i < n then c ⟨i, h⟩ else 0) * Lat.dpE f ξ l M i) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [h1, Nat.Ico_zero_eq_range]
  have h2 := Finset.sum_subset (s₁ := Finset.range n) (s₂ := Finset.range (n + m + 1))
    (f := fun i => f (if h : i < n then c ⟨i, h⟩ else 0) * Lat.dpE f ξ l M i)
    (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
    (fun i _ hi => by simp only [Finset.mem_range] at hi; simp [hi])
  have h3 := Finset.sum_subset (s₁ := Finset.range (m + 1)) (s₂ := Finset.range (n + m + 1))
    (f := fun i => f (if h : i < n then c ⟨i, h⟩ else 0) * Lat.dpE f ξ l M i)
    (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
    (fun i _ hi => by
      simp only [Finset.mem_range] at hi
      simp only [dpE_eq_zero f ξ l M hm (show m ≤ i by omega), mul_zero])
  exact h2.trans h3.symm
end GlobalTheory.CompanionTheory.LatPdpEq
