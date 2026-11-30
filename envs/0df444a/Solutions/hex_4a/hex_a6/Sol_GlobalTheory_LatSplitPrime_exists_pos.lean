-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:21:38.612122+00:00
-- url     : https://prove2.me/submissions/66387a70-8e29-4b85-ae4e-ece81f8440d4

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
import Theorems.hex_cc.hex_fa.Thm_GlobalTheory_LatSplitPrime_denseRange_places
import Theorems.hex_0b.hex_1c.Thm_GlobalTheory_LatSplitPrime_map_herm
import Theorems.hex_de.hex_2d.Thm_GlobalTheory_LatSplitPrime_re_comb
import Theorems.hex_66.hex_83.Thm_GlobalTheory_LatSplitPrime_exists_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r p k : ℕ) (G : Matrix (Fin r) (Fin r) E), k < p → p ≤ r → (∀ τ : E →+* ℂ, ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧ FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) → ∀ (v : Fin k → Fin r → E) (m : Fin k → E), ∃ x : Fin r → E, ∀ τ : E →+* ℂ, 0 < (τ (FD.herm G x x - ∑ i, m i * (FD.herm G x (v i) * FD.herm G (v i) x))).re := by
  intro E _ _ _ r p k G hk hp hsig v m
  have key : ∀ τ : E →+* ℂ, ∃ u : Fin r → ℂ, (∀ i, FD.hermC τ G u (τ ∘ v i) = 0) ∧ 0 < (FD.hermC τ G u u).re := by
    intro τ
    obtain ⟨Q, -, hQ⟩ := hsig τ
    let ext : (Fin p → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
      LinearMap.pi fun a => if h : (a : ℕ) < p then LinearMap.proj (⟨a, h⟩ : Fin p) else 0
    obtain ⟨c, hc, h0⟩ := exists_ker hk
      ((LinearMap.pi fun i => (sesqC τ G).flip (τ ∘ v i)) ∘ₗ Matrix.mulVecLin Q ∘ₗ ext)
    refine ⟨Q *ᵥ ext c, fun i => congrFun h0 i, ?_⟩
    rw [re_comb τ G hQ]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    refine Finset.sum_pos' (fun a _ => ?_) ⟨Fin.castLE hp j, Finset.mem_univ _, ?_⟩
    · by_cases h : (a : ℕ) < p
      · simp [FD.sgn, h, Complex.normSq_nonneg]
      · simp [ext, h]
    · have hj' : c j ≠ 0 := hj
      simpa [ext, FD.sgn] using hj'
  choose u hu0 hu using key
  let F : (w : InfinitePlace E) → (Fin r → InfinitePlace E → ℂ) → ℝ := fun w z =>
    (FD.hermC w.embedding G (fun a => z a w) (fun a => z a w) - ∑ i, w.embedding (m i) *
      (FD.hermC w.embedding G (fun a => z a w) (w.embedding ∘ v i) *
        FD.hermC w.embedding G (w.embedding ∘ v i) (fun a => z a w))).re
  have hF : ∀ w, Continuous (F w) := fun w => by
    simp only [F, FD.hermC]
    fun_prop
  have hd : DenseRange (Pi.map fun (_ : Fin r) (x : E) (w : InfinitePlace E) => w.embedding x) :=
    DenseRange.piMap fun _ => denseRange_places
  have hne : ∀ w, 0 < F w fun a w => u w.embedding a := fun w => by
    have e : F w (fun a w => u w.embedding a) = (FD.hermC w.embedding G (u w.embedding) (u w.embedding)).re := by
      simp only [F, hu0, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [e]
    exact hu _
  have hU : IsOpen (⋂ w, {z | 0 < F w z}) := isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (hF w)
  obtain ⟨x, hx⟩ := hd.exists_mem_open hU ⟨fun a w => u w.embedding a, Set.mem_iInter.2 hne⟩
  refine ⟨x, fun τ => ?_⟩
  have h1 : 0 < F (InfinitePlace.mk τ) (fun a w => w.embedding (x a)) := Set.mem_iInter.1 hx (InfinitePlace.mk τ)
  have h2 : 0 < ((InfinitePlace.mk τ).embedding
      (FD.herm G x x - ∑ i, m i * (FD.herm G x (v i) * FD.herm G (v i) x))).re := by
    simp only [map_sub, map_sum, map_mul, map_herm]
    exact h1
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · rwa [h] at h2
  · rwa [h, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re] at h2
end GlobalTheory.LatSplitPrime
