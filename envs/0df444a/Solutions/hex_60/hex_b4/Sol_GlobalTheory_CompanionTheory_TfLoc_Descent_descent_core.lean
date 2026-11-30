-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.Descent.descent_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:36:50.6417+00:00
-- url     : https://prove2.me/submissions/83d0f064-6a68-40bc-a29b-c7714867f10f

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty
import Theorems.hex_b8.hex_6c.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_exists_free_gens
import Theorems.hex_4d.hex_85.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_coset_of_factor
import Theorems.hex_b9.hex_e2.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_exists_of_fixed
import Theorems.hex_b8.hex_a4.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_sum_pow_fixed
import Theorems.hex_4f.hex_49.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_pow_mem_int
import Theorems.hex_6c.hex_2f.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_exists_pow_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
namespace GlobalTheory.CompanionTheory.TfLoc.Descent
theorem _root_.solution {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field E] [ValuativeRel E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] {n ℓ : ℕ} (σ : E ≃ₐ[k] E)
    (hσ : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ)
    (hint : ∀ x ∈ intO E, σ x ∈ intO E)
    (hkE : ∀ a ∈ intO k, algebraMap k E a ∈ intO E)
    (hℓ0 : 0 < ℓ) (hℓ : σ ^ ℓ = 1) (x y : Fin ℓ → E)
    (hxy : ∀ i, x i ∈ intO E ∧ y i ∈ intO E)
    (hd : ∀ j < ℓ, ∑ i, x i * (σ ^ j) (y i) = if j = 0 then 1 else 0)
    (g : GL (Fin n) E) (hg : g⁻¹ * sigmaGL σ g ∈ unitGL (n := Fin n) E) :
    ∃ y : GL (Fin n) k, (incl y)⁻¹ * g ∈ unitGL (n := Fin n) E := by
  classical
  obtain ⟨u, hu⟩ := hg
  set G : Matrix (Fin n) (Fin n) E := (g : Matrix (Fin n) (Fin n) E) with hG
  let H : Matrix (Fin n) (Fin n) E := ((g⁻¹ * sigmaGL σ g : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
  have hHint : ∀ a b, H a b ∈ intO E := by
    intro a b
    have h1 : H a b = ((u : Matrix (Fin n) (Fin n) (intO E)) a b : E) := by
      simp only [H, ← hu]; rfl
    rw [h1]
    exact ((u : Matrix (Fin n) (Fin n) (intO E)) a b).2
  have hGH : G.map σ = G * H := by
    have h1 : g * (g⁻¹ * sigmaGL σ g) = sigmaGL σ g := by group
    exact (congrArg Units.val h1).symm
  choose Hj hHj hGj using exists_pow_factor σ hint G H hHint hGH
  let C : Fin ℓ → Matrix (Fin n) (Fin n) E :=
    fun i => ∑ j ∈ Finset.range ℓ, ((σ ^ j) (y i)) • Hj j
  have hCint : ∀ i a b, C i a b ∈ intO E := by
    intro i a b
    simp only [C, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Subring.sum_mem _ fun j _ =>
      (intO E).mul_mem (pow_mem_int σ hint j _ (hxy i).2) (hHj j a b)
  let T : Fin ℓ → Fin n → Fin n → E := fun i p m => ∑ j ∈ Finset.range ℓ, (σ ^ j) (y i * G p m)
  have hT : ∀ i p m, T i p m = (G * C i) p m := by
    intro i p m
    simp only [T, C, Matrix.mul_sum, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hGj j, map_mul]
    rfl
  have hfix : ∀ i p m, ∃ a : k, algebraMap k E a = T i p m := fun i p m =>
    exists_of_fixed σ hσ _ (sum_pow_fixed σ hℓ _)
  choose S hS using hfix
  have hrec : ∀ p m, G p m = ∑ i, x i * T i p m := by
    intro p m
    simp only [T, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j ∈ Finset.range ℓ, ∑ i, x i * ((σ ^ j) (y i) * (σ ^ j) (G p m)) =
        if j = 0 then G p m else 0 := by
      intro j hj
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, hd j (Finset.mem_range.1 hj)]
      split_ifs with h0
      · subst h0; simp
      · simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range ℓ) 0]
    simp [hℓ0]
  obtain ⟨r, b, hb, hbw, hwb⟩ := exists_free_gens (R := intO k) (K := k)
    (fun (q : Fin ℓ × Fin n) p => S q.1 p q.2)
  choose c hc using fun s => (Submodule.mem_span_range_iff_exists_fun (intO k)).1 (hbw s)
  choose a ha using fun q => (Submodule.mem_span_range_iff_exists_fun (intO k)).1 (hwb q)
  have hbp : ∀ s p, b s p = ∑ q, (c s q : k) * S q.1 p q.2 := by
    intro s p
    rw [← hc s]
    simp [Finset.sum_apply, Subring.smul_def]
  have hwp : ∀ (i : Fin ℓ) (m p : Fin n), S i p m = ∑ s, (a (i, m) s : k) * b s p := by
    intro i m p
    have h1 := congrFun (ha (i, m)) p
    simpa [Finset.sum_apply, Subring.smul_def] using h1.symm
  let Y : Matrix (Fin n) (Fin r) k := fun p s => b s p
  let B : Matrix (Fin n) (Fin r) E :=
    fun m' s => ∑ q : Fin ℓ × Fin n, algebraMap k E (c s q : k) * C q.1 m' q.2
  let A : Matrix (Fin r) (Fin n) E :=
    fun s m => ∑ i, x i * algebraMap k E (a (i, m) s : k)
  have h1 : Y.map (algebraMap k E) = G * B := by
    ext p s
    have e1 : (Y.map (algebraMap k E)) p s =
        ∑ q : Fin ℓ × Fin n, algebraMap k E (c s q : k) * T q.1 p q.2 := by
      show algebraMap k E (b s p) = _
      rw [hbp, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, hS]
    rw [e1, Matrix.mul_apply]
    show _ = ∑ m', G p m' * ∑ q : Fin ℓ × Fin n, algebraMap k E (c s q : k) * C q.1 m' q.2
    simp only [hT, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m' _ => ?_
    ring
  have h2 : G = Y.map (algebraMap k E) * A := by
    ext p m
    rw [hrec p m, Matrix.mul_apply]
    show _ = ∑ s, algebraMap k E (b s p) * ∑ i, x i * algebraMap k E (a (i, m) s : k)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hS i p m, hwp i m p, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]
    ring
  refine coset_of_factor g Y hb A B ?_ ?_ h1 h2
  · intro s m
    exact Subring.sum_mem _ fun i _ => (intO E).mul_mem (hxy i).1 (hkE _ (a (i, m) s).2)
  · intro m' s
    exact Subring.sum_mem _ fun q _ => (intO E).mul_mem (hkE _ (c s q).2) (hCint _ _ _)
end GlobalTheory.CompanionTheory.TfLoc.Descent
