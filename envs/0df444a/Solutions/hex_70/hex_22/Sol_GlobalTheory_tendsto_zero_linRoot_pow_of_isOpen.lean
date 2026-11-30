-- Prove2me | solution 1 for GlobalTheory.tendsto_zero_linRoot_pow_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:08:22.436033+00:00
-- url     : https://prove2.me/submissions/ea368bf9-c2c6-428f-8f4f-e460d964ab3e

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRoots
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_linRoot_add_smul_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {α : Type} (l : Filter α) {ι : Type} [Fintype ι]
    {N : ℕ} (Λ : α → MvPolynomial (ι × Fin N) ℝ →ₗ[ℝ] ℝ) (d : ℕ) (U : Set (ι → Fin N → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty)
    (hlim : ∀ u ∈ U, Tendsto (fun a => Λ a (linRoot u ^ d)) l (𝓝 0))
    (v : ι → Fin N → ℝ) : Tendsto (fun a => Λ a (linRoot v ^ d)) l (𝓝 0) := by
  obtain ⟨u₀, hu₀⟩ := hne
  let T : Submodule ℝ (MvPolynomial (ι × Fin N) ℝ) :=
    { carrier := {P | Tendsto (fun a => Λ a P) l (𝓝 0)}
      add_mem' := fun {P Q} hP hQ => by
        simpa only [Set.mem_setOf_eq, map_add, add_zero] using hP.add hQ
      zero_mem' := by simpa only [Set.mem_setOf_eq, map_zero] using tendsto_const_nhds
      smul_mem' := fun c P hP => by
        simpa only [Set.mem_setOf_eq, map_smul, smul_eq_mul, mul_zero] using hP.const_mul c }
  show linRoot v ^ d ∈ T
  by_contra hv
  obtain ⟨φ, hφv, hφT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hφ : ∀ P ∈ T, φ P = 0 := fun P hP =>
    (Submodule.mem_bot ℝ).mp (hφT ▸ Submodule.mem_map_of_mem hP)
  set w := v - u₀ with hw
  let q : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
    Polynomial.monomial k ((d.choose k : ℝ) * φ (linRoot w ^ k * linRoot u₀ ^ (d - k)))
  have hq : ∀ t : ℝ, q.eval t = φ (linRoot (u₀ + t • w) ^ d) := by
    intro t
    rw [linRoot_add_smul_pow, map_sum]
    simp only [q, Polynomial.eval_finset_sum, Polynomial.eval_monomial, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hopen : {t : ℝ | u₀ + t • w ∈ U} ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage (by fun_prop)).mem_nhds (by simpa using hu₀)
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q ((infinite_of_mem_nhds (0 : ℝ) hopen).mono ?_)
    intro t ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hq]
    exact hφ _ (hlim _ ht)
  apply hφv
  have h1 := hq 1
  rw [hq0, one_smul, hw, add_sub_cancel, Polynomial.eval_zero] at h1
  exact h1.symm
end GlobalTheory
