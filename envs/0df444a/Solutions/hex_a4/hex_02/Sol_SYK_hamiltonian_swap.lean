-- Prove2me | solution 1 for SYK.hamiltonian_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:30.764475+00:00
-- url     : https://prove2.me/submissions/5e1b4f5f-9005-4217-a0d0-6c76ebbd40ad

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Theorems.hex_d1.hex_04.Thm_SYK_MajoranaSystem_anticommute
public import Theorems.hex_b3.hex_f8.Thm_SYK_MajoranaSystem_listProduct_eq_sign_smul_of_perm
public import Theorems.hex_c7.hex_32.Thm_SYK_MajoranaSystem_majorana_sq
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero


section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK
namespace MajoranaSystem
variable {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
private theorem exists_generator_swap (i j : Fin N) (hij : i ≠ j) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      U * M.ψ i = M.ψ j * U ∧
      U * M.ψ j = M.ψ i * U ∧
      ∀ k, k ≠ i → k ≠ j → U * M.ψ k = -(M.ψ k * U) := by
  let U : A := M.ψ i + M.ψ j
  let V : A := (1 / 2 : ℂ) • U
  have hanti : M.ψ i * M.ψ j + M.ψ j * M.ψ i = 0 := by
    simpa [hij] using M.majorana_rel i j
  have hU2 : U * U = (2 : A) := by
    dsimp [U]
    calc
      (M.ψ i + M.ψ j) * (M.ψ i + M.ψ j) =
          (M.ψ i * M.ψ i + M.ψ j * M.ψ j) +
            (M.ψ i * M.ψ j + M.ψ j * M.ψ i) := by noncomm_ring
      _ = 2 := by
        rw [M.majorana_sq, M.majorana_sq, hanti]
        norm_num
  have hhalf : (1 / 2 : ℂ) • (2 : A) = 1 := by
    have htwo : (2 : A) = (2 : ℂ) • (1 : A) := by
      simp only [two_smul]
      norm_num
    rw [htwo, smul_smul]
    norm_num
  have hUV : U * V = 1 := by
    change U * ((1 / 2 : ℂ) • U) = 1
    rw [Algebra.mul_smul_comm, hU2]
    exact hhalf
  have hVU : V * U = 1 := by
    change ((1 / 2 : ℂ) • U) * U = 1
    rw [Algebra.smul_mul_assoc, hU2]
    exact hhalf
  refine ⟨U, V, hUV, hVU, ?_, ?_, ?_⟩
  · dsimp [U]
    simp only [add_mul, mul_add, M.majorana_sq]
    abel
  · dsimp [U]
    simp only [add_mul, mul_add, M.majorana_sq]
    abel
  · intro k hki hkj
    dsimp [U]
    rw [add_mul, mul_add, M.anticommute (Ne.symm hki),
      M.anticommute (Ne.symm hkj)]
    abel
private theorem exists_generator_swap_action (i j : Fin N) (hij : i ≠ j) :
    ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      ∀ k : Fin N,
        U * M.ψ k =
          (if k = i ∨ k = j then (1 : ℂ) else -1) •
            (M.ψ (Equiv.swap i j k) * U) := by
  obtain ⟨U, V, hUV, hVU, hi, hj, hother⟩ := M.exists_generator_swap i j hij
  refine ⟨U, V, hUV, hVU, ?_⟩
  intro k
  by_cases hki : k = i
  · subst k
    simpa [hij] using hi
  by_cases hkj : k = j
  · subst k
    simpa [hij] using hj
  simpa [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj] using
    hother k hki hkj
private theorem mul_listProduct_swap {U : A} (i j : Fin N)
    (hU : ∀ k : Fin N,
      U * M.ψ k =
        (if k = i ∨ k = j then (1 : ℂ) else -1) •
          (M.ψ (Equiv.swap i j k) * U)) (l : List (Fin N)) :
    U * (l.map M.ψ).prod =
      ((l.map fun k => if k = i ∨ k = j then (1 : ℂ) else -1).prod) •
        ((l.map (fun k => M.ψ (Equiv.swap i j k))).prod * U) := by
  induction l with
  | nil => simp
  | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, hU k, Algebra.smul_mul_assoc, mul_assoc, ih,
        Algebra.mul_smul_comm, smul_smul, mul_assoc]
private theorem orderedIndices_swap_perm {q : ℕ} (i j : Fin N)
    (s : InteractionIndex N q) :
    ((orderedIndices s).map (Equiv.swap i j)).Perm
      (orderedIndices (swapInteractionIndex i j s)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (Finset.sort_nodup _ _).map (Equiv.swap i j).injective
  · exact Finset.sort_nodup _ _
  · ext k
    simp [orderedIndices, swapInteractionIndex]
private theorem psiProduct_swap {q : ℕ} {U : A} (i j : Fin N)
    (hU : ∀ k : Fin N,
      U * M.ψ k =
        (if k = i ∨ k = j then (1 : ℂ) else -1) •
          (M.ψ (Equiv.swap i j k) * U)) (s : InteractionIndex N q) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      U * M.psiProduct s =
        c • (M.psiProduct (swapInteractionIndex i j s) * U) := by
  let ε : Fin N → ℂ := fun k => if k = i ∨ k = j then 1 else -1
  have hε (l : List (Fin N)) : (l.map ε).prod = 1 ∨ (l.map ε).prod = -1 := by
    induction l with
    | nil => simp
    | cons k l ih =>
        rcases ih with ih | ih <;> by_cases hk : k = i ∨ k = j <;>
          simp [ε, hk, ih]
  have hword := M.mul_listProduct_swap i j hU (orderedIndices s)
  obtain ⟨c, hc, hreorder⟩ := M.listProduct_eq_sign_smul_of_perm
    ((orderedIndices s).map (Equiv.swap i j))
    (orderedIndices (swapInteractionIndex i j s))
    (orderedIndices_swap_perm i j s)
  have hreorder' :
      ((orderedIndices s).map (fun k => M.ψ (Equiv.swap i j k))).prod =
        c • ((orderedIndices (swapInteractionIndex i j s)).map M.ψ).prod := by
    simpa only [List.map_map, Function.comp_def] using hreorder
  refine ⟨(orderedIndices s |>.map ε).prod * c, ?_, ?_⟩
  · rcases hε (orderedIndices s) with h | h <;> rcases hc with hc | hc <;>
      simp [h, hc]
  · change U * (orderedIndices s |>.map M.ψ).prod = _
    rw [hword]
    change _ = _ • ((orderedIndices (swapInteractionIndex i j s) |>.map M.ψ).prod * U)
    rw [hreorder', Algebra.smul_mul_assoc, smul_smul]
private theorem interactionOperator_swap {q : ℕ} {U : A} (i j : Fin N)
    (hU : ∀ k : Fin N,
      U * M.ψ k =
        (if k = i ∨ k = j then (1 : ℂ) else -1) •
          (M.ψ (Equiv.swap i j k) * U)) (s : InteractionIndex N q) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      U * M.interactionOperator s =
        c • (M.interactionOperator (swapInteractionIndex i j s) * U) := by
  obtain ⟨c, hc, hpsi⟩ := M.psiProduct_swap i j hU s
  refine ⟨c, hc, ?_⟩
  simp only [interactionOperator, Algebra.mul_smul_comm, hpsi,
    Algebra.smul_mul_assoc]
  rw [smul_comm]
private theorem exists_interaction_swap_sign {q : ℕ} {U : A} (i j : Fin N)
    (hU : ∀ k : Fin N,
      U * M.ψ k =
        (if k = i ∨ k = j then (1 : ℂ) else -1) •
          (M.ψ (Equiv.swap i j k) * U)) :
    ∃ c : InteractionIndex N q → ℝ,
      (∀ s, c s = 1 ∨ c s = -1) ∧
      ∀ s, U * M.interactionOperator s =
        (c s : ℂ) • (M.interactionOperator (swapInteractionIndex i j s) * U) := by
  classical
  have h (s : InteractionIndex N q) : ∃ r : ℝ,
      (r = 1 ∨ r = -1) ∧
      U * M.interactionOperator s =
        (r : ℂ) • (M.interactionOperator (swapInteractionIndex i j s) * U) := by
    obtain ⟨c, hc, heq⟩ := M.interactionOperator_swap i j hU s
    rcases hc with hc | hc
    · exact ⟨1, Or.inl rfl, by simpa [hc] using heq⟩
    · exact ⟨-1, Or.inr rfl, by simpa [hc] using heq⟩
  choose c hc heq using h
  exact ⟨c, hc, heq⟩
private theorem interactionSum_swap {q : ℕ} (i j : Fin N)
    (U V : A) (hUV : U * V = 1)
    (c J : InteractionIndex N q → ℝ)
    (hO : ∀ s, U * M.interactionOperator s =
      (c s : ℂ) • (M.interactionOperator (swapInteractionIndex i j s) * U)) :
    U * (∑ s : InteractionIndex N q,
        (J s : ℂ) • M.interactionOperator s) * V =
      ∑ s : InteractionIndex N q,
        ((c (swapInteractionIndex i j s) * J (swapInteractionIndex i j s) : ℝ) : ℂ) •
          M.interactionOperator s := by
  classical
  have hterm (s : InteractionIndex N q) :
      U * ((J s : ℂ) • M.interactionOperator s) * V =
        ((J s * c s : ℝ) : ℂ) •
          M.interactionOperator (swapInteractionIndex i j s) := by
    rw [Algebra.mul_smul_comm, hO s, smul_smul,
      Algebra.smul_mul_assoc, mul_assoc, hUV, mul_one]
    congr 1
    exact (Complex.ofReal_mul _ _).symm
  calc
    U * (∑ s : InteractionIndex N q,
        (J s : ℂ) • M.interactionOperator s) * V =
        ∑ s : InteractionIndex N q,
          U * ((J s : ℂ) • M.interactionOperator s) * V := by
            rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ s : InteractionIndex N q,
          ((J s * c s : ℝ) : ℂ) •
            M.interactionOperator (swapInteractionIndex i j s) := by
            exact Finset.sum_congr rfl (fun s _ => hterm s)
    _ = ∑ s : InteractionIndex N q,
          ((c (swapInteractionIndex i j s) * J (swapInteractionIndex i j s) : ℝ) : ℂ) •
            M.interactionOperator s := by
            apply Fintype.sum_equiv (swapInteractionEquiv i j)
            intro s
            simp [swapInteractionEquiv, swapInteractionIndex_swap, mul_comm]
end MajoranaSystem
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK
namespace SYK
theorem _root_.solution (P : Params) {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (M : MajoranaSystem P.N A) (i j : Fin P.N) (hij : i ≠ j) :
    ∃ c : InteractionIndex P.N P.q → ℝ,
      (∀ s, c s = 1 ∨ c s = -1) ∧
      ∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
        ∀ J : InteractionIndex P.N P.q → ℝ,
          hamiltonian P M
            (fun s => c s * J (MajoranaSystem.swapInteractionIndex i j s)) =
            U * hamiltonian P M J * V := by
  obtain ⟨U, V, hUV, hVU, hU⟩ := M.exists_generator_swap_action i j hij
  obtain ⟨c, hc, hO⟩ := M.exists_interaction_swap_sign i j hU
  refine ⟨fun s => c (MajoranaSystem.swapInteractionIndex i j s),
    fun s => hc _, U, V, hUV, hVU, ?_⟩
  intro J
  exact (M.interactionSum_swap i j U V hUV c J hO).symm
end SYK
