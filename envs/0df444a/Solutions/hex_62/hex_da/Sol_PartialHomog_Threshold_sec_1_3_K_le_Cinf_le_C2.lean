-- Prove2me | solution 1 for PartialHomog.Threshold.sec_1_3_K_le_Cinf_le_C2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:45:56.992767+00:00
-- url     : https://prove2.me/submissions/ea2f0385-46ed-4281-a752-fc9bee0c6a8c

import Mathlib
import Definitions.hex_dd.hex_96.Def_PartialHomog_Threshold_Components
import Definitions.hex_4b.hex_1d.Def_PartialHomog_Threshold_Circuit
import Definitions.hex_37.hex_42.Def_PartialHomog_Threshold_Complexity

open MvPolynomial

open PartialHomog.Threshold

namespace P2M_62dae8e5

variable {F : Type*} [Field F] {N K : ℕ}

lemma hc2_X (a : Fin N) : homogeneousComponent 2 (X a : MvPolynomial (Fin N) F) = 0 := by
  rw [homogeneousComponent_of_mem (isHomogeneous_X F a)]; simp

lemma hc2_C (c : F) : homogeneousComponent 2 (C c : MvPolynomial (Fin N) F) = 0 := by
  rw [homogeneousComponent_of_mem (isHomogeneous_C (Fin N) c)]; simp

lemma hc2_mem (Φ : Circuit F N K) : ∀ (t : ℕ) (ht : t < Φ.size),
    homogeneousComponent 2 (Φ.value ⟨t, ht⟩) ∈
      Submodule.span F (Set.range fun p : Φ.prodGates => homogeneousComponent 2 (Φ.value p)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases hp : Φ.IsProdGate ⟨t, ht⟩
    · exact Submodule.subset_span ⟨⟨⟨t, ht⟩, by simp [Circuit.prodGates, hp]⟩, rfl⟩
    · rw [Circuit.value]
      split
      · rw [hc2_X]; exact Submodule.zero_mem _
      · rw [hc2_C]; exact Submodule.zero_mem _
      · rw [map_list_sum, List.map_map]
        apply list_sum_mem
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨e, -, rfl⟩ := hx
        simp only [Function.comp_apply, map_smul]
        exact Submodule.smul_mem _ _ (ih _ e.2.isLt _)
      · rename_i args hargs heq
        exfalso; apply hp
        unfold Circuit.IsProdGate
        rw [heq]; rfl

lemma lower (ϕ : Fin K → MvPolynomial (Fin N) F) (hquad : IsQuadraticMap ϕ)
    (hli : LinearIndependent F ϕ) (Φ : Circuit F N K) (hΦ : Φ.Computes ϕ) : K ≤ Φ.numProd := by
  set U := Submodule.span F (Set.range fun p : Φ.prodGates => homogeneousComponent 2 (Φ.value p))
    with hU
  have hmem : ∀ s, ϕ s ∈ U := by
    intro s
    have := hc2_mem Φ (Φ.out s).1 (Φ.out s).2
    rw [Fin.eta, hΦ s, homogeneousComponent_eq_self (hquad s)] at this
    exact this
  have hliU : LinearIndependent F (fun s => (⟨ϕ s, hmem s⟩ : U)) :=
    LinearIndependent.of_comp U.subtype hli
  have : Module.Finite F U := Module.Finite.span_of_finite F (Set.finite_range _)
  have h1 := hliU.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := F) (fun p : Φ.prodGates => homogeneousComponent 2 (Φ.value p))
  simp only [Fintype.card_fin, Fintype.card_coe] at h1 h2
  unfold Circuit.numProd
  exact h1.trans h2



lemma value_of_var (Φ : Circuit F N K) (t : ℕ) (ht : t < Φ.size) (a : Fin N)
    (hg : Φ.gate ⟨t, ht⟩ = Gate.var a) : Φ.value ⟨t, ht⟩ = X a := by
  rw [Circuit.value, hg]

lemma value_of_sum (Φ : Circuit F N K) (t : ℕ) (ht : t < Φ.size) (terms : List (F × Fin t))
    (hg : Φ.gate ⟨t, ht⟩ = Gate.sum terms) :
    Φ.value ⟨t, ht⟩ = (terms.map fun e => e.1 • Φ.value ⟨e.2.val, lt_trans e.2.isLt ht⟩).sum := by
  rw [Circuit.value, hg]

lemma value_of_prod (Φ : Circuit F N K) (t : ℕ) (ht : t < Φ.size) (args : List (Fin t))
    (h : 2 ≤ args.length) (hg : Φ.gate ⟨t, ht⟩ = Gate.prod args h) :
    Φ.value ⟨t, ht⟩ = (args.map fun u => Φ.value ⟨u.val, lt_trans u.isLt ht⟩).prod := by
  rw [Circuit.value, hg]

section construction

variable {r : ℕ}

noncomputable def G (α β : Fin r → Fin N → F) (c : Fin K → Fin r → F) (t : ℕ) : Gate F N t :=
  if h1 : t < N then Gate.var ⟨t, h1⟩
  else if h2 : t < N + r then
    Gate.sum (List.ofFn fun a : Fin N => (α ⟨t - N, by omega⟩ a, ⟨a.val, by omega⟩))
  else if h3 : t < N + 2 * r then
    Gate.sum (List.ofFn fun a : Fin N => (β ⟨t - N - r, by omega⟩ a, ⟨a.val, by omega⟩))
  else if h4 : t < N + 3 * r then
    Gate.prod [⟨t - 2 * r, by omega⟩, ⟨t - r, by omega⟩] (by simp)
  else if h5 : t < N + 3 * r + K then
    Gate.sum (List.ofFn fun i : Fin r =>
      (c ⟨t - (N + 3 * r), by omega⟩ i, ⟨N + 2 * r + i.val, by omega⟩))
  else Gate.const 0

noncomputable def circ (α β : Fin r → Fin N → F) (c : Fin K → Fin r → F) : Circuit F N K where
  size := N + 3 * r + K
  gate := fun t => G α β c t.val
  out := fun s => ⟨N + 3 * r + s.val, by omega⟩

variable (α β : Fin r → Fin N → F) (c : Fin K → Fin r → F)

lemma circ_size : (circ α β c).size = N + 3 * r + K := rfl

lemma circ_gate (t : ℕ) (ht : t < (circ α β c).size) : (circ α β c).gate ⟨t, ht⟩ = G α β c t := rfl

lemma value_var (a : Fin N) (ht : a.val < (circ α β c).size) :
    (circ α β c).value ⟨a.val, ht⟩ = X a := by
  apply value_of_var
  rw [circ_gate]
  unfold G
  rw [dif_pos a.isLt]

lemma value_lin (i : Fin r) (ht : N + i.val < (circ α β c).size) :
    (circ α β c).value ⟨N + i.val, ht⟩ = ∑ a, α i a • X a := by
  rw [value_of_sum (circ α β c) (N + i.val) ht
    (List.ofFn fun a : Fin N => (α i a, ⟨a.val, by omega⟩))]
  · rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Function.comp_apply]
    rw [value_var]
  · rw [circ_gate]
    unfold G
    rw [dif_neg (by omega), dif_pos (by omega)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]

lemma value_lin2 (i : Fin r) (ht : N + r + i.val < (circ α β c).size) :
    (circ α β c).value ⟨N + r + i.val, ht⟩ = ∑ a, β i a • X a := by
  rw [value_of_sum (circ α β c) (N + r + i.val) ht
    (List.ofFn fun a : Fin N => (β i a, ⟨a.val, by omega⟩))]
  · rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Function.comp_apply]
    rw [value_var]
  · rw [circ_gate]
    unfold G
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have e : N + r + i.val - N - r = i.val := by omega
    simp only [e, Fin.eta]

lemma value_prod (i : Fin r) (ht : N + 2 * r + i.val < (circ α β c).size) :
    (circ α β c).value ⟨N + 2 * r + i.val, ht⟩ = (∑ a, α i a • X a) * (∑ a, β i a • X a) := by
  rw [value_of_prod (circ α β c) (N + 2 * r + i.val) ht
    [⟨N + i.val, by omega⟩, ⟨N + r + i.val, by omega⟩] (by simp)]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [value_lin, value_lin2]
  · rw [circ_gate]
    unfold G
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have e1 : N + 2 * r + i.val - 2 * r = N + i.val := by omega
    have e2 : N + 2 * r + i.val - r = N + r + i.val := by omega
    simp only [e1, e2]

lemma value_out' (s : Fin K) (ht : N + 3 * r + s.val < (circ α β c).size) :
    (circ α β c).value ⟨N + 3 * r + s.val, ht⟩ =
      ∑ i, c s i • ((∑ a, α i a • X a) * (∑ a, β i a • X a)) := by
  rw [value_of_sum (circ α β c) (N + 3 * r + s.val) ht
    (List.ofFn fun i : Fin r => (c s i, ⟨N + 2 * r + i.val, by omega⟩))]
  · rw [List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Function.comp_apply]
    rw [value_prod]
  · rw [circ_gate]
    unfold G
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos (by rw [circ_size] at ht; omega)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]

lemma value_out (s : Fin K) :
    (circ α β c).value ((circ α β c).out s) =
      ∑ i, c s i • ((∑ a, α i a • X a) * (∑ a, β i a • X a)) :=
  value_out' α β c s ((circ α β c).out s).2

lemma G_isProd (t : ℕ) (h : (G α β c t).isProd = true) : N + 2 * r ≤ t ∧ t < N + 3 * r := by
  unfold G at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> first | omega | simp [Gate.isProd] at h

lemma circ_numProd : (circ α β c).numProd ≤ r := by
  unfold Circuit.numProd Circuit.prodGates
  calc (Finset.univ.filter fun v => (circ α β c).IsProdGate v).card
      ≤ (Finset.univ.image fun i : Fin r =>
          (⟨N + 2 * r + i.val, by simp [circ_size]; omega⟩ : Fin (circ α β c).size)).card := by
        apply Finset.card_le_card
        intro v hv
        have hv0 : (circ α β c).IsProdGate v := (Finset.mem_filter.1 hv).2
        have hv' := G_isProd α β c v.val hv0
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨v.val - (N + 2 * r), by omega⟩, ?_⟩
        ext; simp; omega
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = r := by simp

end construction


lemma linear_coeffs (P : MvPolynomial (Fin N) F) (hP : IsLinearForm P) :
    ∃ α : Fin N → F, ∑ a, α a • X a = P := by
  have : P ∈ Submodule.span F (Set.range (X : Fin N → MvPolynomial (Fin N) F)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]; exact hP
  exact (Submodule.mem_span_range_iff_exists_fun F).1 this

lemma exists_circuit (ϕ : Fin K → MvPolynomial (Fin N) F) (r : ℕ) (h : HasQuadAlg ϕ r) :
    ∃ Φ : Circuit F N K, Φ.Computes ϕ ∧ Φ.numProd ≤ r := by
  obtain ⟨ℓ, m, hℓ, hm, hspan⟩ := h
  choose α hα using fun i => linear_coeffs (ℓ i) (hℓ i)
  choose β hβ using fun i => linear_coeffs (m i) (hm i)
  choose c hc using fun s => (Submodule.mem_span_range_iff_exists_fun F).1 (hspan s)
  refine ⟨circ α β c, fun s => ?_, circ_numProd α β c⟩
  rw [value_out]
  simp only [hα, hβ]
  exact hc s

lemma exists_quadAlg (ϕ : Fin K → MvPolynomial (Fin N) F) (hquad : IsQuadraticMap ϕ) :
    HasQuadAlg ϕ (N * N) := by
  refine ⟨fun i => X (finProdFinEquiv.symm i).1, fun i => X (finProdFinEquiv.symm i).2,
    fun i => isHomogeneous_X F _, fun i => isHomogeneous_X F _, fun s => ?_⟩
  have h1 : ϕ s ∈ homogeneousSubmodule (Fin N) F 2 := hquad s
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, pow_two,
    Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  intro y hy
  obtain ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, rfl⟩ := Set.mem_mul.1 hy
  exact ⟨finProdFinEquiv (a, b), by simp⟩

end P2M_62dae8e5

open P2M_62dae8e5 in
theorem solution {F : Type*} [Field F] {N K : ℕ}
    (ϕ : Fin K → MvPolynomial (Fin N) F) (hquad : IsQuadraticMap ϕ)
    (hli : LinearIndependent F ϕ) :
    K ≤ Cinf ϕ ∧ Cinf ϕ ≤ C2 ϕ := by
  have hne2 : {r : ℕ | HasQuadAlg ϕ r}.Nonempty := ⟨N * N, exists_quadAlg ϕ hquad⟩
  have hC2 : HasQuadAlg ϕ (C2 ϕ) := Nat.sInf_mem hne2
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_circuit ϕ (C2 ϕ) hC2
  have hneI : {m : ℕ | ∃ Φ : Circuit F N K, Φ.Computes ϕ ∧ Φ.numProd = m}.Nonempty :=
    ⟨_, Φ, hΦ, rfl⟩
  constructor
  · unfold Cinf
    refine le_csInf hneI ?_
    rintro m ⟨Ψ, hΨ, rfl⟩
    exact lower ϕ hquad hli Ψ hΨ
  · unfold Cinf
    have hmem : Φ.numProd ∈ {m : ℕ | ∃ Φ : Circuit F N K, Φ.Computes ϕ ∧ Φ.numProd = m} :=
      ⟨Φ, hΦ, rfl⟩
    exact (Nat.sInf_le hmem).trans hΦn
