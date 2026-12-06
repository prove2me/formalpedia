-- Prove2me | solution 1 for OpenProblems.QEDE018.WindowCount.exactWitnessProb_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:38:26.54811+00:00
-- url     : https://prove2.me/submissions/00eb088c-4a60-4e28-a96b-076c354f541c

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
open Finset
noncomputable section

/-- A support of exactly the given size. -/
private abbrev WitnessSupport (n a : ℕ) := {A : Finset (Fin n) // A.card = a}

/-- The admissible pair of permutations on the labels of a support. -/
private abbrev WitnessPair (a : ℕ) :=
  {p : Perm a × Perm a // Commute p.1 p.2 ∧ IsTransitivePair p.1 p.2}

/-- The increasing enumeration of a support. -/
private def supportEmbedding {n a : ℕ} (A : WitnessSupport n a) : Fin a ↪ Fin n :=
  (A.val.orderEmbOfFin A.property).toEmbedding

private theorem conjugate_apply {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α)
    (x : β) : (e.permCongrHom p) x = e (p (e.symm x)) := rfl

private theorem conjugate_orbit {a : ℕ} (e : Fin a ≃ Fin a) (r u : Perm a)
    (ht : IsTransitivePair r u) : IsTransitivePair (e.permCongrHom r) (e.permCongrHom u) := by
  intro s t
  obtain ⟨x, y, h⟩ := ht (e.symm s) (e.symm t)
  refine ⟨x, y, ?_⟩
  rw [← map_zpow, ← map_zpow, ← map_mul, conjugate_apply, h, e.apply_symm_apply]

/-- Every witness can be relabelled using the increasing enumeration of its support. -/
private theorem exists_support_witness {c n a : ℕ} (T : Tuple c n) (h : hasSize T a) :
    ∃ A : WitnessSupport n a, ∃ p : WitnessPair a,
      IsPeriodicWitness T (supportEmbedding A) p.1.1 p.1.2 := by
  classical
  obtain ⟨φ, r, u, hcomm, htrans, hm⟩ := h
  let A := Finset.univ.map φ
  have hA : A.card = a := by simp [A]
  let f : Fin a ≃ A := Equiv.ofBijective
    (fun x => (⟨φ x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩ : A))
    ⟨fun _ _ h => φ.injective (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
      exact ⟨y, Subtype.ext hy⟩⟩
  let g := (A.orderIsoOfFin hA).toEquiv
  let e := f.trans g.symm
  have hc := hcomm.map e.permCongrHom
  have ht := conjugate_orbit e r u htrans
  refine ⟨⟨A, hA⟩, ⟨(e.permCongrHom r, e.permCongrHom u), hc, ht⟩, hc, ht, fun t => ?_⟩
  change T (g t) 1 = T (g (e.permCongrHom r t)) 3 ∧
    T (g t) 0 = T (g (e.permCongrHom u t)) 2
  simp only [conjugate_apply, e, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  obtain ⟨i, hi⟩ := f.surjective (g t)
  rw [← hi, f.symm_apply_apply]
  exact hm i

/-- A witness fixes its outgoing colours in terms of the retained incoming colours. -/
private theorem fixed_witness_card {c n a : ℕ} (φ : Fin a ↪ Fin n) (r u : Perm a)
    (hcomm : Commute r u) (htrans : IsTransitivePair r u) :
    Nat.card {T : Tuple c n // IsPeriodicWitness T φ r u} = c ^ (4 * n - 2 * a) := by
  classical
  let U : Finset (Fin n) := univ.map φ
  let D : Finset (Fin n × Fin 4) := U ×ˢ ({0, 1} : Finset (Fin 4))
  let f (T : {T : Tuple c n // IsPeriodicWitness T φ r u})
      (s : {s : Fin n × Fin 4 // s ∉ D}) : Fin c := T.val s.val.1 s.val.2
  have hf : Function.Injective f := by
    intro T S h
    have heq (i : Fin n) (e : Fin 4) (he : (i, e) ∉ D) : T.val i e = S.val i e :=
      congrFun h ⟨(i, e), he⟩
    apply Subtype.ext
    funext i e
    by_cases he : (i, e) ∈ D
    · have hm : i ∈ U ∧ e ∈ ({0, 1} : Finset (Fin 4)) := mem_product.mp he
      obtain ⟨t, _, rfl⟩ := mem_map.mp hm.1
      have hd : e = 0 ∨ e = 1 := by simpa using hm.2
      rcases hd with rfl | rfl
      · rw [(T.property.2.2 t).2, (S.property.2.2 t).2]
        exact heq _ _ (by simp [D])
      · rw [(T.property.2.2 t).1, (S.property.2.2 t).1]
        exact heq _ _ (by simp [D])
    · exact heq i e he
  have hs : Function.Surjective f := by
    intro b
    have hex (p : Fin n × Fin 4) (hp : p ∈ D) : ∃ t : Fin a, φ t = p.1 := by
      obtain ⟨t, _, ht⟩ := mem_map.mp (mem_product.mp hp).1
      exact ⟨t, ht⟩
    let g (i : Fin n) (e : Fin 4) : Fin c :=
      if hp : (i, e) ∈ D then
        let t := (hex (i, e) hp).choose
        if e = 0 then b ⟨(φ (u t), 2), by simp [D]⟩
        else b ⟨(φ (r t), 3), by simp [D]⟩
      else b ⟨(i, e), hp⟩
    have hg (t : Fin a) (e : Fin 4) (he : e = 0 ∨ e = 1) :
        g (φ t) e = if e = 0 then b ⟨(φ (u t), 2), by simp [D]⟩
          else b ⟨(φ (r t), 3), by simp [D]⟩ := by
      have hp : (φ t, e) ∈ D := by
        rcases he with rfl | rfl <;> simp [D, U]
      have ht : (hex (φ t, e) hp).choose = t :=
        φ.injective (hex (φ t, e) hp).choose_spec
      simp only [g, dif_pos hp, ht]
    have hg2 (i : Fin n) : g i 2 = b ⟨(i, 2), by simp [D]⟩ := by
      simp only [g, dif_neg (show (i, (2 : Fin 4)) ∉ D by simp [D])]
    have hg3 (i : Fin n) : g i 3 = b ⟨(i, 3), by simp [D]⟩ := by
      simp only [g, dif_neg (show (i, (3 : Fin 4)) ∉ D by simp [D])]
    have hw : IsPeriodicWitness g φ r u := by
      refine ⟨hcomm, htrans, fun t => ⟨?_, ?_⟩⟩
      · rw [hg t 1 (Or.inr rfl), hg3]
        exact if_neg (by decide)
      · rw [hg t 0 (Or.inl rfl), hg2]
        exact if_pos rfl
    refine ⟨⟨g, hw⟩, ?_⟩
    funext p
    change g p.val.1 p.val.2 = b p
    obtain ⟨⟨i, e⟩, hp⟩ := p
    simp only [g, dif_neg hp]
  have hD : D.card = 2 * a := by simp [D, U, card_product, Nat.mul_comm]
  calc
    _ = Nat.card ({s : Fin n × Fin 4 // s ∉ D} → Fin c) := Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)
    _ = _ := by
      rw [Nat.card_eq_fintype_card]
      simp only [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_prod, Fintype.card_fin, hD, Nat.mul_comm n 4]

/-- Choosing the support of size `a` contributes one binomial coefficient. -/
private theorem witnessSupport_card (n a : ℕ) :
    Nat.card (WitnessSupport n a) = n.choose a := by
  classical
  let e : WitnessSupport n a ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard a) :=
    Equiv.subtypeEquivRight (fun A => by
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Count tuples with a marked canonical witness, allowing a tuple to occur several times. -/
private theorem witnessed_tuple_card_le (c n a : ℕ) :
    Nat.card {T : Tuple c n // hasSize T a} ≤
      n.choose a * transitivePairCount a * c ^ (4 * n - 2 * a) := by
  classical
  let I := WitnessSupport n a × WitnessPair a
  let F (i : I) := {T : Tuple c n // IsPeriodicWitness T (supportEmbedding i.1) i.2.1.1 i.2.1.2}
  let forget (w : Σ i : I, F i) : {T : Tuple c n // hasSize T a} :=
    ⟨w.2.1, supportEmbedding w.1.1, w.1.2.1.1, w.1.2.1.2, w.2.2⟩
  have honto : Function.Surjective forget := by
    rintro ⟨T, hT⟩
    obtain ⟨A, p, hp⟩ := exists_support_witness T hT
    exact ⟨⟨(A, p), T, hp⟩, rfl⟩
  calc
    _ ≤ Nat.card (Σ i : I, F i) := Nat.card_le_card_of_surjective forget honto
    _ = ∑ i : I, Nat.card (F i) := Nat.card_sigma
    _ = ∑ _i : I, c ^ (4 * n - 2 * a) := by
      apply Finset.sum_congr rfl
      intro i _
      exact fixed_witness_card (supportEmbedding i.1) i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        Nat.card_prod, witnessSupport_card]
      rfl

/-- Sum the probability of a size-`a` witness over all supports and all commuting
transitive pairs on their increasing enumerations. -/
theorem exactWitnessProb_le (c n a : ℕ) (hc : 1 ≤ c) (ha : 1 ≤ a) :
    tupleProb c n (fun T => hasSize T a) ≤
      (n.choose a : ℝ) * (transitivePairCount a : ℝ) / (c : ℝ) ^ (2 * a) := by
  have hcount := witnessed_tuple_card_le c n a
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  unfold tupleProb
  rw [div_le_div_iff₀ (pow_pos hc' _) (pow_pos hc' _)]
  suffices Nat.card {T : Tuple c n // hasSize T a} * c ^ (2 * a) ≤
      n.choose a * transitivePairCount a * c ^ (4 * n) by exact_mod_cast this
  by_cases hsize : a ∈ Finset.Icc 1 n
  · have han := (Finset.mem_Icc.mp hsize).2
    calc
      _ ≤ (n.choose a * transitivePairCount a * c ^ (4 * n - 2 * a)) * c ^ (2 * a) :=
        Nat.mul_le_mul_right _ hcount
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  · have hn : n < a := by
      rw [Finset.mem_Icc] at hsize
      omega
    rw [Nat.choose_eq_zero_of_lt hn, zero_mul, zero_mul] at hcount ⊢
    rw [Nat.eq_zero_of_le_zero hcount, zero_mul]
end
end OpenProblems.QEDE018.WindowCount

open OpenProblems.QEDE018 OpenProblems.QEDE018.WindowCount in
theorem solution (c n a : ℕ) (hc : 1 ≤ c) (ha : 1 ≤ a) :
    tupleProb c n (fun T => hasSize T a) ≤
      (n.choose a : ℝ) * (transitivePairCount a : ℝ) / (c : ℝ) ^ (2 * a) :=
  exactWitnessProb_le c n a hc ha
