-- Prove2me | solution 1 for DynStrings.Supplement.wordram_ideal_orders
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T20:44:12.748266+00:00
-- url     : https://prove2.me/submissions/e5ef1550-04b7-4020-afd6-583a824f8a2b

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM
import Definitions.hex_1b.hex_4c.Def_DynStrings_Parse

open DynStrings DynStrings.Supplement MeasureTheory ProbabilityTheory

mutual
private def symbolCode : StrSym ℕ → ℕ
  | .term a => Nat.pair 0 a
  | .run A n => Nat.pair 1 (Nat.pair (symbolCode A) n)
  | .tuple As => Nat.pair 2 (symbolsCode As)
private def symbolsCode : List (StrSym ℕ) → ℕ
  | [] => Nat.pair 0 0
  | A :: As => Nat.pair 1 (Nat.pair (symbolCode A) (symbolsCode As))
end

mutual
private theorem symbolCode_injective (A B : StrSym ℕ) (h : symbolCode A = symbolCode B) : A = B := by
  cases A <;> cases B <;> simp only [symbolCode, Nat.pair_eq_pair] at h <;>
    try simp at h
  · exact congrArg StrSym.term h
  · obtain ⟨hc, hn⟩ := h
    rw [symbolCode_injective _ _ hc, hn]
  · exact congrArg StrSym.tuple (symbolsCode_injective _ _ h)
private theorem symbolsCode_injective (A B : List (StrSym ℕ)) (h : symbolsCode A = symbolsCode B) :
    A = B := by
  cases A <;> cases B <;> simp only [symbolsCode, Nat.pair_eq_pair] at h <;>
    try simp at h
  · rfl
  · obtain ⟨hA, hAs⟩ := h
    rw [symbolCode_injective _ _ hA, symbolsCode_injective _ _ hAs]
end

private noncomputable def rankOrder (k : ℕ) (u : ℕ → unitInterval) (A B : StrSym ℕ) : Prop :=
  (¬ Active k A ∧ Active k B) ∨ ((Active k A ↔ Active k B) ∧
    (u (symbolCode A) < u (symbolCode B) ∨
      (u (symbolCode A) = u (symbolCode B) ∧ symbolCode A < symbolCode B)))

private theorem rankOrder_strict (k : ℕ) (u : ℕ → unitInterval) :
    IsStrictTotalOrder (StrSym ℕ) (rankOrder k u) where
  irrefl A := by
    intro h
    simp [rankOrder] at h
  trans A B C := by
    simp only [rankOrder]
    rintro (⟨hna, hab⟩ | ⟨hp, hab⟩) (⟨hnb, hbc⟩ | ⟨hq, hbc⟩)
    · exact (hnb hab).elim
    · exact Or.inl ⟨hna, hq.mp hab⟩
    · exact Or.inl ⟨fun ha => hnb (hp.mp ha), hbc⟩
    · refine Or.inr ⟨hp.trans hq, ?_⟩
      rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hbc with hbc | ⟨hbc, hbc'⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inl (hab.trans_le hbc.le)
      · exact Or.inl (hab.le.trans_lt hbc)
      · exact Or.inr ⟨hab.trans hbc, hab'.trans hbc'⟩
  trichotomous A B hn₁ hn₂ := by
    have ht : rankOrder k u A B ∨ A = B ∨ rankOrder k u B A := by
      by_cases hA : Active k A <;> by_cases hB : Active k B
      · simp only [rankOrder, hA, hB, true_iff, not_true_eq_false, false_and, false_or, true_and]
        rcases lt_trichotomy (u (symbolCode A)) (u (symbolCode B)) with hl | he | hg
        · exact Or.inl (Or.inl hl)
        · rcases lt_trichotomy (symbolCode A) (symbolCode B) with hc | hc | hc
          · exact Or.inl (Or.inr ⟨he, hc⟩)
          · exact Or.inr (Or.inl (symbolCode_injective _ _ hc))
          · exact Or.inr (Or.inr (Or.inr ⟨he.symm, hc⟩))
        · exact Or.inr (Or.inr (Or.inl hg))
      · exact Or.inr (Or.inr (Or.inl ⟨hB, hA⟩))
      · exact Or.inl (Or.inl ⟨hA, hB⟩)
      · simp only [rankOrder, hA, hB, iff_self, not_false_eq_true, and_false, false_or, true_and]
        rcases lt_trichotomy (u (symbolCode A)) (u (symbolCode B)) with hl | he | hg
        · exact Or.inl (Or.inl hl)
        · rcases lt_trichotomy (symbolCode A) (symbolCode B) with hc | hc | hc
          · exact Or.inl (Or.inr ⟨he, hc⟩)
          · exact Or.inr (Or.inl (symbolCode_injective _ _ hc))
          · exact Or.inr (Or.inr (Or.inr ⟨he.symm, hc⟩))
        · exact Or.inr (Or.inr (Or.inl hg))
    exact (ht.resolve_left hn₁).resolve_right hn₂

private theorem rankOrder_measurable (k : ℕ) : Measurable (rankOrder k) := by
  refine measurable_pi_lambda _ fun A => measurable_pi_lambda _ fun B => ?_
  have ha : Measurable (fun u : ℕ → unitInterval => u (symbolCode A)) := measurable_pi_apply _
  have hb : Measurable (fun u : ℕ → unitInterval => u (symbolCode B)) := measurable_pi_apply _
  apply measurable_to_prop
  have hc (P : Prop) : MeasurableSet {u : ℕ → unitInterval | P} := by
    by_cases h : P <;> simp [h]
  have hcmp : MeasurableSet {u : ℕ → unitInterval | rankOrder k u A B} :=
    (hc _).union ((hc _).inter ((measurableSet_lt ha hb).union
      ((measurableSet_eq_fun ha hb).inter (hc _))))
  convert hcmp using 1
  ext u
  simp

private noncomputable def idealOrders (k : ℕ) (ω : Coins) : StrSym ℕ → StrSym ℕ → Prop :=
  rankOrder k (fun i => ω (Nat.pair k i))

private theorem ideal_family (ω : Coins) : IsOrderFamily (fun k => idealOrders k ω) where
  strictTotal k _ _ := rankOrder_strict k _
  pausedFirst k _ _ A B hA hB := Or.inl ⟨hA, hB⟩

private theorem ideal_measurable (k : ℕ) : Measurable (idealOrders k) :=
  (rankOrder_measurable k).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

private theorem ideal_indep : iIndepFun
    (fun (k : {k : ℕ // Even k ∧ 2 ≤ k}) ω => idealOrders k.1 ω) coinLaw := by
  letI : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
  let m : Measure (ℕ → ℕ → unitInterval) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ => (volume : Measure unitInterval)
  let f : Coins → ℕ → ℕ → unitInterval := fun ω k i => ω (Nat.pair k i)
  have hf : Measurable f :=
    measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hmap : coinLaw.map f = m := by
    let g : Coins → (ℕ × ℕ) → unitInterval := fun ω p => ω (Nat.pair p.1 p.2)
    have hg := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => (volume : Measure unitInterval)) Nat.pairEquiv.injective
    let c := MeasurableEquiv.curry ℕ ℕ unitInterval
    have hgm : Measurable g := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    change coinLaw.map (c ∘ g) = _
    rw [← Measure.map_map c.measurable hgm]
    change coinLaw.map g = _ at hg
    rw [hg]
    exact Measure.infinitePi_map_curry fun _ _ => (volume : Measure unitInterval)
  have hi : iIndepFun (fun k ω => rankOrder k (ω k)) m :=
    iIndepFun_infinitePi fun k => rankOrder_measurable k
  have hc : iIndepFun (fun k ω => idealOrders k ω) coinLaw := by
    have hrM : ∀ k : ℕ, Measurable (fun ω : ℕ → ℕ → unitInterval => rankOrder k (ω k)) :=
      fun k => (rankOrder_measurable k).comp (measurable_pi_apply _)
    have hr := (iIndepFun_iff_map_fun_eq_infinitePi_map hrM).mp hi
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map ideal_measurable).mpr
    change coinLaw.map ((fun ω k => rankOrder k (ω k)) ∘ f) = _
    rw [← Measure.map_map (measurable_pi_lambda _ hrM) hf, hmap, hr]
    congr 1
    funext k
    rw [← hmap, Measure.map_map (hrM k) hf]
    rfl
  exact hc.precomp Subtype.val_injective

private theorem coords_unequal {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ ω ∂coinLaw, ω i ≠ ω j := by
  have hm : Measurable (fun ω : Coins => (ω i, ω j)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  let diagonal : Set (unitInterval × unitInterval) := {p | p.1 = p.2}
  have hd : MeasurableSet diagonal := measurableSet_eq_fun measurable_fst measurable_snd
  have hmap := Measure.infinitePi_map_eval_prod
    (P := fun _ : ℕ => (volume : Measure unitInterval)) hij
  change coinLaw.map _ = _ at hmap
  rw [ae_iff]
  push_neg
  change coinLaw ((fun ω : Coins => (ω i, ω j)) ⁻¹' diagonal) = 0
  rw [← Measure.map_apply hm hd, hmap, Measure.prod_apply hd]
  have hslice (x : unitInterval) :
      (fun y : unitInterval => (x, y)) ⁻¹' diagonal = {x} := by
    ext y
    simp [diagonal, eq_comm]
  simp [hslice]

private def increasing (s : ℕ) : Set (Fin s → unitInterval) :=
  {p | ∀ i j : Fin s, i < j → p i < p j}

private theorem increasing_measurable (s : ℕ) : MeasurableSet (increasing s) := by
  have he : increasing s = ⋂ i : Fin s, ⋂ j : Fin s, ⋂ _ : i < j,
      {p : Fin s → unitInterval | p i < p j} := by ext p; simp [increasing]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private noncomputable def increasingMass (s : ℕ) : ENNReal :=
  (Measure.infinitePi fun _ : Fin s => (volume : Measure unitInterval)) (increasing s)

private theorem chain_mass (k : ℕ) (L : List (StrSym ℕ)) (hn : L.Nodup)
    (ha : ∀ A ∈ L, Active k A) :
    coinLaw {ω | L.IsChain (idealOrders k ω)} = increasingMass L.length := by
  let idx : Fin L.length → ℕ := fun i => Nat.pair k (symbolCode (L.get i))
  have hi : Function.Injective idx := by
    intro i j h
    apply (List.nodup_iff_injective_get.mp hn)
    change Nat.pairEquiv (k, symbolCode (L.get i)) = Nat.pairEquiv (k, symbolCode (L.get j)) at h
    have he := Nat.pairEquiv.injective h
    exact symbolCode_injective _ _ (congrArg (fun p : ℕ × ℕ => p.2) he)
  let f : Coins → Fin L.length → unitInterval := fun ω i => ω (idx i)
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hmap := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => (volume : Measure unitInterval)) hi
  change coinLaw.map f = _ at hmap
  unfold increasingMass
  rw [← hmap, Measure.map_apply hf (increasing_measurable _)]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun i : Fin L.length => ae_all_iff.mpr fun j : Fin L.length =>
      ae_all_iff.mpr fun h : i < j => coords_unequal (fun e => h.ne (hi e)))] with ω hω
  letI : IsStrictTotalOrder (StrSym ℕ) (idealOrders k ω) := rankOrder_strict k _
  apply propext
  change L.IsChain (idealOrders k ω) ↔ ∀ i j : Fin L.length, i < j → ω (idx i) < ω (idx j)
  rw [List.isChain_iff_pairwise, List.pairwise_iff_get]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro h
  have hiA := ha (L.get i) (List.get_mem _ _)
  have hjA := ha (L.get j) (List.get_mem _ _)
  change Active k L[i.1] at hiA
  change Active k L[j.1] at hjA
  have ht := hω i j h
  change ω (Nat.pair k (symbolCode L[i.1])) ≠ ω (Nat.pair k (symbolCode L[j.1])) at ht
  simp [idealOrders, rankOrder, hiA, hjA, ht, idx]

private theorem chain_measurable (k : ℕ) (L : List (StrSym ℕ)) :
    MeasurableSet {ω : Coins | L.IsChain (idealOrders k ω)} := by
  induction L with
  | nil => simp
  | cons A L ih =>
    cases L with
    | nil => simp
    | cons B L =>
      have hm : Measurable fun ω : Coins => idealOrders k ω A B :=
        (measurable_pi_apply B).comp ((measurable_pi_apply A).comp (ideal_measurable k))
      have hv : MeasurableSet {ω : Coins | idealOrders k ω A B} := by
        convert (MeasurableSet.preimage (f := fun ω : Coins => idealOrders k ω A B)
          (measurableSet_singleton True) hm) using 1
        ext ω
        simp
      simpa only [← Set.setOf_and, List.isChain_cons_cons] using hv.inter ih

private theorem sorted_perm (k : ℕ) (ω : Coins) (L : List (StrSym ℕ)) (hL : L.Nodup) :
    ∃ T : List (StrSym ℕ), T.Perm L ∧ T.IsChain (idealOrders k ω) := by
  classical
  letI : IsStrictTotalOrder (StrSym ℕ) (idealOrders k ω) := rankOrder_strict k _
  letI : LinearOrder (StrSym ℕ) := linearOrderOfSTO (idealOrders k ω)
  let T := L.mergeSort (fun a b => decide (a ≤ b))
  have hT : T.Perm L := List.mergeSort_perm _ _
  have hn : T.Nodup := hT.nodup_iff.mpr hL
  have ht : T.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hlt : T.Pairwise (· < ·) := (ht.and hn).imp fun h => lt_of_le_of_ne h.1 h.2
  exact ⟨T, hT, hlt.isChain⟩

private theorem chain_unique (k : ℕ) (ω : Coins) {L T : List (StrSym ℕ)}
    (hp : L.Perm T) (hL : L.IsChain (idealOrders k ω)) (hT : T.IsChain (idealOrders k ω)) :
    L = T := by
  classical
  letI : IsStrictTotalOrder (StrSym ℕ) (idealOrders k ω) := rankOrder_strict k _
  letI : LinearOrder (StrSym ℕ) := linearOrderOfSTO (idealOrders k ω)
  have hl : L.Pairwise (· < ·) := hL.pairwise
  have ht : T.Pairwise (· < ·) := hT.pairwise
  exact hp.eq_of_pairwise' (r := (· ≤ ·)) (hl.imp fun h => h.le) (ht.imp fun h => h.le)

private theorem ideal_uniform (k : ℕ) (L : List (StrSym ℕ)) (hn : L.Nodup)
    (ha : ∀ A ∈ L, Active k A) :
    coinLaw {ω | L.IsChain (idealOrders k ω)} = 1 / (L.length.factorial : ENNReal) := by
  letI : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
  let F := L.permutations.toFinset
  let event (T : List (StrSym ℕ)) : Set Coins := {ω | T.IsChain (idealOrders k ω)}
  have hdisj : Set.PairwiseDisjoint (↑F) event := by
    intro U hU V hV hne
    have hu := List.mem_permutations.mp (List.mem_toFinset.mp hU)
    have hv := List.mem_permutations.mp (List.mem_toFinset.mp hV)
    refine Set.disjoint_left.mpr fun ω hu' hv' => ?_
    exact hne (chain_unique k ω (hu.trans hv.symm) hu' hv')
  have huniv : (⋃ T ∈ F, event T) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨T, hp, hc⟩ := sorted_perm k ω L hn
    exact Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr
      ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr hp), hc⟩⟩
  have hmass (T : List (StrSym ℕ)) (hT : T ∈ F) : coinLaw (event T) = coinLaw (event L) := by
    have hp := List.mem_permutations.mp (List.mem_toFinset.mp hT)
    rw [chain_mass k T (hp.nodup_iff.mpr hn) (fun A h => ha A (hp.mem_iff.mp h)),
      chain_mass k L hn ha, hp.length_eq]
  have hsum := measure_biUnion_finset (μ := coinLaw) hdisj (fun T _ => chain_measurable k T)
  rw [huniv, measure_univ, Finset.sum_congr rfl hmass, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : F.card = L.length.factorial := by
    dsimp [F]
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ hn), List.length_permutations]
  rw [hcard] at hsum
  exact (ENNReal.eq_div_iff (by simp [Nat.factorial_ne_zero]) (by simp)).mpr hsum.symm

theorem solution :
    ∃ ord : ℕ → Coins → StrSym ℕ → StrSym ℕ → Prop, IsRandomOrders coinLaw ord := by
  refine ⟨idealOrders, ⟨ideal_family, ?_, ?_, ideal_indep⟩⟩
  · intro k _ _
    exact ideal_measurable k
  · intro k _ _ L hL hA
    exact ideal_uniform k L hL (fun A h => (hA A h).2)
