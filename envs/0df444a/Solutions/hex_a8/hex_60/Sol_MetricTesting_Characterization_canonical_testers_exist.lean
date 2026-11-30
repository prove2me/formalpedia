-- Prove2me | solution 1 for MetricTesting.Characterization.canonical_testers_exist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:32.335376+00:00
-- url     : https://prove2.me/submissions/35773dcd-0e1e-4106-9d31-4aaaef8f6e56

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling
import Theorems.hex_82.hex_b7.Thm_MetricTesting_Characterization_canonical_rejection_le_submatrix

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization.CAN

open MetricTesting.Characterization MeasureTheory

attribute [local instance] Classical.propDecidable Classical.decEq

theorem measurable_sigma_of {ι : Type} {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    {γ : Type} [MeasurableSpace γ] (f : Sigma β → γ)
    (h : ∀ i, Measurable fun b : β i => f ⟨i, b⟩) : Measurable f := by
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro i
  rw [MeasurableSpace.map_def]
  exact h i hs

theorem measurable_list {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (f : List α → β) (hf : ∀ m, Measurable fun v : Fin m → α => f (List.ofFn v)) :
    Measurable f := by
  have hG : Measurable (fun p : (Σ m : ℕ, Fin m → α) => f (List.ofFn p.2)) :=
    measurable_sigma_of _ (fun m => hf m)
  have hc : Measurable[listSpace, inferInstance]
      (fun h : List α => (⟨h.length, fun i : Fin h.length => h[i]⟩ : Σ m : ℕ, Fin m → α)) :=
    comap_measurable _
  have : f = (fun p : (Σ m : ℕ, Fin m → α) => f (List.ofFn p.2)) ∘
      (fun h : List α => (⟨h.length, fun i : Fin h.length => h[i]⟩ : Σ m : ℕ, Fin m → α)) := by
    funext h; simp [List.ofFn_getElem]
  rw [this]
  exact hG.comp hc

theorem edgeMap_trans {a b c : ℕ} (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) (e : Edge a) :
    edgeMap (f.trans g) e = edgeMap g (edgeMap f e) := by
  apply Subtype.ext
  simp [edgeMap, Finset.map_map]

theorem restrict_trans {Λ : Set NNReal} {a b c : ℕ} (D : Array Λ c) (f : Fin a ↪ Fin b)
    (g : Fin b ↪ Fin c) :
    restrictArray D (f.trans g) = restrictArray (restrictArray D g) f := by
  funext e; simp [restrictArray, edgeMap_trans]

theorem valid_restrict (F : LocalData) {s n : ℕ} (D : Array F.values n) (hD : Valid F D)
    (f : Fin s ↪ Fin n) : Valid F (restrictArray D f) := by
  intro g
  rw [← restrict_trans]
  exact hD _

theorem measurable_find {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (p : α → Bool) (hp : Measurable p) (g : α → β) (hg : Measurable g) (d : β) :
    ∀ m : ℕ, Measurable (fun v : Fin m → α => ((List.ofFn v).find? p).elim d g)
  | 0 => by
    simp only [List.ofFn_zero, List.find?_nil]
    exact measurable_const
  | m + 1 => by
    have ih := measurable_find p hp g hg d m
    have hset : MeasurableSet {v : Fin (m+1) → α | p (v 0) = true} :=
      (hp.comp (measurable_pi_apply 0)) (measurableSet_singleton true)
    have heq : (fun v : Fin (m+1) → α => ((List.ofFn v).find? p).elim d g) =
        fun v => if p (v 0) = true then g (v 0) else
          (fun w : Fin m → α => ((List.ofFn w).find? p).elim d g) (fun i => v i.succ) := by
      funext v
      rw [List.ofFn_succ, List.find?_cons]
      cases h : p (v 0) <;> simp
    rw [heq]
    refine Measurable.ite hset (hg.comp (measurable_pi_apply 0)) ?_
    exact ih.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.succ))

theorem cached_eq (F : LocalData) {s n : ℕ} (f : Fin s ↪ Fin n) (h : History F.values n)
    (e : Edge s) :
    cachedArray F f h e = (h.find? (fun p => decide (p.1 = edgeMap f e))).elim
      (defaultValue F.values F.values_nonempty) Prod.snd := by
  unfold cachedArray
  split <;> rename_i hh <;> rw [hh] <;> rfl

theorem measurable_cached (F : LocalData) {s n : ℕ} (f : Fin s ↪ Fin n) (e : Edge s) (m : ℕ) :
    Measurable (fun v : Fin m → Edge n × F.values => cachedArray F f (List.ofFn v) e) := by
  simp only [cached_eq]
  refine measurable_find (α := Edge n × F.values) (β := F.values) _ ?_ Prod.snd measurable_snd _ m
  exact (Measurable.of_discrete (f := fun x : Edge n => decide (x = edgeMap f e))).comp measurable_fst

theorem measurableSet_valid (F : LocalData) (hmeas : PredicateMeasurable F) {s n : ℕ}
    (f : Fin s ↪ Fin n) (m : ℕ) :
    MeasurableSet {v : Fin m → Edge n × F.values | Valid F (cachedArray F f (List.ofFn v))} := by
  have : {v : Fin m → Edge n × F.values | Valid F (cachedArray F f (List.ofFn v))} =
      ⋂ g : Fin F.k ↪ Fin s,
        (fun v : Fin m → Edge n × F.values => restrictArray (cachedArray F f (List.ofFn v)) g) ⁻¹'
          F.predicate := by
    ext v; simp [Valid]
  rw [this]
  refine MeasurableSet.iInter (fun g => ?_)
  refine hmeas.preimage ?_
  exact measurable_pi_lambda _ (fun e => measurable_cached F f (edgeMap g e) m)

instance embSingleton (s n : ℕ) : MeasurableSingletonClass (Fin s ↪ Fin n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem rule_measurable (F : LocalData) (hmeas : PredicateMeasurable F) (s n : ℕ) :
    Measurable (fun p : (Fin s ↪ Fin n) × History F.values n => inspectionRule F p.1 p.2) := by
  refine measurable_from_prod_countable_right (fun f => ?_)
  refine measurable_list _ (fun m => ?_)
  simp only [inspectionRule, List.length_ofFn]
  cases h : ((Finset.univ : Finset (Edge s)).toList)[m]? with
  | some e => exact measurable_const
  | none =>
    exact measurable_inl.comp (Measurable.ite (measurableSet_valid F hmeas f m)
      measurable_const measurable_const)


section RunAnalysis

variable (F : LocalData) {s n : ℕ} (f : Fin s ↪ Fin n) (D : Array F.values n)

def edgesL (s : ℕ) : List (Edge s) := (Finset.univ : Finset (Edge s)).toList

def hist (t : ℕ) : History F.values n :=
  ((edgesL s).take t).map (fun e => (edgeMap f e, D (edgeMap f e)))

theorem run_lt : ∀ t, t ≤ (edgesL s).length →
    run (inspectionRule F f) (fun _ => D) t = ⟨hist F f D t, none⟩
  | 0, _ => by simp [run, hist]
  | t + 1, ht => by
    have ih := run_lt t (by omega)
    have hlen : (hist F f D t).length = t := by
      simp [hist, List.length_take]; omega
    have hget : (edgesL s)[t]? = some ((edgesL s)[t]'(by omega)) := by
      simp
    rw [run, ih]
    simp only [inspectionRule, hlen]
    change (match (match (edgesL s)[t]? with
      | some e => (Sum.inr (edgeMap f e) : Action n)
      | none => Sum.inl _) with
      | .inl b => _
      | .inr e => _) = _
    rw [hget]
    simp only [hist, List.take_add_one, hget, Option.toList_some, List.map_append,
      List.map_cons, List.map_nil]

def decisionOf : Bool := if Valid F (cachedArray F f (hist F f D (edgesL s).length)) then true else false

theorem run_ge : ∀ j, run (inspectionRule F f) (fun _ => D) ((edgesL s).length + 1 + j) =
    ⟨hist F f D (edgesL s).length, some (decisionOf F f D)⟩
  | 0 => by
    have ih := run_lt F f D (edgesL s).length le_rfl
    have hlen : (hist F f D (edgesL s).length).length = (edgesL s).length := by
      simp [hist]
    have hget : (edgesL s)[(edgesL s).length]? = none := by simp
    rw [Nat.add_zero, run, ih]
    simp only [inspectionRule, hlen]
    change (match (match (edgesL s)[(edgesL s).length]? with
      | some e => (Sum.inr (edgeMap f e) : Action n)
      | none => Sum.inl _) with
      | .inl b => _
      | .inr e => _) = _
    rw [hget]
    rfl
  | j + 1 => by
    rw [show (edgesL s).length + 1 + (j + 1) = ((edgesL s).length + 1 + j) + 1 by omega, run,
      run_ge j]

theorem cached_hist :
    cachedArray F f (hist F f D (edgesL s).length) = restrictArray D f := by
  funext e
  rw [cached_eq]
  simp only [hist, List.take_length, List.find?_map]
  cases hf : List.find? ((fun p : Edge n × F.values => decide (p.1 = edgeMap f e)) ∘
      (fun e => (edgeMap f e, D (edgeMap f e)))) (edgesL s) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf e (by simp [edgesL]))
  | some e' =>
    have := List.find?_some hf
    simp only [Function.comp, decide_eq_true_eq] at this
    simp [restrictArray, this]

theorem decisionOf_eq : decisionOf F f D =
    if Valid F (restrictArray D f) then true else false := by
  simp only [decisionOf, cached_hist]

theorem edgesL_length : (edgesL s).length = Nat.choose s 2 := by
  simp only [edgesL, Finset.length_toList, Finset.card_univ]
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem run_final (q : ℕ) (hq : Nat.choose s 2 ≤ q) :
    run (inspectionRule F f) (fun _ => D) (q + 1) =
      ⟨hist F f D (edgesL s).length, some (if Valid F (restrictArray D f) then true else false)⟩ := by
  have := run_ge F f D (q - (edgesL s).length)
  rw [edgesL_length] at this ⊢
  rw [show Nat.choose s 2 + 1 + (q - Nat.choose s 2) = q + 1 by omega] at this
  rw [this, decisionOf_eq]

end RunAnalysis

theorem card_emb_ne_zero {s n : ℕ} (h : s ≤ n) : Fintype.card (Fin s ↪ Fin n) ≠ 0 :=
  by
  haveI : Nonempty (Fin s ↪ Fin n) := ⟨Fin.castLEEmb h⟩
  exact Fintype.card_ne_zero

theorem uniformImage_apply {s n : ℕ} (S : Set (Fin s ↪ Fin n)) :
    uniformImage (fun f : Fin s ↪ Fin n => f) S =
      ∑ a : Fin s ↪ Fin n, (Fintype.card (Fin s ↪ Fin n) : ENNReal)⁻¹ * S.indicator 1 a := by
  simp only [uniformImage, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Measure.dirac_apply' a MeasurableSpace.measurableSet_top]

theorem uniformImage_univ {s n : ℕ} (h : s ≤ n) :
    uniformImage (fun f : Fin s ↪ Fin n => f) Set.univ = 1 := by
  rw [uniformImage_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast card_emb_ne_zero h) (by simp)

/-- The canonical tree: uniform injection seed, literal inspection rule. -/
def canonTree (F : LocalData) (hmeas : PredicateMeasurable F) (s n : ℕ) (h : s ≤ n) :
    RandomTree F.values n where
  Seed := Fin s ↪ Fin n
  seedSpace := embeddingSpace s n
  law := uniformImage (fun f : Fin s ↪ Fin n => f)
  probability := ⟨uniformImage_univ h⟩
  rule := fun f => inspectionRule F f
  rule_measurable := rule_measurable F hmeas s n

theorem canonTree_reject (F : LocalData) (hmeas : PredicateMeasurable F) (s n : ℕ) (h : s ≤ n)
    (q : ℕ) (hq : Nat.choose s 2 ≤ q) (D : Array F.values n) :
    (canonTree F hmeas s n h).law (rejectEvent (canonTree F hmeas s n h) q D) =
      submatrixRejection F s D := by
  have hset : rejectEvent (canonTree F hmeas s n h) q D =
      {f : Fin s ↪ Fin n | ¬ Valid F (restrictArray D f)} := by
    ext f
    simp only [rejectEvent, Set.mem_setOf_eq]
    change (run (inspectionRule F f) (fun _ => D) (q + 1)).decision = some false ↔ _
    rw [run_final F f D q hq]
    split_ifs with hv
    · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
      exact fun h' => h' hv
    · simp only [true_iff]
      exact hv
  rw [hset]
  change uniformImage (fun f : Fin s ↪ Fin n => f) _ = _
  rw [uniformImage_apply, submatrixRejection, uniformAverage, ENNReal.div_eq_inv_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hv : Valid F (restrictArray D a) <;> simp [hv, Set.indicator]

theorem canonTree_accept (F : LocalData) (hmeas : PredicateMeasurable F) (s n : ℕ) (h : s ≤ n)
    (q : ℕ) (hq : Nat.choose s 2 ≤ q) (D : Array F.values n) (hD : Valid F D) :
    (canonTree F hmeas s n h).law (acceptEvent (canonTree F hmeas s n h) q D) = 1 := by
  have hset : acceptEvent (canonTree F hmeas s n h) q D = Set.univ := by
    ext f
    simp only [acceptEvent, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    change (run (inspectionRule F f) (fun _ => D) (q + 1)).decision = some true
    rw [run_final F f D q hq]
    simp [valid_restrict F D hD f]
  rw [hset]
  exact uniformImage_univ h

theorem canonTree_isTester (F : LocalData) (hmeas : PredicateMeasurable F) (ε : ℝ)
    (s n r : ℕ) (h : s ≤ n) (hsr : s ≤ r)
    (hsound : ∀ D : Array F.values n, ε < repairDistance F D →
      (2 / 3 : ENNReal) ≤ submatrixRejection F s D) :
    IsTester F ε (Nat.choose r 2) (canonTree F hmeas s n h) := by
  have hq : Nat.choose s 2 ≤ Nat.choose r 2 := Nat.choose_le_choose 2 hsr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D f
    change (run (inspectionRule F f) (fun _ => D) (Nat.choose r 2 + 1)).decision.isSome ∧
      (run (inspectionRule F f) (fun _ => D) (Nat.choose r 2 + 1)).history.length ≤ _
    rw [run_final F f D _ hq]
    refine ⟨by simp, ?_⟩
    simp only [hist, List.take_length, List.length_map]
    rw [edgesL_length]; exact hq
  · intro D
    exact ⟨MeasurableSpace.measurableSet_top, MeasurableSpace.measurableSet_top⟩
  · intro D hD
    exact canonTree_accept F hmeas s n h _ hq D hD
  · intro D hD
    rw [canonTree_reject F hmeas s n h _ hq D]
    exact hsound D hD

theorem minEdits_zero_of_valid (F : LocalData) {n : ℕ} (D : Array F.values n) (hD : Valid F D) :
    minimumEdits F D = 0 := by
  unfold minimumEdits
  have h : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m :=
    ⟨0, D, hD, by simp [discrepancy]⟩
  rw [dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨D, hD, by simp [discrepancy]⟩)

theorem not_valid_of_far (F : LocalData) {n : ℕ} (ε : ℝ) (hε : 0 < ε) (D : Array F.values n)
    (hD : ε < repairDistance F D) : ¬ Valid F D := by
  intro hv
  rw [repairDistance, minEdits_zero_of_valid F D hv] at hD
  simp at hD
  linarith

theorem edgeMap_perm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    edgeMap σ.toEmbedding (edgeMap σ.symm.toEmbedding e) = e := by
  apply Subtype.ext; ext x; simp [edgeMap]

theorem edgeMap_symm_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    edgeMap σ.symm.toEmbedding (edgeMap σ.toEmbedding e) = e := by
  apply Subtype.ext; ext x; simp [edgeMap]

theorem repair_le_perm (F : LocalData) (hP : TargetsNonempty F) {n : ℕ} (hn : F.k ≤ n)
    (D : Array F.values n) (σ : Equiv.Perm (Fin n)) :
    repairDistance F D ≤ repairDistance F (restrictArray D σ.toEmbedding) := by
  obtain ⟨B0, hB0⟩ := hP n hn
  have h1 : ∃ m : ℕ, ∃ B : Array F.values n,
      Valid F B ∧ discrepancy (restrictArray D σ.toEmbedding) B = m := ⟨_, B0, hB0, rfl⟩
  have h0 : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m :=
    ⟨_, B0, hB0, rfl⟩
  have hle : minimumEdits F D ≤ minimumEdits F (restrictArray D σ.toEmbedding) := by
    unfold minimumEdits
    rw [dif_pos h0, dif_pos h1]
    obtain ⟨B', hB', hdisc⟩ := Nat.find_spec h1
    refine Nat.find_min' h0 ⟨restrictArray B' σ.symm.toEmbedding,
      valid_restrict F B' hB' _, ?_⟩
    rw [← hdisc]
    unfold discrepancy
    refine Finset.card_nbij' (fun e => edgeMap σ.symm.toEmbedding e)
      (fun e => edgeMap σ.toEmbedding e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
      simpa [restrictArray, edgeMap_perm_symm] using he
    · intro e he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
      simpa [restrictArray, edgeMap_symm_perm] using he
    · intro e _; exact edgeMap_perm_symm σ e
    · intro e _; exact edgeMap_symm_perm σ e
  unfold repairDistance
  gcongr

end MetricTesting.Characterization.CAN

open MetricTesting.Characterization MeasureTheory MetricTesting.Characterization.CAN

theorem solution (F : LocalData) (hP : TargetsNonempty F)
    (hmeas : PredicateMeasurable F) (hext : Extendable F) (ε : ℝ) (hε : 0 < ε)
    (q : ℕ) (hq : HasTester F ε q) :
    CanonicalTesters F ε (max F.k (2*q)) := by
  intro n hn
  set r := max F.k (2*q) with hr
  refine ⟨canonTree F hmeas (min r n) n (min_le_right _ _), fun f => f,
    fun _ hs => MeasurableSpace.measurableSet_top, ?_, fun _ => rfl, ?_⟩
  · exact Measure.map_id
  refine canonTree_isTester F hmeas ε (min r n) n r _ (min_le_left _ _) ?_
  intro D hD
  have hinv := not_valid_of_far F ε hε D hD
  rcases le_total n r with hnr | hrn
  · rw [min_eq_right hnr]
    have hall : ∀ f : Fin n ↪ Fin n, ¬ Valid F (restrictArray D f) := by
      intro f hf
      apply hinv
      intro g
      have hb : Function.Bijective f := (Finite.injective_iff_bijective).1 f.injective
      let e := Equiv.ofBijective f hb
      have : g = (g.trans e.symm.toEmbedding).trans f := by
        ext i
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        exact congrArg Fin.val (Equiv.ofBijective_apply_symm_apply f hb (g i)).symm
      rw [this, restrict_trans]
      exact hf _
    have : submatrixRejection F n D = 1 := by
      unfold submatrixRejection uniformAverage
      simp only [hall, if_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.div_self (by exact_mod_cast card_emb_ne_zero le_rfl) (by simp)
    rw [this]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  · rw [min_eq_left hrn]
    have hk : F.k ≤ n := le_trans (le_max_left _ _) hrn
    obtain ⟨A, hA⟩ := hq n hn
    refine le_trans ?_ (canonical_rejection_le_submatrix F hext ε q n hrn A hA D)
    unfold symmetrizedRejection uniformAverage
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
      (Or.inl (by simp))]
    calc (2 / 3 : ENNReal) * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)
        = ∑ _σ : Equiv.Perm (Fin n), (2 / 3 : ENNReal) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          exact hA.2.2.2 _ (lt_of_lt_of_le hD (repair_le_perm F hP hk D σ))
