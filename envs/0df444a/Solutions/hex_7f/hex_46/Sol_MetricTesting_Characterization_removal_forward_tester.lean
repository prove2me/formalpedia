-- Prove2me | solution 1 for MetricTesting.Characterization.removal_forward_tester
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:56:15.905553+00:00
-- url     : https://prove2.me/submissions/68323da3-ad1b-4988-b00e-14c353b90214

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

namespace MetricTesting.Characterization.FWD

open MetricTesting.Characterization MeasureTheory

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Maps out of a sigma space are measurable when measurable on each fiber. -/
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

abbrev KSet (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

def enum {n k : ℕ} (S : KSet n k) : Fin k ↪ Fin n := (S.1.orderEmbOfFin S.2).toEmbedding

theorem map_enum {n k : ℕ} (S : KSet n k) : Finset.univ.map (enum S) = S.1 := by
  apply Finset.coe_injective
  simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ]
  exact Finset.range_orderEmbOfFin S.1 S.2

/-- Two labellings with the same image differ by a permutation. -/
theorem exists_perm_of_map_eq {k n : ℕ} (f g : Fin k ↪ Fin n)
    (h : Finset.univ.map f = Finset.univ.map g) :
    ∃ π : Equiv.Perm (Fin k), f = π.toEmbedding.trans g := by
  have hmem : ∀ i, ∃ j, g j = f i := by
    intro i
    have : f i ∈ Finset.univ.map g := h ▸ Finset.mem_map_of_mem f (Finset.mem_univ i)
    simpa using this
  choose p hp using hmem
  have hinj : Function.Injective p := by
    intro a b hab
    have := congrArg g hab
    rw [hp, hp] at this
    exact f.injective this
  have hbij : Function.Bijective p := (Finite.injective_iff_bijective).1 hinj
  refine ⟨Equiv.ofBijective p hbij, ?_⟩
  ext i
  simp [hp]

theorem mem_pred_iff_not_violation (F : LocalData) {n : ℕ} (D : Array F.values n)
    (S : KSet n F.k) :
    restrictArray D (enum S) ∈ F.predicate ↔ S.1 ∉ Violations F D := by
  constructor
  · intro hS hV
    simp only [Violations, Finset.mem_filter, Finset.mem_univ, true_and] at hV
    obtain ⟨-, f, hf, hfp⟩ := hV
    obtain ⟨π, rfl⟩ := exists_perm_of_map_eq f (enum S) (by rw [hf, map_enum])
    apply hfp
    rw [restrict_trans]
    exact (F.invariant _ π).2 hS
  · intro hV
    by_contra hS
    apply hV
    simp only [Violations, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S.2, enum S, map_enum S, hS⟩


section sampling

variable (F : LocalData) {n s q : ℕ} (eq : Fin s × Edge F.k ≃ Fin q)

def dflt : F.values := defaultValue F.values F.values_nonempty

def queries (x : Fin s → KSet n F.k) : List (Edge n) :=
  List.ofFn fun p : Fin q => edgeMap (enum (x (eq.symm p).1)) (eq.symm p).2

def arr (j : Fin s) (h : History F.values n) : Array F.values F.k :=
  fun e => ((h[(eq (j, e)).val]?).map Prod.snd).getD (dflt F)

def acc (h : History F.values n) : Bool := decide (∀ j, arr F eq j h ∈ F.predicate)

def rule (x : Fin s → KSet n F.k) : DecisionTree F.values n := fun h =>
  match (queries F eq x)[h.length]? with
  | some e => .inr e
  | none => .inl (acc F eq h)

theorem length_queries (x : Fin s → KSet n F.k) : (queries F eq x).length = q := by
  simp [queries]

theorem run_le (x : Fin s → KSet n F.k) (D : Array F.values n) :
    ∀ t, t ≤ q → run (rule F eq x) (fun _ => D) t =
      ⟨((queries F eq x).take t).map (fun e => (e, D e)), none⟩
  | 0, _ => by simp [run]
  | t + 1, ht => by
    have ih := run_le x D t (by omega)
    have hlt : t < (queries F eq x).length := by rw [length_queries]; omega
    have hlen : (((queries F eq x).take t).map (fun e => (e, D e))).length = t := by
      simp; omega
    rw [run, ih]
    simp only [rule, hlen, List.getElem?_eq_getElem hlt]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]
    simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil]

theorem run_final (x : Fin s → KSet n F.k) (D : Array F.values n) :
    run (rule F eq x) (fun _ => D) (q + 1) =
      ⟨(queries F eq x).map (fun e => (e, D e)),
        some (acc F eq ((queries F eq x).map (fun e => (e, D e))))⟩ := by
  have ih := run_le F eq x D q le_rfl
  have hq : (queries F eq x).take q = queries F eq x := by
    exact List.take_of_length_le (by rw [length_queries])
  rw [hq] at ih
  have hlen : ((queries F eq x).map (fun e => (e, D e))).length = q := by simp [length_queries]
  have hnone : (queries F eq x)[q]? = none := by
    rw [List.getElem?_eq_none_iff, length_queries]
  rw [run, ih]
  simp only [rule, hlen, hnone]

theorem arr_final (x : Fin s → KSet n F.k) (D : Array F.values n) (j : Fin s) :
    arr F eq j ((queries F eq x).map (fun e => (e, D e))) = restrictArray D (enum (x j)) := by
  funext e
  simp [arr, queries, restrictArray]

theorem acc_final (x : Fin s → KSet n F.k) (D : Array F.values n) :
    acc F eq ((queries F eq x).map (fun e => (e, D e))) = true ↔
      ∀ j, (x j).1 ∉ Violations F D := by
  simp only [acc, decide_eq_true_eq, arr_final, mem_pred_iff_not_violation]

theorem rule_measurable_fixed (hmeas : PredicateMeasurable F) (x : Fin s → KSet n F.k) :
    Measurable (rule F eq x) := by
  apply measurable_list
  intro m
  cases hQ : (queries F eq x)[m]? with
  | some e =>
    have : (fun v : Fin m → Edge n × F.values => rule F eq x (List.ofFn v)) = fun _ => .inr e := by
      funext v; simp [rule, hQ]
    rw [this]; exact measurable_const
  | none =>
    have : (fun v : Fin m → Edge n × F.values => rule F eq x (List.ofFn v)) =
        fun v => .inl (acc F eq (List.ofFn v)) := by
      funext v; simp [rule, hQ]
    rw [this]
    apply measurable_inl.comp
    apply measurable_to_bool
    have harr : ∀ j, Measurable fun v : Fin m → Edge n × F.values => arr F eq j (List.ofFn v) := by
      intro j
      apply measurable_pi_lambda
      intro e
      by_cases hp : (eq (j, e)).val < m
      · have : (fun v : Fin m → Edge n × F.values => arr F eq j (List.ofFn v) e) =
            fun v => (v ⟨_, hp⟩).2 := by
          funext v; simp [arr, hp]
        rw [this]; exact measurable_snd.comp (measurable_pi_apply _)
      · have : (fun v : Fin m → Edge n × F.values => arr F eq j (List.ofFn v) e) =
            fun _ => dflt F := by
          funext v; simp [arr, hp]
        rw [this]; exact measurable_const
    have : (fun v : Fin m → Edge n × F.values => acc F eq (List.ofFn v)) ⁻¹' {true} =
        ⋂ j, (fun v : Fin m → Edge n × F.values => arr F eq j (List.ofFn v)) ⁻¹' F.predicate := by
      ext v; simp [acc]
    rw [this]
    exact MeasurableSet.iInter fun j => harr j hmeas

def tester (hmeas : PredicateMeasurable F) [Nonempty (KSet n F.k)] : RandomTree F.values n where
  Seed := Fin s → KSet n F.k
  seedSpace := inferInstance
  law := (PMF.uniformOfFintype _).toMeasure
  probability := inferInstance
  rule := rule F eq
  rule_measurable := by
    apply measurable_from_prod_countable_right
    intro x
    exact rule_measurable_fixed F eq hmeas x

theorem tester_isTester (hmeas : PredicateMeasurable F) [Nonempty (KSet n F.k)]
    (ε : ℝ) (hsound : ∀ D : Array F.values n, ε < repairDistance F D →
      (PMF.uniformOfFintype (Fin s → KSet n F.k)).toMeasure
        ↑(Fintype.piFinset fun _ : Fin s =>
          (Finset.univ.filter fun S : KSet n F.k => S.1 ∉ Violations F D)) ≤ 1 / 3) :
    IsTester F ε q (tester (n := n) F eq hmeas) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro D (x : Fin s → KSet n F.k)
    change (run (rule F eq x) (fun _ => D) (q + 1)).decision.isSome ∧
      (run (rule F eq x) (fun _ => D) (q + 1)).history.length ≤ q
    rw [run_final]
    simp [length_queries]
  · intro D
    exact ⟨@MeasurableSet.of_discrete (Fin s → KSet n F.k) _ _ _,
      @MeasurableSet.of_discrete (Fin s → KSet n F.k) _ _ _⟩
  · intro D hD
    have : acceptEvent (tester (n := n) F eq hmeas) q D = Set.univ := by
      apply Set.eq_univ_of_forall
      rintro (x : Fin s → KSet n F.k)
      change (run (rule F eq x) (fun _ => D) (q + 1)).decision = some true
      rw [run_final]
      simp only [Option.some.injEq]
      rw [acc_final]
      intro j hV
      simp only [Violations, Finset.mem_filter, Finset.mem_univ, true_and] at hV
      obtain ⟨-, f, -, hf⟩ := hV
      exact hf (hD f)
    rw [this]
    exact measure_univ
  · intro D hfar
    set P := Fintype.piFinset fun _ : Fin s =>
          (Finset.univ.filter fun S : KSet n F.k => S.1 ∉ Violations F D)
    have hrej : rejectEvent (tester (n := n) F eq hmeas) q D = (↑P : Set (Fin s → KSet n F.k))ᶜ := by
      ext (x : Fin s → KSet n F.k)
      change (run (rule F eq x) (fun _ => D) (q + 1)).decision = some false ↔ x ∉ P
      rw [run_final]
      simp only [Option.some.injEq, P, Fintype.mem_piFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [← acc_final F eq x D]
      simp
    rw [hrej]
    change 2 / 3 ≤ (PMF.uniformOfFintype (Fin s → KSet n F.k)).toMeasure (↑P)ᶜ
    rw [prob_compl_eq_one_sub (MeasurableSet.of_discrete)]
    have h1 := hsound D hfar
    have hne : (PMF.uniformOfFintype (Fin s → KSet n F.k)).toMeasure ↑P ≠ ⊤ := measure_ne_top _ _
    apply ENNReal.le_sub_of_add_le_left hne
    calc _ ≤ (1 / 3 : ENNReal) + 2 / 3 := add_le_add_left h1 _
      _ = 1 := by
        rw [ENNReal.div_add_div_same]
        norm_num
        exact ENNReal.div_self (by norm_num) (by norm_num)

end sampling

def trivialTester (F : LocalData) (n : ℕ) : RandomTree F.values n where
  Seed := Unit
  seedSpace := inferInstance
  law := Measure.dirac ()
  probability := inferInstance
  rule := fun _ _ => .inl true
  rule_measurable := measurable_const

theorem run_trivial (F : LocalData) {n : ℕ} (O : History F.values n → Edge n → F.values) :
    ∀ t, run (fun _ => (.inl true : Action n)) O (t + 1) = ⟨[], some true⟩
  | 0 => by simp [run]
  | t + 1 => by rw [run, run_trivial F O t]

theorem trivial_isTester (F : LocalData) {n : ℕ} (ε : ℝ) (q : ℕ)
    (hno : ∀ D : Array F.values n, ¬ ε < repairDistance F D) :
    IsTester F ε q (trivialTester F n) := by
  refine ⟨?_, ?_, ?_, fun D h => absurd h (hno D)⟩
  · intro D x
    change (run (fun _ => (.inl true : Action n)) (fun _ => D) (q + 1)).decision.isSome ∧
      (run (fun _ => (.inl true : Action n)) (fun _ => D) (q + 1)).history.length ≤ q
    rw [run_trivial]; simp
  · intro D
    exact ⟨@MeasurableSet.of_discrete Unit _ _ _, @MeasurableSet.of_discrete Unit _ _ _⟩
  · intro D _
    have : acceptEvent (trivialTester F n) q D = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      change (run (fun _ => (.inl true : Action n)) (fun _ => D) (q + 1)).decision = some true
      rw [run_trivial]
    rw [this]
    exact measure_univ

theorem valid_of_lt (F : LocalData) {n : ℕ} (hn : n < F.k) (D : Array F.values n) : Valid F D :=
  fun f => absurd (Fin.le_of_embedding f) (by omega)

theorem repairDistance_valid (F : LocalData) {n : ℕ} (D : Array F.values n) (hD : Valid F D) :
    repairDistance F D = 0 := by
  have hex : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m :=
    ⟨0, D, hD, by simp [discrepancy]⟩
  have : minimumEdits F D = 0 := by
    unfold minimumEdits
    rw [dif_pos hex, Nat.find_eq_zero]
    exact ⟨D, hD, by simp [discrepancy]⟩
  simp [repairDistance, this]

/-- Elementary estimate: if `ρ ≤ V/N` and `s ≥ log 3/ρ` then `3 (N-V)^s ≤ N^s`. -/
theorem key_real (N V s : ℕ) (hN : 0 < N) (hV : V ≤ N) (ρ : ℝ) (hρ : 0 < ρ)
    (hρv : ρ ≤ (V : ℝ) / N) (hs : Real.log 3 / ρ ≤ s) : 3 * (N - V) ^ s ≤ N ^ s := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set v : ℝ := (V : ℝ) / N with hv
  have hsub : ((N - V : ℕ) : ℝ) = N * (1 - v) := by
    rw [Nat.cast_sub hV, hv]; field_simp
  have h1v : 0 ≤ 1 - v := by
    rw [hv, sub_nonneg, div_le_one hNr]; exact_mod_cast hV
  have hexp : (1 - v) ^ s ≤ Real.exp (-v) ^ s := by
    apply pow_le_pow_left₀ h1v
    have := Real.add_one_le_exp (-v); linarith
  have hvs : Real.log 3 ≤ v * s := by
    have : Real.log 3 ≤ ρ * s := by
      rw [div_le_iff₀ hρ] at hs; linarith
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have hexp2 : Real.exp (-v) ^ s ≤ 1 / 3 := by
    rw [← Real.exp_nat_mul]
    calc Real.exp (s * -v) ≤ Real.exp (-Real.log 3) := Real.exp_le_exp.2 (by nlinarith)
      _ = 1 / 3 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have : (3 : ℝ) * ((N - V : ℕ) : ℝ) ^ s ≤ (N : ℝ) ^ s := by
    rw [hsub, mul_pow]
    have hNs : (0 : ℝ) ≤ (N : ℝ) ^ s := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (hexp.trans hexp2) hNs]
  exact_mod_cast this

theorem prob_piFinset {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (G : Finset K) (s : ℕ) :
    (PMF.uniformOfFintype (Fin s → K)).toMeasure ↑(Fintype.piFinset fun _ : Fin s => G) =
      ((G.card ^ s : ℕ) : ENNReal) / ((Fintype.card K ^ s : ℕ) : ENNReal) := by
  rw [PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul]
  push_cast
  rw [div_eq_mul_inv]

theorem nat_div_le_third (a b : ℕ) (hb : 0 < b) (h : 3 * a ≤ b) :
    ((a : ENNReal) / b) ≤ 1 / 3 := by
  rw [ENNReal.div_le_iff (by exact_mod_cast hb.ne') (ENNReal.natCast_ne_top b)]
  have h' : ((3 * a : ℕ) : ENNReal) ≤ b := by exact_mod_cast h
  calc (a : ENNReal) = 1 / 3 * ((3 * a : ℕ) : ENNReal) := by
        push_cast
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 1 / 3 * b := by gcongr

theorem card_good_add (F : LocalData) {n : ℕ} (D : Array F.values n) :
    (Finset.univ.filter fun S : KSet n F.k => S.1 ∉ Violations F D).card + (Violations F D).card =
      Fintype.card (KSet n F.k) := by
  have hb : (Finset.univ.filter fun S : KSet n F.k => S.1 ∈ Violations F D).card =
      (Violations F D).card := by
    apply Finset.card_bij (fun S _ => S.1)
    · intro S hS; simpa using hS
    · intro a _ b _ h; exact Subtype.ext h
    · intro T hT
      have hc : T.card = F.k := by
        simp only [Violations, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact hT.1
      exact ⟨⟨T, hc⟩, by simpa using hT, rfl⟩
  rw [← hb, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

end MetricTesting.Characterization.FWD

open MetricTesting.Characterization MetricTesting.Characterization.FWD

theorem solution (F : LocalData) (hP : TargetsNonempty F)
    (hmeas : PredicateMeasurable F) (ε : ℝ) (hε : 0 < ε)
    (hρ : 0 < removalModulus F ε) :
    HasTester F ε (removalQueryBound F ε) := by
  classical
  intro n _
  by_cases hfar : ∃ D : Array F.values n, ε < repairDistance F D
  swap
  · push Not at hfar
    exact ⟨trivialTester F n, trivial_isTester F ε _ fun D h => absurd (hfar D) (not_le.2 h)⟩
  obtain ⟨D0, hD0⟩ := hfar
  have hkn : F.k ≤ n := by
    by_contra h
    rw [repairDistance_valid F D0 (valid_of_lt F (by omega) D0)] at hD0
    linarith
  have hρle : ∀ D : Array F.values n, ε < repairDistance F D →
      removalModulus F ε ≤ ENNReal.ofReal (violationDensity F D) := by
    intro D hD
    unfold removalModulus
    exact (iInf_le _ n).trans ((iInf_le _ hkn).trans ((iInf_le _ D).trans (iInf_le _ hD)))
  have hρtop : removalModulus F ε ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hρle D0 hD0)
  set s := ⌈Real.log 3 / (removalModulus F ε).toReal⌉₊ with hs
  have hq : removalQueryBound F ε = F.k.choose 2 * s := by
    simp [removalQueryBound, hρtop, hs]
  rw [hq]
  have hcard : Fintype.card (Fin s × Edge F.k) = F.k.choose 2 * s := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin, mul_comm]
  have : Nonempty (KSet n F.k) :=
    ⟨⟨Finset.univ.map (Fin.castLEEmb hkn), by simp⟩⟩
  refine ⟨tester (n := n) F (Fintype.equivFinOfCardEq hcard) hmeas,
    tester_isTester F _ hmeas ε ?_⟩
  intro D hD
  have hN : 0 < Fintype.card (KSet n F.k) := Fintype.card_pos
  have hcardK : Fintype.card (KSet n F.k) = n.choose F.k := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have hadd := card_good_add F D
  rw [prob_piFinset]
  apply nat_div_le_third _ _ (by positivity)
  have hρpos : 0 < (removalModulus F ε).toReal := ENNReal.toReal_pos hρ.ne' hρtop
  have hV : (Violations F D).card ≤ Fintype.card (KSet n F.k) := by omega
  have hgood : (Finset.univ.filter fun S : KSet n F.k => S.1 ∉ Violations F D).card =
      Fintype.card (KSet n F.k) - (Violations F D).card := by omega
  rw [hgood]
  apply key_real _ _ s hN hV _ hρpos
  · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hρle D hD)
    rw [ENNReal.toReal_ofReal (by unfold violationDensity; positivity)] at h1
    rw [hcardK]
    exact h1
  · exact Nat.le_ceil _
