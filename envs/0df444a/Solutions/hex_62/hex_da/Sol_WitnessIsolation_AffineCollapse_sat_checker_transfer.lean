-- Prove2me | solution 1 for WitnessIsolation.AffineCollapse.sat_checker_transfer
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T17:24:02.815365+00:00
-- url     : https://prove2.me/submissions/0ba347a5-ce61-448f-9a2e-06b918218884

import Definitions.hex_2c.hex_77.Def_WitnessIsolation_AffineCollapse_model

set_option autoImplicit false
noncomputable section

open WitnessIsolation.AffineCollapse

private def rewireGate (f : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .neg i => .neg (f i)
  | .conj i j => .conj (f i) (f j)
  | .disj i j => .disj (f i) (f j)

private lemma rewireGate_refs (f : ℕ → ℕ) (g : Gate) :
    (rewireGate f g).refs = g.refs.map f := by
  cases g <;> rfl

private lemma rewireGate_value (f : ℕ → ℕ) (g : Gate) (a b : List Bool)
    (h : ∀ j ∈ g.refs, b.getD (f j) false = a.getD j false) :
    (rewireGate f g).value b = g.value a := by
  cases g <;> simp_all [rewireGate, Gate.value, Gate.refs]

private def runGates (gates : List Gate) (input : List Bool) : List Bool :=
  gates.foldl (fun a g => a ++ [g.value a]) input

private lemma runGates_rewire (gs : List Gate) (f : ℕ → ℕ) (a b : List Bool)
    (valid : ∀ i g, gs[i]? = some g → ∀ j ∈ g.refs, j < a.length + i)
    (ltLength : ∀ j < a.length, f j < b.length)
    (shift : ∀ k, f (a.length + k) = b.length + k)
    (agree : ∀ j < a.length, b.getD (f j) false = a.getD j false) :
    ∀ j < a.length + gs.length,
      (runGates (gs.map (rewireGate f)) b).getD (f j) false =
        (runGates gs a).getD j false := by
  induction gs generalizing a b with
  | nil => simpa [runGates] using agree
  | cons g gs ih =>
      have hRef : ∀ j ∈ g.refs, j < a.length :=
        fun j hj => by simpa using valid 0 g rfl j hj
      have hg := rewireGate_value f g a b (fun j hj => agree j (hRef j hj))
      simp only [List.map_cons, runGates, List.foldl_cons, hg] at *
      intro j hj
      apply ih (a ++ [g.value a]) (b ++ [g.value a])
      · intro i g' hget k hk
        have hget' : (g :: gs)[i+1]? = some g' := hget
        have := valid (i+1) g' hget' k hk
        simp only [List.length_append, List.length_singleton]
        omega
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk ⊢
        by_cases ht : k < a.length
        · exact Nat.lt_succ_of_lt (ltLength k ht)
        · have he : k = a.length := by omega
          rw [he, show f a.length = b.length from by simpa using shift 0]
          omega
      · intro k
        simp only [List.length_append, List.length_singleton]
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using shift (k+1)
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases ht : k < a.length
        · rw [List.getD_append _ _ _ _ (ltLength k ht), List.getD_append _ _ _ _ ht]
          exact agree k ht
        · have he : k = a.length := by omega
          rw [he, show f a.length = b.length from by simpa using shift 0,
            List.getD_append_right _ _ _ _ (Nat.le_refl _),
            List.getD_append_right _ _ _ _ (Nat.le_refl _)]
          simp [List.getD_eq_getElem?_getD]
      · simp only [List.length_append, List.length_cons] at hj ⊢
        omega

private lemma ofFn_getD {n : ℕ} (x : Bits n) (i : Fin n) :
    (List.ofFn x).getD i false = x i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

private lemma valid_gates_append {n : ℕ} {a b : List Gate}
    (ha : ∀ i g, a[i]? = some g → ∀ j ∈ g.refs, j < n+i)
    (hb : ∀ i g, b[i]? = some g → ∀ j ∈ g.refs, j < n+a.length+i) :
    ∀ i g, (a++b)[i]? = some g → ∀ j ∈ g.refs, j < n+i := by
  intro i g hg j hj
  by_cases hi : i < a.length
  · exact ha i g ((List.getElem?_append_left hi).symm.trans hg) j hj
  · have h := hb (i-a.length) g ((List.getElem?_append_right (by omega)).symm.trans hg) j hj
    omega

private lemma runGates_length (gs : List Gate) (a : List Bool) :
    (runGates gs a).length = a.length+gs.length := by
  induction gs generalizing a with
  | nil => simp [runGates]
  | cons g gs ih =>
      change (runGates gs (a ++ [g.value a])).length = a.length + (g::gs).length
      rw [ih]
      simp
      omega

private def wireAfter {n m : ℕ} (C : Circuit n m) (j : ℕ) : ℕ :=
  if h : j < m then C.outputs ⟨j,h⟩ else n+C.size+(j-m)

private lemma wireAfter_new {n m : ℕ} (C : Circuit n m) (k : ℕ) :
    wireAfter C (m+k) = n+C.size+k := by
  simp [wireAfter, show ¬m+k < m by omega]

private lemma wireAfter_lt {n m : ℕ} (C : Circuit n m) {k j : ℕ} (hj : j < m+k) :
    wireAfter C j < n+C.size+k := by
  unfold wireAfter
  split
  · rename_i h
    have := C.outputs_valid ⟨j,h⟩
    unfold Circuit.size
    omega
  · omega

private def compose {n m p : ℕ} (A : Circuit n m) (B : Circuit m p) : Circuit n p where
  gates := A.gates ++ B.gates.map (rewireGate (wireAfter A))
  valid := by
    apply valid_gates_append A.valid
    intro i g hg j hj
    rw [List.getElem?_map] at hg
    cases h : B.gates[i]? with
    | none => simp [h] at hg
    | some g' =>
        have hg' : g = rewireGate (wireAfter A) g' := by simpa [h] using hg.symm
        rw [hg', rewireGate_refs] at hj
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
        exact wireAfter_lt A (B.valid i g' h a ha)
  outputs i := wireAfter A (B.outputs i)
  outputs_valid i := by
    simpa only [List.length_append, List.length_map, ← Nat.add_assoc, Circuit.size] using
      wireAfter_lt A (B.outputs_valid i)

private lemma compose_size {n m p : ℕ} (A : Circuit n m) (B : Circuit m p) :
    (compose A B).size = A.size+B.size := by simp [compose, Circuit.size]

private lemma compose_eval {n m p : ℕ} (A : Circuit n m) (B : Circuit m p) (x : Bits n) :
    (compose A B).eval x = B.eval (A.eval x) := by
  let a := List.ofFn (A.eval x)
  let b := runGates A.gates (List.ofFn x)
  have ha : a.length = m := List.length_ofFn
  have hb : b.length = n+A.size := by
    dsimp only [b, Circuit.size]
    rw [runGates_length, List.length_ofFn]
  have he := runGates_rewire B.gates (wireAfter A) a b
    (by simpa only [ha] using B.valid)
    (fun j hj => by
      rw [ha] at hj
      rw [hb]
      exact wireAfter_lt A (k := 0) (by omega))
    (by simpa only [ha, hb] using wireAfter_new A)
    (by
      intro j hj
      rw [ha] at hj
      rw [wireAfter, dif_pos hj]
      change b.getD (A.outputs ⟨j,hj⟩) false = a.getD (⟨j,hj⟩ : Fin m) false
      rw [show a.getD (⟨j,hj⟩ : Fin m) false = A.eval x ⟨j,hj⟩ from ofFn_getD _ _]
      rfl)
  funext i
  unfold Circuit.eval compose
  dsimp only
  rw [List.foldl_append]
  exact he (B.outputs i) (by simpa only [ha] using B.outputs_valid i)

private def wireOnly {n m : ℕ} (w : Fin m → Fin n) : Circuit n m where
  gates := []
  valid := by simp
  outputs i := (w i).val
  outputs_valid i := by simpa only [List.length_nil, Nat.add_zero] using (w i).isLt

private lemma wireOnly_eval {n m : ℕ} (w : Fin m → Fin n) (x : Bits n) :
    (wireOnly w).eval x = x ∘ w := by
  funext i
  exact ofFn_getD x (w i)

/-- Keep the input wires as additional outputs, at zero gate cost. -/
private def keepInput {n m : ℕ} (C : Circuit n m) : Circuit n (n+m) where
  gates := C.gates
  valid := C.valid
  outputs := Fin.addCases Fin.val C.outputs
  outputs_valid i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.addCases_left]
      have := j.isLt
      omega
    · intro j
      simpa using C.outputs_valid j

private lemma keepInput_eval {n m : ℕ} (C : Circuit n m) (x : Bits n) :
    (keepInput C).eval x = Fin.addCases x (C.eval x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [keepInput, Circuit.eval, Fin.addCases_left]
    change (runGates C.gates (List.ofFn x)).getD j false = x j
    suffices ∀ gs : List Gate, ∀ a : List Bool, j.val < a.length →
        (runGates gs a).getD j false = a.getD j false by
      rw [this _ _ (by simp)]
      exact ofFn_getD x j
    intro gs
    induction gs with
    | nil => simp [runGates]
    | cons g gs ih =>
        intro a ha
        change (runGates gs (a ++ [g.value a])).getD j false = a.getD j false
        rw [ih _ (by simp; omega), List.getD_append _ _ _ _ ha]
  · simp [keepInput, Circuit.eval]

private lemma runGates_getD_input (gs : List Gate) (a : List Bool) {j : ℕ} (hj : j < a.length) :
    (runGates gs a).getD j false = a.getD j false := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
      change (runGates gs (a ++ [g.value a])).getD j false = a.getD j false
      rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hj]

private def keepSuffixInputs {n m p : ℕ} (C : Circuit (n+m) p) : Circuit (n+m) (m+p) where
  gates := C.gates
  valid := C.valid
  outputs := Fin.addCases (fun i : Fin m => n+i.val) C.outputs
  outputs_valid i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.addCases_left]
      have := j.isLt
      omega
    · intro j
      simpa using C.outputs_valid j

private lemma keepSuffixInputs_eval {n m p : ℕ} (C : Circuit (n+m) p) (x : Bits (n+m)) :
    (keepSuffixInputs C).eval x = Fin.addCases (fun i => x (Fin.natAdd n i)) (C.eval x) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [keepSuffixInputs, Circuit.eval, Fin.addCases_left]
    change (runGates C.gates (List.ofFn x)).getD (n+j.val) false = x (Fin.natAdd n j)
    rw [runGates_getD_input _ _ (by simp)]
    exact ofFn_getD x (Fin.natAdd n j)
  · intro j
    simp [keepSuffixInputs, Circuit.eval]

private def juxtapose {n m p : ℕ} (A : Circuit n m) (B : Circuit n p) : Circuit n (m+p) :=
  compose (keepInput A) (keepSuffixInputs (compose (wireOnly (Fin.castAdd m)) B))

private lemma juxtapose_size {n m p : ℕ} (A : Circuit n m) (B : Circuit n p) :
    (juxtapose A B).size = A.size+B.size := by
  rw [juxtapose, compose_size]
  change A.size + (compose (wireOnly (Fin.castAdd m)) B).size = _
  rw [compose_size]
  simp [wireOnly, Circuit.size]

private lemma juxtapose_eval {n m p : ℕ} (A : Circuit n m) (B : Circuit n p) (x : Bits n) :
    (juxtapose A B).eval x = Fin.addCases (A.eval x) (B.eval x) := by
  rw [juxtapose, compose_eval, keepSuffixInputs_eval, compose_eval, wireOnly_eval, keepInput_eval]
  have h : (Fin.addCases x (A.eval x)) ∘ Fin.castAdd m = x := by
    funext i
    simp
  rw [h]
  funext i
  simp

private def Realizes {n m : ℕ} (f : Bits n → Bits m) (k : ℕ) : Prop :=
  ∃ C : Circuit n m, C.size ≤ k ∧ ∀ x, C.eval x = f x

private lemma realizes_comp {n m p k l : ℕ} {f : Bits n → Bits m} {g : Bits m → Bits p}
    (hf : Realizes f k) (hg : Realizes g l) : Realizes (g ∘ f) (k+l) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨compose A B, ?_, ?_⟩
  · rw [compose_size]
    exact Nat.add_le_add hA hB
  · intro x
    rw [compose_eval, eA, eB]
    rfl

private lemma realizes_join {n m p k l : ℕ} {f : Bits n → Bits m} {g : Bits n → Bits p}
    (hf : Realizes f k) (hg : Realizes g l) :
    Realizes (fun x => Fin.addCases (f x) (g x)) (k+l) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨juxtapose A B, ?_, ?_⟩
  · rw [juxtapose_size]
    exact Nat.add_le_add hA hB
  · intro x
    rw [juxtapose_eval, eA, eB]

private lemma realizes_wire {n m : ℕ} (w : Fin m → Fin n) : Realizes (fun x => x ∘ w) 0 :=
  ⟨wireOnly w, le_rfl, wireOnly_eval w⟩

private def scalar {n : ℕ} (f : Bits n → Bool) : Bits n → Bits 1 := fun x _ => f x

private def singleGate (n : ℕ) (g : Gate) (h : ∀ j ∈ g.refs, j < n) : Circuit n 1 where
  gates := [g]
  valid := by
    intro i g' hg j hj
    cases i with
    | zero =>
        have he : g = g' := by simpa using hg
        subst g'
        simpa using h j hj
    | succ i => simp at hg
  outputs _ := n
  outputs_valid _ := by simp

private lemma singleGate_eval (n : ℕ) (g : Gate) (h : ∀ j ∈ g.refs, j < n) (x : Bits n) :
    (singleGate n g h).eval x = fun _ => g.value (List.ofFn x) := by
  funext i
  change (List.ofFn x ++ [g.value (List.ofFn x)]).getD n false = _
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

private lemma realizes_const (n : ℕ) (b : Bool) : Realizes (scalar fun _ : Bits n => b) 1 :=
  ⟨singleGate n (.const b) (by simp [Gate.refs]), le_rfl, fun x => singleGate_eval _ _ _ x⟩

private lemma realizes_not : Realizes (scalar fun x : Bits 1 => !x 0) 1 := by
  have h : ∀ j ∈ (Gate.neg 0).refs, j < 1 := by
    intro j hj
    simp only [Gate.refs, List.mem_singleton] at hj
    omega
  refine ⟨singleGate 1 (.neg 0) h, le_rfl, ?_⟩
  intro x
  rw [singleGate_eval]
  rfl

private lemma realizes_and : Realizes (scalar fun x : Bits 2 => x 0 && x 1) 1 := by
  have h : ∀ j ∈ (Gate.conj 0 1).refs, j < 2 := by
    intro j hj
    simp only [Gate.refs, List.mem_cons, List.mem_nil_iff, or_false] at hj
    omega
  refine ⟨singleGate 2 (.conj 0 1) h, le_rfl, ?_⟩
  intro x
  rw [singleGate_eval]
  rfl

private lemma realizes_or : Realizes (scalar fun x : Bits 2 => x 0 || x 1) 1 := by
  have h : ∀ j ∈ (Gate.disj 0 1).refs, j < 2 := by
    intro j hj
    simp only [Gate.refs, List.mem_cons, List.mem_nil_iff, or_false] at hj
    omega
  refine ⟨singleGate 2 (.disj 0 1) h, le_rfl, ?_⟩
  intro x
  rw [singleGate_eval]
  rfl

private lemma realizes_scalar_not {n k : ℕ} {f : Bits n → Bool} (hf : Realizes (scalar f) k) :
    Realizes (scalar fun x => !f x) (k+1) := realizes_comp hf realizes_not

private lemma realizes_scalar_and {n k l : ℕ} {f g : Bits n → Bool}
    (hf : Realizes (scalar f) k) (hg : Realizes (scalar g) l) :
    Realizes (scalar fun x => f x && g x) (k+l+1) := realizes_comp (realizes_join hf hg) realizes_and

private lemma realizes_scalar_or {n k l : ℕ} {f g : Bits n → Bool}
    (hf : Realizes (scalar f) k) (hg : Realizes (scalar g) l) :
    Realizes (scalar fun x => f x || g x) (k+l+1) := realizes_comp (realizes_join hf hg) realizes_or

private lemma realizes_mono {n m a b : ℕ} {f : Bits n → Bits m}
    (h : Realizes f a) (hab : a ≤ b) : Realizes f b := by
  obtain ⟨C, hc, hC⟩ := h
  exact ⟨C, hc.trans hab, hC⟩

private lemma realizes_bit {n : ℕ} (i : Fin n) : Realizes (scalar fun x => x i) 0 :=
  realizes_wire (fun _ : Fin 1 => i)

private lemma realizes_literal {n : ℕ} (i : Fin n) (b : Bool) :
    Realizes (scalar fun x => x i == b) 1 := by
  cases b
  · have he : (fun x : Bits n => x i == false) = (fun x => !x i) := by
      funext x; cases x i <;> rfl
    rw [he]
    exact realizes_scalar_not (realizes_bit i)
  · have he : (fun x : Bits n => x i == true) = (fun x => x i) := by
      funext x; cases x i <;> rfl
    rw [he]
    exact realizes_mono (realizes_bit i) (by omega)

private lemma realizes_all {n : ℕ} {α : Type} (S : Finset α) (f : α → Bits n → Bool)
    (cost : α → ℕ) (hf : ∀ a ∈ S, Realizes (scalar (f a)) (cost a)) :
    Realizes (scalar fun x => decide (∀ a ∈ S, f a x = true))
      ((∑ a ∈ S, cost a)+S.card+1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa [scalar] using realizes_const n true
  | @insert a S ha ih =>
      have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have h := realizes_scalar_and (hf a (Finset.mem_insert_self a S)) hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      convert h using 1
      · funext x i
        simp [scalar]
      · omega

private lemma realizes_any {n : ℕ} {α : Type} (S : Finset α) (f : α → Bits n → Bool)
    (cost : α → ℕ) (hf : ∀ a ∈ S, Realizes (scalar (f a)) (cost a)) :
    Realizes (scalar fun x => decide (∃ a ∈ S, f a x = true))
      ((∑ a ∈ S, cost a)+S.card+1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa [scalar] using realizes_const n false
  | @insert a S ha ih =>
      have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have h := realizes_scalar_or (hf a (Finset.mem_insert_self a S)) hs
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      convert h using 1
      · funext x i
        simp [scalar]
      · omega

private lemma realizes_word_eq {n : ℕ} (p : Bits n) :
    Realizes (scalar fun x => decide (x = p)) (2*n+1) := by
  classical
  have h := realizes_all Finset.univ (fun (i : Fin n) (x : Bits n) => x i == p i) (fun _ => 1)
    (fun i _ => realizes_literal i (p i))
  convert h using 1
  · funext x i
    simp [scalar, funext_iff]
  · simp [two_mul]

private lemma realizes_truth_table {n : ℕ} (P : Bits n → Prop) [DecidablePred P] :
    Realizes (scalar fun x => decide (P x))
      ((Finset.univ.filter P).card*(2*n+2)+1) := by
  classical
  have h := realizes_any (Finset.univ.filter P) (fun p x => decide (x = p)) (fun _ => 2*n+1)
    (fun p _ => realizes_word_eq p)
  convert h using 1
  · funext x i
    simp [scalar]
  · simp [Nat.mul_add, Nat.add_assoc]
    omega

/-- Attainment in the official SAT model, using a finite truth-table decider. -/
lemma satComplexity_attains (s v : ℕ) : ∃ C : Circuit (paddedWidth s) 1,
    DecidesSAT s v C ∧ satComplexity s v = (C.size : ℕ∞) := by
  classical
  obtain ⟨C, _, hC⟩ := realizes_truth_table (CappedSAT s v)
  have existsSize : ∃ k, ∃ D : Circuit (paddedWidth s) 1, DecidesSAT s v D ∧ D.size = k := by
    refine ⟨C.size, C, ?_, rfl⟩
    intro x
    simp [Circuit.accepts, hC x, scalar]
  obtain ⟨D, hD, hSize⟩ := Nat.find_spec existsSize
  refine ⟨D, hD, le_antisymm ?_ ?_⟩
  · exact iInf_le (fun E : {C : Circuit (paddedWidth s) 1 // DecidesSAT s v C} =>
      (E.val.size : ℕ∞)) ⟨D,hD⟩
  · apply le_iInf
    intro E
    rw [hSize]
    exact_mod_cast Nat.find_min' existsSize ⟨E.val, E.property, rfl⟩

private lemma realizes_vector {n m : ℕ} (f : Bits n → Bits m) (cost : Fin m → ℕ)
    (hf : ∀ i, Realizes (scalar fun x => f x i) (cost i)) :
    Realizes f (∑ i, cost i) := by
  induction m with
  | zero =>
      rw [Fin.sum_univ_zero]
      convert realizes_wire (Fin.elim0 : Fin 0 → Fin n) using 1
  | succ m ih =>
      have hprefix := ih (fun x i => f x i.castSucc) (fun i => cost i.castSucc)
        (fun i => hf i.castSucc)
      have hsuffix := hf (Fin.last m)
      rw [Fin.sum_univ_castSucc]
      convert realizes_join hprefix hsuffix using 1
      funext x i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show Fin.last m = Fin.natAdd m (0 : Fin 1) by ext; rfl]
        simp [scalar]
      · rw [show j.castSucc = Fin.castAdd 1 j by ext; rfl]
        simp
        rfl

private lemma realizes_keep {n m c : ℕ} {f : Bits n → Bits m} (h : Realizes f c) :
    Realizes (fun x => Fin.addCases x (f x)) c := by
  obtain ⟨C, hc, hC⟩ := h
  exact ⟨keepInput C, hc, fun x => by rw [keepInput_eval, hC x]⟩

private def stateIter {n m : ℕ} (step : ℕ → Bits (n+m) → Bits m) (init : Bits n → Bits m) :
    ℕ → Bits n → Bits m
  | 0 => init
  | r+1 => fun x => step r (Fin.addCases x (stateIter step init r x))

/-- Each transition sees the unchanged input and the state written by the previous one. -/
private lemma realizes_stateIter {n m c d : ℕ} {step : ℕ → Bits (n+m) → Bits m}
    {init : Bits n → Bits m} (hInit : Realizes init c) (hStep : ∀ i, Realizes (step i) d) (r : ℕ) :
    Realizes (stateIter step init r) (c+r*d) := by
  induction r with
  | zero => simpa [stateIter] using hInit
  | succ r ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact realizes_comp (realizes_keep ih) (hStep r)

private lemma realizes_congr {n m c : ℕ} {f g : Bits n → Bits m} (h : Realizes f c)
    (hf : ∀ x, f x = g x) : Realizes g c := by
  obtain ⟨C,hC,hEval⟩ := h
  exact ⟨C, hC, fun x => (hEval x).trans (hf x)⟩

private lemma segment_prefix_iff {n start : ℕ} (pattern : List Bool)
    (hEnd : start+pattern.length ≤ n) (x : Bits n) :
    pattern <+: (List.ofFn x).drop start ↔
      ∀ i : Fin pattern.length, x ⟨start+i.val, by have := i.isLt; omega⟩ = pattern[i.val] := by
  constructor
  · intro h i
    have hget := h.getElem i.isLt
    simp only [List.getElem_drop, List.getElem_ofFn] at hget
    simpa only [Nat.add_comm] using hget.symm
  · intro h
    apply List.prefix_iff_eq_take.mpr
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro i hi hi'
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      simpa only [Nat.add_comm] using (h ⟨i,hi⟩).symm

private lemma realizes_pattern {n start : ℕ} (pattern : List Bool)
    (hEnd : start+pattern.length ≤ n) :
    Realizes (scalar fun x : Bits n => decide (pattern <+: (List.ofFn x).drop start))
      (2*pattern.length+1) := by
  let inputBit (i : Fin pattern.length) : Fin n := ⟨start+i.val, by have := i.isLt; omega⟩
  have h := realizes_all Finset.univ (fun i (x : Bits n) => x (inputBit i) == pattern[i.val])
    (fun _ => 1) (fun i _ => realizes_literal (inputBit i) pattern[i.val])
  apply realizes_congr (by simpa [two_mul] using h)
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [scalar, decide_eq_true_eq]
  exact (segment_prefix_iff pattern hEnd x).symm

private def advance {n m : ℕ} (edge : Fin m → Fin m → Bits n → Bool)
    (x : Bits (n+m)) (j : Fin m) : Bool :=
  decide (∃ i : Fin m, x (Fin.natAdd n i) = true ∧ edge i j (x ∘ Fin.castAdd m) = true)

/-- One layer of dynamic programming through a relation, using one wire per state. -/
private lemma realizes_advance {n m k : ℕ} (edge : Fin m → Fin m → Bits n → Bool)
    (hEdge : ∀ i j, Realizes (scalar (edge i j)) k) :
    Realizes (advance edge) (m*(m*(k+2)+1)) := by
  have h j : Realizes (scalar fun x : Bits (n+m) => advance edge x j) (m*(k+2)+1) := by
    have hc (i : Fin m) : Realizes
        (scalar fun x : Bits (n+m) => x (Fin.natAdd n i) && edge i j (x ∘ Fin.castAdd m)) (k+1) :=
      by
        simpa only [Nat.zero_add] using (realizes_scalar_and (realizes_bit (Fin.natAdd n i))
          (realizes_comp (realizes_wire (Fin.castAdd m)) (hEdge i j)))
    have ht := realizes_any Finset.univ
      (fun i (x : Bits (n+m)) => x (Fin.natAdd n i) && edge i j (x ∘ Fin.castAdd m))
      (fun _ => k+1) (fun i _ => hc i)
    have hCost : (∑ _i : Fin m, (k+1))+(Finset.univ : Finset (Fin m)).card+1 = m*(k+2)+1 := by
      simp [Nat.mul_add, Nat.add_assoc]
      omega
    rw [hCost] at ht
    apply realizes_congr ht
    intro x
    funext i
    simp [scalar, advance, Bool.and_eq_true]
  simpa using realizes_vector (advance edge) (fun _ => m*(k+2)+1) h

private abbrev GateIndex (s : ℕ) := Bool ⊕ (Fin (s+1) ⊕ (Bool × Fin (s+1) × Fin (s+1)))

private def selectGate {s : ℕ} : GateIndex s → Gate
  | .inl b => .const b
  | .inr (.inl i) => .neg i.val
  | .inr (.inr (false, i, j)) => .conj i.val j.val
  | .inr (.inr (true, i, j)) => .disj i.val j.val

private def gateEdge (s n count : ℕ) (i j : Fin (s+1)) (x : Bits s) : Bool :=
  decide (∃ a : GateIndex s,
    i.val + (gateCode (selectGate a)).length = j.val ∧
    (∀ w ∈ (selectGate a).refs, w < n+count) ∧
    gateCode (selectGate a) <+: (List.ofFn x).drop i.val)

private lemma realizes_gateEdge (s n count : ℕ) (i j : Fin (s+1)) :
    Realizes (scalar (gateEdge s n count i j)) (Fintype.card (GateIndex s)*(2*s+2)+1) := by
  let P (a : GateIndex s) (x : Bits s) : Prop :=
    i.val+(gateCode (selectGate a)).length = j.val ∧
      (∀ w ∈ (selectGate a).refs, w < n+count) ∧ gateCode (selectGate a) <+: (List.ofFn x).drop i.val
  have h (a : GateIndex s) : Realizes (scalar fun x => decide (P a x)) (2*s+1) := by
    by_cases ha : i.val+(gateCode (selectGate a)).length = j.val ∧
        (∀ w ∈ (selectGate a).refs, w < n+count)
    · have hb : i.val+(gateCode (selectGate a)).length ≤ s := by
        rw [ha.1]
        have := j.isLt
        omega
      have h := realizes_mono (realizes_pattern _ hb) (by omega : 2*(gateCode (selectGate a)).length+1 ≤ 2*s+1)
      apply realizes_congr h
      intro x
      funext l
      apply Bool.eq_iff_iff.mpr
      simp only [scalar, decide_eq_true_eq, P, ha.1, true_and]
      exact ⟨fun hp => ⟨ha.2, hp⟩, And.right⟩
    · have h := realizes_mono (realizes_const s false) (by omega : 1 ≤ 2*s+1)
      apply realizes_congr h
      intro x
      funext l
      have hn : ¬P a x := fun h => ha ⟨h.1, h.2.1⟩
      simp [scalar, hn]
  have hAny := realizes_any Finset.univ (fun a x => decide (P a x)) (fun _ => 2*s+1)
    (fun i _ => h i)
  have hCost : (∑ _i : GateIndex s, (2*s+1))+(Finset.univ : Finset (GateIndex s)).card+1 =
      Fintype.card (GateIndex s)*(2*s+2)+1 := by
    simp [Nat.mul_add, Nat.add_assoc]
    omega
  rw [hCost] at hAny
  apply realizes_congr hAny
  intro x
  funext l
  simp [scalar, gateEdge, P]

private def gatePointers {s : ℕ} (n : ℕ) (start : Fin (s+1)) : ℕ → Bits s → Bits (s+1) :=
  stateIter (fun count => advance (gateEdge s n count)) (fun _ j => decide (j = start))

private lemma realizes_gatePointers {s : ℕ} (n : ℕ) (start : Fin (s+1)) (count : ℕ) :
    Realizes (gatePointers n start count)
      (s+1 + count*((s+1)*((s+1)*(Fintype.card (GateIndex s)*(2*s+2)+3)+1))) := by
  apply realizes_stateIter
  · simpa using realizes_vector (fun (_ : Bits s) (j : Fin (s+1)) => decide (j = start))
      (fun _ => 1) (fun j => realizes_const s (decide (j = start)))
  · intro i
    have h := realizes_advance (gateEdge s n i) (realizes_gateEdge s n i)
    simpa only [Nat.add_assoc] using h
lemma readNat_code (n : ℕ) (rest : List Bool) : readNat (natCode n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h : natCode (n+1) ++ rest = true :: (natCode n ++ rest) := by
        simp [natCode, List.replicate_succ]
      rw [h]
      simp [readNat, ih]

lemma readNat_sound {input rest : List Bool} {n : ℕ} (h : readNat input = some (n, rest)) :
    input = natCode n ++ rest := by
  induction input generalizing n rest with
  | nil => simp [readNat] at h
  | cons b tail ih =>
      cases b with
      | false =>
          simp [readNat] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
      | true =>
          cases hr : readNat tail with
          | none => simp [readNat, hr] at h
          | some pair =>
              rcases pair with ⟨k, rs⟩
              simp [readNat, hr] at h
              rcases h with ⟨rfl, rfl⟩
              simp [ih hr, natCode, List.replicate_succ]

lemma readGate_code (g : Gate) (rest : List Bool) : readGate (gateCode g ++ rest) = some (g, rest) := by
  cases g with
  | const b => cases b <;> rfl
  | neg i => simp [gateCode, readGate, readNat_code]
  | conj i j => simp [gateCode, List.append_assoc, readGate, readNat_code]
  | disj i j => simp [gateCode, List.append_assoc, readGate, readNat_code]

lemma readGate_sound {input rest : List Bool} {g : Gate} (h : readGate input = some (g, rest)) :
    input = gateCode g ++ rest := by
  unfold readGate at h
  split at h
  · rename_i b xs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases b <;> rfl
  · rename_i xs
    cases hn : readNat xs with
    | none => simp [hn] at h
    | some pair =>
        rcases pair with ⟨i, ys⟩
        simp [hn] at h
        rcases h with ⟨rfl,rfl⟩
        simp [gateCode, readNat_sound hn]
  · rename_i xs
    cases hn : readNat xs with
    | none => simp [hn] at h
    | some pair =>
        rcases pair with ⟨i, ys⟩
        cases hm : readNat ys with
        | none => simp [hn, hm] at h
        | some pair' =>
            rcases pair' with ⟨j, zs⟩
            simp [hn, hm] at h
            rcases h with ⟨rfl,rfl⟩
            simp [gateCode, List.append_assoc, readNat_sound hn, readNat_sound hm]
  · rename_i xs
    cases hn : readNat xs with
    | none => simp [hn] at h
    | some pair =>
        rcases pair with ⟨i, ys⟩
        cases hm : readNat ys with
        | none => simp [hn, hm] at h
        | some pair' =>
            rcases pair' with ⟨j, zs⟩
            simp [hn, hm] at h
            rcases h with ⟨rfl,rfl⟩
            simp [gateCode, List.append_assoc, readNat_sound hn, readNat_sound hm]
  · simp at h

lemma readGates_code (gates : List Gate) (rest : List Bool) :
    readGates gates.length (gates.flatMap gateCode ++ rest) = some (gates, rest) := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
      simp [readGates, List.flatMap_cons, List.append_assoc, readGate_code, ih]

lemma readGates_sound {count : ℕ} {input rest : List Bool} {gates : List Gate}
    (h : readGates count input = some (gates, rest)) :
    gates.length = count ∧ input = gates.flatMap gateCode ++ rest := by
  induction count generalizing input gates rest with
  | zero =>
      simp [readGates] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ count ih =>
      cases hg : readGate input with
      | none => simp [readGates, hg] at h
      | some pair =>
          rcases pair with ⟨g, ys⟩
          cases hs : readGates count ys with
          | none => simp [readGates, hg, hs] at h
          | some pair' =>
              rcases pair' with ⟨gs,zs⟩
              simp [readGates, hg, hs] at h
              rcases h with ⟨rfl,rfl⟩
              obtain ⟨hcount, hr⟩ := ih hs
              simp [hcount, List.append_assoc, readGate_sound hg, hr]

lemma parse_encode (d : Description) (rest : List Bool) : parse (d.encode rest) = some d := by
  cases d
  simp [parse, Description.encode, List.append_assoc, readNat_code, readGates_code]

lemma decode_encode {d : Description} (h : d.Valid) (rest : List Bool) :
    decode (d.encode rest) = some d := by
  unfold decode
  rw [parse_encode]
  change (if d.Valid ∧ d.inputs ≤ (d.encode rest).length then some d else none) = some d
  have hLen : d.inputs ≤ (d.encode rest).length := by
    simp only [Description.encode, List.length_append, natCode, List.length_replicate, List.length_singleton]
    omega
  rw [if_pos ⟨h,hLen⟩]

lemma parse_sound {input : List Bool} {d : Description} (h : parse input = some d) :
    ∃ rest, input = d.encode rest := by
  cases hn : readNat input with
  | none => simp [parse, hn] at h
  | some pair =>
      rcases pair with ⟨n, as⟩
      cases hk : readNat as with
      | none => simp [parse, hn, hk] at h
      | some pair =>
          rcases pair with ⟨k, bs⟩
          cases hG : readGates k bs with
          | none => simp [parse, hn, hk, hG] at h
          | some pair =>
              rcases pair with ⟨gs, cs⟩
              cases ho : readNat cs with
              | none => simp [parse, hn, hk, hG, ho] at h
              | some pair =>
                  rcases pair with ⟨o, ds⟩
                  simp [parse, hn, hk, hG, ho] at h
                  subst d
                  obtain ⟨hl, hr⟩ := readGates_sound hG
                  refine ⟨ds, ?_⟩
                  rw [readNat_sound hn, readNat_sound hk, hr, readNat_sound ho, Description.encode, hl]
                  simp [List.append_assoc]

lemma decode_sound {input : List Bool} {d : Description} (h : decode input = some d) :
    d.Valid ∧ ∃ rest, input = d.encode rest := by
  cases hp : parse input with
  | none => simp [decode, hp] at h
  | some e =>
      unfold decode at h
      rw [hp] at h
      change (if e.Valid ∧ e.inputs ≤ input.length then some e else none) = some d at h
      split at h
      · rename_i he
        simp only [Option.some.injEq] at h
        subst d
        exact ⟨he.1, parse_sound hp⟩
      · simp at h

lemma ofFn_word_of_length (l : List Bool) {n : ℕ} (hLen : l.length = n) : List.ofFn (word l n) = l := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hLen.symm
  · intro i hi hi'
    simp only [List.getElem_ofFn, word, List.getD_eq_getElem _ _ hi']

lemma unpad_pad {s : ℕ} {w : List Bool} (hw : w.length ≤ s) : unpad s (pad s w) = some w := by
  let h := natCode w.length ++ List.replicate (s-w.length) false
  let p := w ++ List.replicate (s-w.length) false
  have hl : h.length = s+1 := by
    simp [h, natCode]; omega
  have hp : p.length = s := by simp [p]; omega
  have hWord : pad s w = word (h++p) (paddedWidth s) := by
    simp only [pad, h, p, natCode, show s+1-w.length = s-w.length+1 by omega,
      List.replicate_succ, List.append_assoc, List.singleton_append]
  have hList : List.ofFn (pad s w) = h++p := by
    rw [hWord, ofFn_word_of_length]
    simp [hl, hp, paddedWidth]
    omega
  simp only [unpad, hList, List.take_left' hl, List.drop_left' hl]
  unfold h
  rw [readNat_code]
  simp [hw, p]

private lemma all_false_eq_replicate {xs : List Bool} (h : xs.all (fun b => !b) = true) :
    xs = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      have h' := List.all_eq_true.mp h
      have hb : b = false := by simpa using h' b (by simp)
      have hxs : xs.all (fun b => !b) = true := List.all_eq_true.mpr
        (fun x hx => h' x (List.mem_cons_of_mem _ hx))
      simp [hb, List.replicate_succ]
      exact ih hxs

lemma unpad_exact {s : ℕ} {x : Bits (paddedWidth s)} {w : List Bool} :
    unpad s x = some w ↔ w.length ≤ s ∧ x = pad s w := by
  refine ⟨?_, fun ⟨h, hx⟩ => hx ▸ unpad_pad h⟩
  let header := (List.ofFn x).take (s+1)
  let payload := (List.ofFn x).drop (s+1)
  have hh : header.length = s+1 := by
    rw [List.length_take, List.length_ofFn]
    unfold paddedWidth
    omega
  have hp : payload.length = s := by
    rw [List.length_drop, List.length_ofFn]
    unfold paddedWidth
    omega
  change (do
    let (k,rest) ← readNat header
    if k ≤ s ∧ rest.all (fun b => !b) ∧ (payload.drop k).all (fun b => !b) then
      some (payload.take k) else none) = some w → _
  cases hr : readNat header with
  | none => simp
  | some pair =>
      rcases pair with ⟨k,rest⟩
      intro hs
      change (if k ≤ s ∧ rest.all (fun b => !b) ∧ (payload.drop k).all (fun b => !b) then
        some (payload.take k) else none) = some w at hs
      split at hs
      · rename_i h
        have hW := Option.some.inj hs
        have hw : w.length = k := by rw [← hW, List.length_take, hp]; omega
        refine ⟨by omega, ?_⟩
        have hn := readNat_sound hr
        have hLenRest : rest.length = s-k := by
          have := congrArg List.length hn
          simp only [List.length_append, natCode, List.length_replicate, List.length_singleton, hh] at this
          omega
        have hLenDrop : (payload.drop k).length = s-k := by simp [hp]
        have hH : header = List.replicate k true ++ List.replicate (s+1-k) false := by
          rw [hn, all_false_eq_replicate h.2.1, hLenRest]
          simp only [natCode, List.append_assoc, List.singleton_append,
            show s+1-k = (s-k)+1 by omega, List.replicate_succ]
        have hP : payload = w ++ List.replicate (s-k) false := by
          have hc := List.take_append_drop k payload
          rw [hW, all_false_eq_replicate h.2.2, hLenDrop] at hc
          exact hc.symm
        have hList : List.ofFn x =
            List.replicate w.length true ++ List.replicate (s+1-w.length) false ++
            w ++ List.replicate (s-w.length) false := by
          rw [hw, List.append_assoc, List.append_assoc, ← hP, ← List.append_assoc,
            ← hH]
          exact (List.take_append_drop _ _).symm
        funext i
        unfold pad word
        rw [← hList]
        symm
        simp [List.getD_eq_getElem?_getD, i.isLt]
      · simp at hs

private lemma ref_le_gateCode_length (g : Gate) {j : ℕ} (hj : j ∈ g.refs) :
    j ≤ (gateCode g).length := by
  cases g with
  | const b => simp [Gate.refs] at hj
  | neg i => simp [Gate.refs, gateCode, natCode] at *; omega
  | conj i k => simp [Gate.refs, gateCode, natCode] at *; omega
  | disj i k => simp [Gate.refs, gateCode, natCode] at *; omega

private lemma gateIndex_of_length {s : ℕ} {g : Gate} (h : (gateCode g).length ≤ s) :
    ∃ a : GateIndex s, selectGate a = g := by
  cases g with
  | const b => exact ⟨.inl b, rfl⟩
  | neg i =>
      have hi := (ref_le_gateCode_length (.neg i) (j := i) (by simp [Gate.refs])).trans h
      exact ⟨.inr (.inl ⟨i, by omega⟩), rfl⟩
  | conj i j =>
      have hi := (ref_le_gateCode_length (.conj i j) (j := i) (by simp [Gate.refs])).trans h
      have hj := (ref_le_gateCode_length (.conj i j) (j := j) (by simp [Gate.refs])).trans h
      exact ⟨.inr (.inr (false, ⟨i, by omega⟩, ⟨j, by omega⟩)), rfl⟩
  | disj i j =>
      have hi := (ref_le_gateCode_length (.disj i j) (j := i) (by simp [Gate.refs])).trans h
      have hj := (ref_le_gateCode_length (.disj i j) (j := j) (by simp [Gate.refs])).trans h
      exact ⟨.inr (.inr (true, ⟨i, by omega⟩, ⟨j, by omega⟩)), rfl⟩

private lemma gateEdge_correct {s n k : ℕ} (i j : Fin (s+1)) (x : Bits s) :
    gateEdge s n k i j x = true ↔ ∃ g,
      readGate ((List.ofFn x).drop i.val) = some (g, (List.ofFn x).drop j.val) ∧
      ∀ w ∈ g.refs, w < n+k := by
  simp only [gateEdge, decide_eq_true_eq]
  constructor
  · rintro ⟨a, hlen, hvalid, tail, htail⟩
    refine ⟨selectGate a, ?_, hvalid⟩
    have ht : (List.ofFn x).drop j.val = tail := by
      rw [← hlen, ← List.drop_drop, ← htail, List.drop_left]
    rw [← htail, readGate_code, ht]
  · rintro ⟨g, hg, hv⟩
    have he := readGate_sound hg
    have hlen : i.val + (gateCode g).length = j.val := by
      have h := congrArg List.length he
      simp only [List.length_append, List.length_drop, List.length_ofFn] at h
      have hi := i.isLt
      have hj := j.isLt
      omega
    obtain ⟨a, rfl⟩ := gateIndex_of_length (s := s) (g := g) (by have := j.isLt; omega)
    exact ⟨a, hlen, hv, _, he.symm⟩

private def validGateList (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i g, gs[i]? = some g → ∀ j ∈ g.refs, j < n+i

private lemma validGateList_snoc {n : ℕ} (gs : List Gate) (g : Gate) :
    validGateList n (gs ++ [g]) ↔ validGateList n gs ∧ ∀ j ∈ g.refs, j < n+gs.length := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i g' hg' j hj
      have hi := (List.getElem?_eq_some_iff.mp hg').choose
      exact h i g' ((List.getElem?_append_left hi).trans hg') j hj
    · intro j hj
      apply h gs.length g _ j hj
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
  · rintro ⟨h₁, h₂⟩
    apply valid_gates_append h₁
    intro i g' hget j hj
    cases i with
    | zero =>
        have he : g' = g := by simpa using hget.symm
        subst g'
        simpa using h₂ j hj
    | succ i => simp at hget

private lemma readGates_snoc (k : ℕ) (xs : List Bool) :
    readGates (k+1) xs = (do
      let (gs, ys) ← readGates k xs
      let (g, zs) ← readGate ys
      some (gs ++ [g], zs)) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases h : readGate xs with
      | none => simp [readGates, h]
      | some p =>
          rcases p with ⟨g, ys⟩
          simp only [readGates, h]
          change (readGates (k+1) ys >>= fun (gs, rest) => some (g :: gs, rest)) = _
          rw [ih]
          cases hgs : readGates k ys with
          | none => simp [hgs]
          | some p =>
              rcases p with ⟨gs, rest⟩
              cases hr : readGate rest <;> simp [hgs, hr]

private lemma gatePointers_correct {s : ℕ} (n : ℕ) (start finish : Fin (s+1)) (k : ℕ)
    (x : Bits s) : gatePointers n start k x finish = true ↔ ∃ gs,
      readGates k ((List.ofFn x).drop start.val) = some (gs, (List.ofFn x).drop finish.val) ∧
      validGateList n gs := by
  induction k generalizing finish with
  | zero =>
      change decide (finish = start) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · intro h
        subst finish
        exact ⟨[], rfl, by simp [validGateList]⟩
      · rintro ⟨gs, h, _⟩
        simp [readGates] at h
        have hl := h.2
        apply Fin.ext
        have := start.isLt
        have := finish.isLt
        omega
  | succ k ih =>
      have hStep : gatePointers n start (k+1) x finish = true ↔
          ∃ i, gatePointers n start k x i = true ∧ gateEdge s n k i finish x = true := by
        change advance (gateEdge s n k) (Fin.addCases x (gatePointers n start k x)) finish = true ↔ _
        simp only [advance, decide_eq_true_eq, Fin.addCases_right]
        have hx : Fin.addCases x (gatePointers n start k x) ∘ Fin.castAdd (s+1) = x := by
          funext i
          simp
        rw [hx]
      rw [hStep]
      constructor
      · rintro ⟨i, hi, hj⟩
        obtain ⟨gs, hgs, hvalid⟩ := (ih i).mp hi
        obtain ⟨g, hg, hv⟩ := (gateEdge_correct i finish x).mp hj
        have hl := (readGates_sound hgs).1
        refine ⟨gs ++ [g], ?_, (validGateList_snoc gs g).mpr ⟨hvalid, by simpa only [hl] using hv⟩⟩
        simp [readGates_snoc, hgs, hg]
      · rintro ⟨all, hall, hvalid⟩
        rw [readGates_snoc] at hall
        cases hgs : readGates k ((List.ofFn x).drop start.val) with
        | none => simp [hgs] at hall
        | some p =>
            rcases p with ⟨gs, mid⟩
            cases hg : readGate mid with
            | none => simp [hgs, hg] at hall
            | some p =>
                rcases p with ⟨g, tail⟩
                simp [hgs, hg] at hall
                rcases hall with ⟨rfl,rfl⟩
                obtain ⟨hl, he⟩ := readGates_sound hgs
                obtain ⟨h₁,h₂⟩ := (validGateList_snoc gs g).mp hvalid
                let i : Fin (s+1) := ⟨start.val + (gs.flatMap gateCode).length, by
                  have hlen := congrArg List.length he
                  simp only [List.length_drop, List.length_ofFn, List.length_append] at hlen
                  have := start.isLt
                  omega⟩
                have hi : (List.ofFn x).drop i.val = mid := by
                  dsimp only [i]
                  rw [← List.drop_drop, he, List.drop_left]
                refine ⟨i, (ih i).mpr ⟨gs, by simpa only [hi] using hgs, h₁⟩,
                  (gateEdge_correct i finish x).mpr ⟨g, by simpa only [hi] using hg, ?_⟩⟩
                simpa only [hl] using h₂

private def descriptionCircuit (d : Description) (hd : d.Valid) : Circuit d.inputs 1 where
  gates := d.gates
  valid := hd.1
  outputs _ := d.output
  outputs_valid _ := hd.2

private def exportDescription {n : ℕ} (C : Circuit n 1) : Description :=
  ⟨n, C.gates, C.outputs 0⟩

private lemma exportDescription_valid {n : ℕ} (C : Circuit n 1) : (exportDescription C).Valid :=
  ⟨C.valid, C.outputs_valid 0⟩

private lemma exportDescription_eval {n : ℕ} (C : Circuit n 1) (x : Bits n) :
    (exportDescription C).eval x = C.eval x 0 := rfl

private lemma description_restrict (d : Description) (hd : d.Valid) (f : Bits d.inputs → Bool)
    (k : ℕ) (hf : Realizes (scalar f) k) :
    ∃ C : Circuit d.inputs 1, C.size ≤ d.gates.length+k+1 ∧
      ∀ x : Bits d.inputs, (exportDescription C).eval x = (d.eval x && f x) := by
  have hD : Realizes (scalar d.eval) d.gates.length := by
    refine ⟨descriptionCircuit d hd, le_rfl, fun x => ?_⟩
    rfl
  obtain ⟨C, hc, he⟩ := realizes_scalar_and hD hf
  refine ⟨C, hc, fun x => ?_⟩
  rw [exportDescription_eval, he]
  rfl

private lemma gateCode_length_le {m : ℕ} {g : Gate} (h : ∀ j ∈ g.refs, j ≤ m) :
    (gateCode g).length ≤ 2*m+5 := by
  cases g with
  | const b => cases b <;> simp [gateCode]
  | neg j => simp [gateCode, natCode, Gate.refs] at *; omega
  | conj i j => simp [gateCode, natCode, Gate.refs] at *; omega
  | disj i j => simp [gateCode, natCode, Gate.refs] at *; omega

private lemma encode_length_le (d : Description) (hd : d.Valid) :
    (d.encode []).length ≤ (d.gates.length+1)*(2*(d.inputs+d.gates.length)+6) := by
  have hGate (g : Gate) (hg : g ∈ d.gates) : (gateCode g).length ≤ 2*(d.inputs+d.gates.length)+5 := by
    obtain ⟨i, hi, hr⟩ := List.mem_iff_getElem.mp hg
    apply gateCode_length_le
    intro j hj
    exact (hd.1 i g (List.getElem?_eq_some_iff.mpr ⟨hi, hr⟩) j hj).le.trans (by omega)
  have hCodes : (d.gates.flatMap gateCode).length ≤
      d.gates.length*(2*(d.inputs+d.gates.length)+5) := by
    rw [List.length_flatMap]
    let K := 2*(d.inputs+d.gates.length)+5
    have hSum (gs : List Gate) (hgs : ∀ g ∈ gs, (gateCode g).length ≤ K) :
        (gs.map fun g => (gateCode g).length).sum ≤ gs.length*K := by
      induction gs with
      | nil => simp
      | cons b bs ih =>
          have h1 := hgs b (by simp)
          have h2 := ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          omega
    exact hSum d.gates hGate
  have hOut := hd.2
  simp only [Description.encode, List.length_append, natCode, List.length_replicate,
    List.length_singleton, List.length_nil, Nat.add_zero]
  nlinarith only [hCodes, hOut]

private def symbolValue {n : ℕ} (x : Bits n) : Bool ⊕ Fin n → Bool := Sum.elim id x

private def symbolicBits {n m : ℕ} (w : List (Bool ⊕ Fin n)) (hw : w.length = m)
    (x : Bits n) (i : Fin m) : Bool :=
  symbolValue x (w[i.val]'(by simpa only [hw] using i.isLt))

private lemma realizes_symbolicBits {n m : ℕ} (w : List (Bool ⊕ Fin n)) (hw : w.length = m) :
    Realizes (symbolicBits w hw) m := by
  have h (i : Fin m) : Realizes (scalar fun x => symbolicBits w hw x i) 1 := by
    cases hi : (w[i.val]'(by simpa only [hw] using i.isLt)) with
    | inl b => simpa [symbolicBits, symbolValue, hi] using realizes_const n b
    | inr j =>
        simpa [symbolicBits, symbolValue, hi] using realizes_mono (realizes_bit j) (by decide : 0 ≤ 1)
  simpa using realizes_vector (symbolicBits w hw) (fun _ => 1) h

private lemma symbolicBits_values {n m : ℕ} (w : List (Bool ⊕ Fin n)) (hw : w.length = m) (x : Bits n) :
    List.ofFn (symbolicBits w hw x) = w.map (symbolValue x) := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi hi'
    simp [symbolicBits]

private def nullDescription : Description := ⟨0,[.const false],0⟩

private lemma nullQuery_decodes {cap : ℕ} (hc : 7 ≤ cap) :
    decodedPadded cap (pad cap (nullDescription.encode [])) = some nullDescription := by
  rw [decodedPadded, unpad_pad (by exact hc : (nullDescription.encode []).length ≤ cap)]
  exact decode_encode (d := nullDescription) (by decide) []

private lemma nullDescription_card : nullDescription.sol.card = 0 := by
  simp [Description.sol, Description.eval, nullDescription, Gate.value]

private def zeroExtend {n : ℕ} (v : ℕ) (x : Bits n) : Bits v :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else false

private lemma zeroExtend_realizes (n v : ℕ) : Realizes (zeroExtend (n := n) v) v := by
  have h (i : Fin v) : Realizes (scalar fun x : Bits n => zeroExtend v x i) 1 := by
    by_cases hi : i.val < n
    · simpa [zeroExtend, hi] using realizes_mono (realizes_bit ⟨i.val,hi⟩) (by decide : 0 ≤ 1)
    · simpa [zeroExtend, hi] using realizes_const n false
  simpa using realizes_vector _ (fun _ => 1) h

private def polynomialBound {X : Type} (base f : X → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ x, f x ≤ c*(base x)^k

private lemma polynomialBound_const {X : Type} (base : X → ℕ) (n : ℕ) :
    polynomialBound base (fun _ => n) := ⟨n,0,fun _ => by simp⟩

private lemma polynomialBound_le {X : Type} {base f g : X → ℕ}
    (hg : polynomialBound base g) (h : ∀ x, f x ≤ g x) : polynomialBound base f := by
  obtain ⟨c,k,hk⟩ := hg
  exact ⟨c,k,fun x => (h x).trans (hk x)⟩

private lemma polynomialBound_base {X : Type} (base : X → ℕ) : polynomialBound base base :=
  ⟨1,1,fun _ => by simp⟩

private lemma polynomialBound_add {X : Type} {base f g : X → ℕ} (hBase : ∀ x, 1 ≤ base x)
    (hf : polynomialBound base f) (hg : polynomialBound base g) :
    polynomialBound base (fun x => f x + g x) := by
  obtain ⟨c,k,hk⟩ := hf
  obtain ⟨d,e,he⟩ := hg
  refine ⟨c+d, k+e, fun x => ?_⟩
  rw [add_mul]
  apply Nat.add_le_add
  · exact (hk x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hBase x) (Nat.le_add_right _ _)))
  · exact (he x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hBase x) (Nat.le_add_left _ _)))

private lemma polynomialBound_mul {X : Type} {base f g : X → ℕ}
    (hf : polynomialBound base f) (hg : polynomialBound base g) :
    polynomialBound base (fun x => f x * g x) := by
  obtain ⟨c,k,hk⟩ := hf
  obtain ⟨d,e,he⟩ := hg
  refine ⟨c*d,k+e, fun x => (Nat.mul_le_mul (hk x) (he x)).trans_eq ?_⟩
  rw [pow_add]
  ac_rfl

private lemma polynomialBound_power {X : Type} {base f : X → ℕ} (hf : polynomialBound base f) (k : ℕ) :
    polynomialBound base (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using polynomialBound_const base 1
  | succ k ih => simpa only [pow_succ] using polynomialBound_mul ih hf


private lemma realizes_all_const {n : ℕ} {α : Type} (S : Finset α) (f : α → Bits n → Bool)
    (k : ℕ) (hf : ∀ a ∈ S, Realizes (scalar (f a)) k) :
    Realizes (scalar fun x => decide (∀ a ∈ S, f a x = true)) (S.card*(k+1)+1) := by
  simpa [Nat.mul_add, Nat.add_assoc] using realizes_all S f (fun _ => k) hf

private lemma realizes_any_const {n : ℕ} {α : Type} (S : Finset α) (f : α → Bits n → Bool)
    (k : ℕ) (hf : ∀ a ∈ S, Realizes (scalar (f a)) k) :
    Realizes (scalar fun x => decide (∃ a ∈ S, f a x = true)) (S.card*(k+1)+1) := by
  simpa [Nat.mul_add, Nat.add_assoc] using realizes_any S f (fun _ => k) hf

private lemma realizes_vec_const {n m : ℕ} (f : Bits n → Bits m) (k : ℕ)
    (hf : ∀ i, Realizes (scalar fun x => f x i) k) : Realizes f (m*k) := by
  simpa using realizes_vector f (fun _ => k) hf

private lemma realizes_precompose_wire {n m p k : ℕ} {f : Bits m → Bits p}
    (hf : Realizes f k) (w : Fin m → Fin n) : Realizes (fun x => f (x ∘ w)) k := by
  have h := realizes_comp (realizes_wire w) hf
  rw [Nat.zero_add] at h
  exact h

private def tapePrefix {s : ℕ} (u : ℕ) (p : List Bool) (x : Bits s) : Bool :=
  decide (p <+: (List.ofFn x).drop u)

private lemma realizes_tapePrefix (s u : ℕ) (p : List Bool) :
    Realizes (scalar (tapePrefix (s := s) u p)) (2*s+1) := by
  by_cases h : u+p.length ≤ s
  · exact realizes_mono (realizes_pattern p h) (by omega)
  · by_cases he : p = []
    · subst p
      exact realizes_congr (realizes_mono (realizes_const s true) (by omega)) (by
        intro x; funext i; simp [tapePrefix, scalar])
    · refine realizes_congr (realizes_mono (realizes_const s false) (by omega)) ?_
      intro x
      have hn : ¬p <+: (List.ofFn x).drop u := by
        intro hp
        have hl := hp.length_le
        simp only [List.length_drop, List.length_ofFn] at hl
        have hp' := List.length_pos_iff.mpr he
        omega
      funext i
      simp [tapePrefix, scalar, hn]

private def readWire {w : ℕ} (x : Bits w) (i : ℕ) : Bool :=
  if hi : i < w then x ⟨i,hi⟩ else false

private lemma readWire_eq {w : ℕ} (x : Bits w) (i : ℕ) :
    readWire x i = (List.ofFn x).getD i false := by
  by_cases h : i < w <;> simp [readWire, h, List.getD_eq_getElem?_getD]

private lemma realizes_readWire (w i : ℕ) :
    Realizes (scalar fun x : Bits w => readWire x i) 1 := by
  by_cases h : i < w
  · simpa only [readWire, dif_pos h] using realizes_mono (realizes_bit ⟨i,h⟩) (by omega)
  · simpa only [readWire, dif_neg h] using realizes_const w false

private lemma realizes_readGateValue (w : ℕ) (g : Gate) :
    Realizes (scalar fun x : Bits w => g.value (List.ofFn x)) 3 := by
  cases g with
  | const b => exact realizes_mono (realizes_const w b) (by omega)
  | neg i =>
    simp only [Gate.value, ← readWire_eq]
    exact realizes_mono (realizes_scalar_not (realizes_readWire w i)) (by omega)
  | conj i j =>
    simp only [Gate.value, ← readWire_eq]
    exact realizes_scalar_and (realizes_readWire w i) (realizes_readWire w j)
  | disj i j =>
    simp only [Gate.value, ← readWire_eq]
    exact realizes_scalar_or (realizes_readWire w i) (realizes_readWire w j)

private abbrev TapeState (s w : ℕ) := (s+(s+1))+w

private def tapeData {s w : ℕ} (x : Bits (TapeState s w)) : Bits s :=
  fun i => x ((i.castAdd (s+1)).castAdd w)

private def tapePointer {s w : ℕ} (x : Bits (TapeState s w)) : Bits (s+1) :=
  fun i => x ((i.natAdd s).castAdd w)

private def tapeValues {s w : ℕ} (x : Bits (TapeState s w)) : Bits w :=
  fun i => x (i.natAdd (s+(s+1)))

private def tapeCandidate {s w : ℕ} (ptr : Fin (s+1)) (p : List Bool)
    (v : Bits w → Bool) (x : Bits (TapeState s w)) : Bool :=
  (tapePointer x ptr && tapePrefix ptr.val p (tapeData x)) && v (tapeValues x)

private lemma realizes_tapeCandidate {s w c : ℕ} (ptr : Fin (s+1)) (p : List Bool)
    (v : Bits w → Bool) (hv : Realizes (scalar v) c) :
    Realizes (scalar (tapeCandidate ptr p v)) (2*s+3+c) := by
  unfold tapeCandidate tapePointer tapeData tapeValues
  have h := realizes_scalar_and
    (realizes_scalar_and (realizes_bit ((ptr.natAdd s).castAdd w))
      (realizes_precompose_wire (realizes_tapePrefix s ptr.val p)
        (fun i => (i.castAdd (s+1)).castAdd w)))
    (realizes_precompose_wire hv (Fin.natAdd (s+(s+1))))
  exact realizes_mono h (by omega)

private def tapeGate {s w : ℕ} (x : Bits (TapeState s w)) : Bool :=
  decide (∃ a : Fin (s+1) × GateIndex s,
    tapeCandidate a.1 (gateCode (selectGate a.2)) (fun q => (selectGate a.2).value (List.ofFn q)) x = true)

private def tapeGateCost (s : ℕ) := (s+1)*Fintype.card (GateIndex s)*(2*s+7)+1

private lemma realizes_tapeGate (s w : ℕ) :
    Realizes (scalar (@tapeGate s w)) (tapeGateCost s) := by
  have h := realizes_any_const (Finset.univ : Finset (Fin (s+1) × GateIndex s))
    (fun a => tapeCandidate a.1 (gateCode (selectGate a.2))
      (fun q : Bits w => (selectGate a.2).value (List.ofFn q))) (2*s+3+3)
    (fun a _ => realizes_tapeCandidate a.1 _ _ (realizes_readGateValue w (selectGate a.2)))
  apply realizes_congr (by simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    tapeGateCost, show 2*s+3+3+1 = 2*s+7 by omega] using h)
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [scalar, tapeGate, decide_eq_true_eq, Finset.mem_univ, true_and]

private lemma tapeGate_correct {s w : ℕ} (x : Bits (TapeState s w))
    (ptr : Fin (s+1)) (g : Gate) (tail : List Bool)
    (hptr : ∀ i, tapePointer x i = true ↔ i = ptr)
    (hg : readGate ((List.ofFn (tapeData x)).drop ptr.val) = some (g,tail)) :
    tapeGate x = g.value (List.ofFn (tapeValues x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tapeGate, decide_eq_true_eq, tapeCandidate, Bool.and_eq_true, hptr, tapePrefix]
  constructor
  · rintro ⟨⟨i,a⟩, ⟨rfl, h⟩, hv⟩
    obtain ⟨rest,hr⟩ := h
    rw [← hr, readGate_code] at hg
    have he := (Prod.mk.inj (Option.some.inj hg)).1
    simpa only [he] using hv
  · intro hv
    have hParse := readGate_sound hg
    have hLen : (gateCode g).length ≤ s := by
      have h := congrArg List.length hParse
      simp only [List.length_drop, List.length_ofFn, List.length_append] at h
      omega
    obtain ⟨a,ha⟩ := gateIndex_of_length hLen
    exact ⟨(ptr,a), ⟨rfl, by rw [ha]; exact ⟨tail,hParse.symm⟩⟩, by simpa only [ha] using hv⟩

private def evalState {s n : ℕ} (start : Fin (s+1)) : ℕ → Bits (s+n) → Bits (n+s)
  | 0 => fun x i => if hi : i.val < n then x (Fin.natAdd s ⟨i.val,hi⟩) else false
  | k+1 => fun x i =>
    let data : Bits s := x ∘ Fin.castAdd n
    let old := evalState start k x
    if i.val = n+k then tapeGate (Fin.addCases (Fin.addCases data (gatePointers n start k data)) old)
    else old i

private def pointerStepCost (s : ℕ) : ℕ := (s+1)*((s+1)*(Fintype.card (GateIndex s)*(2*s+2)+3)+1)

private def stateCost (s n k : ℕ) : ℕ :=
  n+s+k*((s+1)+ k*pointerStepCost s+(n+s)*(tapeGateCost s+1))

private lemma realizes_evalState {s n : ℕ} (start : Fin (s+1)) (k : ℕ) :
    Realizes (evalState (n := n) start k) (stateCost s n k) := by
  induction k with
  | zero =>
    simp only [stateCost, Nat.zero_mul, Nat.add_zero]
    convert realizes_vec_const (evalState (n := n) start 0) 1 (fun i => ?_) using 1
    · omega
    · unfold evalState
      split
      · exact realizes_mono (realizes_bit _) (by omega)
      · exact realizes_const _ false
  | succ k ih =>
    have hp := realizes_precompose_wire (realizes_gatePointers n start k) (Fin.castAdd n)
    have hi := realizes_join (realizes_join (realizes_wire (Fin.castAdd n)) hp) ih
    have hs : Realizes (fun (x : Bits (TapeState s (n+s))) (i : Fin (n+s)) =>
        if i.val = n+k then tapeGate x else tapeValues x i) ((n+s)*(tapeGateCost s+1)) := by
      apply realizes_vec_const
      intro i
      split
      · exact realizes_mono (realizes_tapeGate s (n+s)) (by omega)
      · exact realizes_mono (realizes_bit _) (by omega)
    have h := realizes_comp hi hs
    apply realizes_mono (show Realizes (evalState (n := n) start (k+1)) _ from by
      apply realizes_congr h
      intro x
      funext i
      simp [Function.comp_def, evalState, tapeValues])
    simp only [pointerStepCost, stateCost, Nat.zero_add]
    ring_nf
    omega

private lemma tapeData_join {s w : ℕ} (x : Bits s) (p : Bits (s+1)) (v : Bits w) :
    tapeData (Fin.addCases (Fin.addCases x p) v) = x := by
  funext i
  simp [tapeData]

private lemma tapePointer_join {s w : ℕ} (x : Bits s) (p : Bits (s+1)) (v : Bits w) :
    tapePointer (Fin.addCases (Fin.addCases x p) v) = p := by
  funext i
  simp [tapePointer]

private lemma tapeValues_join {s w : ℕ} (x : Bits s) (p : Bits (s+1)) (v : Bits w) :
    tapeValues (Fin.addCases (Fin.addCases x p) v) = v := by
  funext i
  simp [tapeValues]

private lemma unique_gatePointer {s n k : ℕ} (x : Bits s) (start mid : Fin (s+1)) (gs : List Gate)
    (hgs : readGates k ((List.ofFn x).drop start.val) = some (gs,(List.ofFn x).drop mid.val))
    (hv : validGateList n gs) (i : Fin (s+1)) : gatePointers n start k x i = true ↔ i = mid := by
  constructor
  · intro h
    obtain ⟨hs, hp, _⟩ := (gatePointers_correct n start i k x).mp h
    rw [hgs] at hp
    have h := congrArg List.length ((Prod.mk.inj (Option.some.inj hp)).2)
    simp only [List.length_drop, List.length_ofFn] at h
    apply Fin.ext
    have hi := i.isLt
    have hm := mid.isLt
    omega
  · intro hi
    subst i
    exact (gatePointers_correct n start mid k x).mpr ⟨gs,hgs,hv⟩

private lemma evalState_correct {s n k : ℕ} (x : Bits (s+n)) (start finish : Fin (s+1))
    (gs : List Gate) (hgs : readGates k ((List.ofFn (x ∘ Fin.castAdd n)).drop start.val) =
      some (gs,(List.ofFn (x ∘ Fin.castAdd n)).drop finish.val))
    (hv : validGateList n gs) (i : Fin (n+s)) :
    evalState start k x i = (runGates gs (List.ofFn (x ∘ Fin.natAdd s))).getD i.val false := by
  let data : Bits s := x ∘ Fin.castAdd n
  let a := List.ofFn (x ∘ Fin.natAdd s)
  change evalState start k x i = (runGates gs a).getD i.val false
  change readGates k ((List.ofFn data).drop start.val) =
      some (gs,(List.ofFn data).drop finish.val) at hgs
  induction k generalizing finish gs i with
  | zero =>
    have hnil : gs = [] := by
      have hh := Prod.mk.inj (Option.some.inj hgs)
      exact hh.1.symm
    subst gs
    change (if hi : i.val < n then x (Fin.natAdd s ⟨i.val,hi⟩) else false) = a.getD i.val false
    rw [← readWire_eq]
    rfl
  | succ k ih =>
    rw [readGates_snoc] at hgs
    cases hk : readGates k ((List.ofFn data).drop start.val) with
    | none => simp [hk] at hgs
    | some pair =>
      obtain ⟨pre,rest⟩ := pair
      cases hg : readGate rest with
      | none => simp [hk, hg] at hgs
      | some pair =>
        obtain ⟨g,tail⟩ := pair
        have hall : pre ++ [g] = gs := (Prod.mk.inj (Option.some.inj (show
          some (pre ++ [g],tail) = some (gs,(List.ofFn data).drop finish.val) from by
            simpa [hk,hg] using hgs))).1
        subst gs
        obtain ⟨hLen,hRest⟩ := readGates_sound hk
        let mid : Fin (s+1) := ⟨start.val+(pre.flatMap gateCode).length, by
          have hh := congrArg List.length hRest
          simp only [List.length_ofFn, List.length_drop, List.length_append] at hh
          have hs := start.isLt
          omega⟩
        have hmid : (List.ofFn data).drop mid.val = rest := by
          dsimp only [mid]
          rw [← List.drop_drop, hRest, List.drop_left]
        obtain ⟨hp,hgValid⟩ := (validGateList_snoc pre g).mp hv
        have hp' : readGates k ((List.ofFn data).drop start.val) =
            some (pre,(List.ofFn data).drop mid.val) := by simpa only [hmid] using hk
        have ih' (j : Fin (n+s)) := ih mid pre hp j hp'
        let old := evalState start k x
        have hRunLen : (runGates pre a).length = n+k := by
          rw [runGates_length, hLen]
          simp [a]
        have hgValue : g.value (List.ofFn old) = g.value (runGates pre a) := by
          have hr : rewireGate id g = g := by cases g <;> rfl
          conv_lhs => rw [← hr]
          apply rewireGate_value
          intro j hj
          have hj' : j < n+s := by
            have hc := ref_le_gateCode_length g hj
            have hRead := congrArg List.length (readGate_sound hg)
            rw [← hmid, List.length_drop, List.length_ofFn, List.length_append] at hRead
            have hmidlt := mid.isLt
            have hcode : j < (gateCode g).length := by
              cases g <;> simp [gateCode, Gate.refs, natCode] at hj ⊢ <;> omega
            omega
          change (List.ofFn old).getD j false = _
          rw [← readWire_eq, readWire, dif_pos hj']
          exact ih' ⟨j,hj'⟩
        rw [show runGates (pre ++ [g]) a = runGates pre a ++ [g.value (runGates pre a)] by
          simp [runGates, List.foldl_append]]
        change (if i.val = n+k then tapeGate (Fin.addCases (Fin.addCases data
          (gatePointers n start k data)) old) else old i) = _
        by_cases hi : i.val = n+k
        · rw [if_pos hi, tapeGate_correct _ mid g tail ?_ ?_, tapeValues_join, hgValue, hi,
            List.getD_append_right _ _ _ _ hRunLen.le, hRunLen, Nat.sub_self]
          · rfl
          · rw [tapePointer_join]
            exact unique_gatePointer data start mid pre hp' hp
          · rw [tapeData_join, hmid]
            exact hg
        · rw [if_neg hi]
          change evalState start k x i = _
          rw [ih' i]
          by_cases hlt : i.val < n+k
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show
              i.val < (runGates pre a).length by omega)]
          · rw [List.getD_append_right _ _ _ _ (by omega), hRunLen]
            simp [List.getD_eq_getElem?_getD, show ¬i.val < (runGates pre a).length by omega,
              show i.val-(n+k) ≠ 0 by omega]

private def tapeOutput {s w : ℕ} (x : Bits (TapeState s w)) : Bool :=
  decide (∃ a : Fin (s+1) × Fin (s+1),
    tapeCandidate a.1 (natCode a.2.val) (fun q => readWire q a.2.val) x = true)

private def tapeOutputCost (s : ℕ) := (s+1)*(s+1)*(2*s+5)+1

private lemma realizes_tapeOutput (s w : ℕ) :
    Realizes (scalar (@tapeOutput s w)) (tapeOutputCost s) := by
  have h := realizes_any_const (Finset.univ : Finset (Fin (s+1) × Fin (s+1)))
    (fun a => tapeCandidate a.1 (natCode a.2.val) (fun q : Bits w => readWire q a.2.val))
    (2*s+3+1) (fun a _ => realizes_tapeCandidate a.1 _ _ (realizes_readWire w a.2.val))
  apply realizes_congr (by simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    tapeOutputCost, show 2*s+3+1+1 = 2*s+5 by omega] using h)
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [scalar, tapeOutput, decide_eq_true_eq, Finset.mem_univ, true_and]

private lemma tapeOutput_correct {s w : ℕ} (x : Bits (TapeState s w))
    (ptr : Fin (s+1)) (o : ℕ) (tail : List Bool)
    (hptr : ∀ i, tapePointer x i = true ↔ i = ptr)
    (hg : readNat ((List.ofFn (tapeData x)).drop ptr.val) = some (o,tail)) :
    tapeOutput x = readWire (tapeValues x) o := by
  apply Bool.eq_iff_iff.mpr
  simp only [tapeOutput, decide_eq_true_eq, tapeCandidate, Bool.and_eq_true, hptr, tapePrefix]
  constructor
  · rintro ⟨⟨i,a⟩, ⟨rfl, h⟩, hv⟩
    obtain ⟨rest,hr⟩ := h
    rw [← hr, readNat_code] at hg
    have he := (Prod.mk.inj (Option.some.inj hg)).1
    change (a : ℕ) = o at he
    rwa [he] at hv
  · intro hv
    have hParse := readNat_sound hg
    have hLen : o < s+1 := by
      have h := congrArg List.length hParse
      simp only [List.length_drop, List.length_ofFn, List.length_append, natCode,
        List.length_replicate, List.length_singleton] at h
      omega
    exact ⟨(ptr,⟨o,hLen⟩), ⟨rfl, ⟨tail,hParse.symm⟩⟩, hv⟩

private def evalKnown {s n : ℕ} (start : Fin (s+1)) (k : ℕ) (x : Bits (s+n)) : Bool :=
  let data := x ∘ Fin.castAdd n
  tapeOutput (Fin.addCases (Fin.addCases data (gatePointers n start k data)) (evalState start k x))

private def knownCost (s n k : ℕ) := s+1+k*pointerStepCost s+stateCost s n k+tapeOutputCost s

private lemma realizes_evalKnown {s n : ℕ} (start : Fin (s+1)) (k : ℕ) :
    Realizes (scalar (evalKnown (n := n) start k)) (knownCost s n k) := by
  have hp := realizes_precompose_wire (realizes_gatePointers n start k) (Fin.castAdd n)
  have h := realizes_comp (realizes_join (realizes_join (realizes_wire (Fin.castAdd n)) hp)
    (realizes_evalState start k)) (realizes_tapeOutput s (n+s))
  have he : Realizes (scalar (evalKnown (n := n) start k)) _ := h
  simpa only [knownCost, pointerStepCost, Nat.zero_add] using he

private lemma evalKnown_correct {s n k : ℕ} (x : Bits (s+n)) (start finish : Fin (s+1))
    (d : Description) (hd : d.inputs = n) (hv : d.Valid)
    (hgs : readGates k ((List.ofFn (x ∘ Fin.castAdd n)).drop start.val) =
      some (d.gates,(List.ofFn (x ∘ Fin.castAdd n)).drop finish.val))
    (tail : List Bool) (ho : readNat ((List.ofFn (x ∘ Fin.castAdd n)).drop finish.val) = some (d.output,tail)) :
    evalKnown start k x = d.eval (fun i => x (Fin.natAdd s (i.cast hd))) := by
  subst n
  let y := x ∘ Fin.castAdd d.inputs
  unfold evalKnown
  rw [tapeOutput_correct _ finish _ tail ?_ ?_, tapeValues_join]
  · have hOutLen := congrArg List.length (readNat_sound ho)
    simp only [List.length_append, natCode, List.length_replicate, List.length_singleton,
      List.length_ofFn, List.length_drop] at hOutLen
    have hOut : d.output < d.inputs+s := by omega
    rw [readWire, dif_pos hOut, evalState_correct x start finish _ hgs hv.1]
    rfl
  · rw [tapePointer_join]
    exact unique_gatePointer y start finish _ hgs hv.1
  · rw [tapeData_join]
    exact ho

private def decodeHead (n k : ℕ) : List Bool := natCode n ++ natCode k

private lemma decodeHead_length (n k : ℕ) : (decodeHead n k).length = n+k+2 := by
  simp [decodeHead, natCode]
  omega

private def evalBranch (s n k : ℕ) (x : Bits (s+n)) : Bool :=
  if hk : n+k+2 ≤ s then
    tapePrefix 0 (decodeHead n k) (x ∘ Fin.castAdd n) && evalKnown ⟨n+k+2, by omega⟩ k x
  else false

private lemma stateCost_mono_count (s n : ℕ) {k j : ℕ} (h : k ≤ j) :
    stateCost s n k ≤ stateCost s n j := by
  unfold stateCost
  gcongr

private lemma knownCost_mono_count (s n : ℕ) {k j : ℕ} (h : k ≤ j) :
    knownCost s n k ≤ knownCost s n j := by
  unfold knownCost
  gcongr
  exact stateCost_mono_count s n h

private lemma realizes_evalBranch (s n k : ℕ) (hk : k ≤ s) :
    Realizes (scalar (evalBranch s n k)) (2*s+2+knownCost s n s) := by
  unfold evalBranch
  split
  · have h := realizes_scalar_and
      (realizes_precompose_wire (realizes_tapePrefix s 0 (decodeHead n k)) (Fin.castAdd n))
      (realizes_mono (realizes_evalKnown (n := n) ⟨n+k+2,by omega⟩ k) (knownCost_mono_count s n hk))
    apply realizes_mono h
    omega
  · exact realizes_mono (realizes_const _ false) (by omega)

private def evalFixed (s n : ℕ) (x : Bits (s+n)) : Bool :=
  decide (∃ k : Fin (s+1), evalBranch s n k.val x = true)

private def fixedCost (s n : ℕ) := (s+1)*(2*s+3+knownCost s n s)+1

private lemma realizes_evalFixed (s n : ℕ) : Realizes (scalar (evalFixed s n)) (fixedCost s n) := by
  have h := realizes_any_const (Finset.univ : Finset (Fin (s+1)))
    (fun k => evalBranch s n k.val) (2*s+2+knownCost s n s)
    (fun k _ => realizes_evalBranch s n k.val (by have := k.isLt; omega))
  have hArith : 2*s+2+knownCost s n s+1 = 2*s+3+knownCost s n s := by omega
  apply realizes_congr (by simpa only [Finset.card_univ, Fintype.card_fin, fixedCost, hArith] using h)
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [scalar, evalFixed]

private lemma decodeHead_injective_count {n k k' : ℕ} {xs : List Bool}
    (hk : decodeHead n k <+: xs) (hk' : decodeHead n k' <+: xs) : k = k' := by
  obtain ⟨tail,h⟩ := hk
  obtain ⟨tail',h'⟩ := hk'
  have he : natCode k ++ tail = natCode k' ++ tail' := by
    apply List.append_cancel_left (as := natCode n)
    simpa only [decodeHead, List.append_assoc] using h.trans h'.symm
  have hh := congrArg readNat he
  rw [readNat_code, readNat_code] at hh
  exact (Prod.mk.inj (Option.some.inj hh)).1

private lemma evalFixed_correct {s n : ℕ} (x : Bits (s+n)) (d : Description)
    (hd : d.inputs = n) (hdec : decode (List.ofFn (x ∘ Fin.castAdd n)) = some d) :
    evalFixed s n x = d.eval (fun i => x (Fin.natAdd s (i.cast hd))) := by
  let data : Bits s := x ∘ Fin.castAdd n
  obtain ⟨hdValid,rest,hRest⟩ := decode_sound hdec
  change List.ofFn data = d.encode rest at hRest
  have hList : List.ofFn data = decodeHead n d.gates.length ++ d.gates.flatMap gateCode ++
      natCode d.output ++ rest := by
    simpa only [Description.encode, decodeHead, hd, List.append_assoc] using hRest
  have hEnd : n+d.gates.length+2+(d.gates.flatMap gateCode).length ≤ s := by
    have h := congrArg List.length hList
    simp only [List.length_ofFn, List.length_append, decodeHead_length] at h
    omega
  let start : Fin (s+1) := ⟨n+d.gates.length+2,by omega⟩
  let finish : Fin (s+1) := ⟨start.val+(d.gates.flatMap gateCode).length,by
    dsimp only [start]; omega⟩
  have hp : decodeHead n d.gates.length <+: List.ofFn data := by
    refine ⟨d.gates.flatMap gateCode ++ (natCode d.output ++ rest), ?_⟩
    simpa only [List.append_assoc] using hList.symm
  have hStart : (List.ofFn data).drop start.val = d.gates.flatMap gateCode ++ natCode d.output ++ rest := by
    rw [hList]
    simp only [start, ← decodeHead_length n d.gates.length, List.append_assoc, List.drop_left]
  have hFinish : (List.ofFn data).drop finish.val = natCode d.output ++ rest := by
    dsimp only [finish]
    rw [← List.drop_drop, hStart, List.append_assoc, List.drop_left]
  have hRun : evalKnown start d.gates.length x = d.eval (fun i => x (Fin.natAdd s (i.cast hd))) := by
    refine evalKnown_correct x start finish d hd hdValid ?_ rest ?_
    · change readGates _ ((List.ofFn data).drop start.val) = _
      rw [hStart, hFinish, List.append_assoc, readGates_code]
    · change readNat ((List.ofFn data).drop finish.val) = _
      rw [hFinish, readNat_code]
  have hBranch : evalBranch s n d.gates.length x = d.eval (fun i => x (Fin.natAdd s (i.cast hd))) := by
    unfold evalBranch
    rw [dif_pos (by omega)]
    change (tapePrefix 0 (decodeHead n d.gates.length) data && evalKnown start d.gates.length x) = _
    simp [tapePrefix, hp, hRun]
  apply Bool.eq_iff_iff.mpr
  simp only [evalFixed, decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk⟩
    have hhead : decodeHead n k.val <+: List.ofFn data := by
      unfold evalBranch at hk
      split at hk
      · simp only [Bool.and_eq_true] at hk
        simpa [tapePrefix] using hk.1
      · simp at hk
    rwa [decodeHead_injective_count hhead hp, hBranch] at hk
  · intro h
    exact ⟨⟨d.gates.length,by omega⟩,hBranch.trans h⟩

/-- Move the program inputs after the live inputs, leaving all old gate wires fixed. -/
private def stampWire (s n j : ℕ) : ℕ := if j < s then n+j else if j < s+n then j-s else j

private lemma stampWire_lt {s n k j : ℕ} (h : j < s+n+k) : stampWire s n j < s+n+k := by
  unfold stampWire
  split <;> (try split) <;> omega

private def stamp {s n m : ℕ} (C : Circuit (s+n) m) (b : Bits s) : Circuit n m where
  gates := (List.ofFn b).map Gate.const ++ C.gates.map (rewireGate (stampWire s n))
  valid := by
    intro i g hg j hj
    by_cases h : i < s
    · obtain ⟨x,hx⟩ := List.getElem?_eq_some_iff.mp hg
      rw [List.getElem?_append_left (by simpa using h), List.getElem?_map] at hg
      obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hg
      simp [Gate.refs] at hj
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_map,
        List.length_ofFn, List.getElem?_map] at hg
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [rewireGate_refs, List.mem_map] at hj
      obtain ⟨j',hj',rfl⟩ := hj
      have ht := stampWire_lt (C.valid (i-s) a ha j' hj')
      omega
  outputs i := stampWire s n (C.outputs i)
  outputs_valid i := by
    have h := stampWire_lt (C.outputs_valid i)
    simp only [List.length_append, List.length_map, List.length_ofFn]
    omega

private lemma stamp_size {s n m : ℕ} (C : Circuit (s+n) m) (b : Bits s) :
    (stamp C b).size = s+C.size := by simp [stamp, Circuit.size]

private lemma runGates_const (bs a : List Bool) : runGates (bs.map Gate.const) a = a ++ bs := by
  induction bs generalizing a with
  | nil => simp [runGates]
  | cons b bs ih =>
    change runGates (bs.map Gate.const) (a ++ [b]) = _
    rw [ih, List.append_assoc]
    rfl

private lemma stamp_eval {s n m : ℕ} (C : Circuit (s+n) m) (b : Bits s) (x : Bits n) :
    (stamp C b).eval x = C.eval (Fin.addCases b x) := by
  funext i
  let inserted := List.ofFn x ++ List.ofFn b
  let old := List.ofFn (Fin.addCases b x)
  change (runGates ((List.ofFn b).map Gate.const ++ C.gates.map (rewireGate (stampWire s n)))
      (List.ofFn x)).getD (stampWire s n (C.outputs i)) false =
    (runGates C.gates old).getD (C.outputs i) false
  have happ (a gs hs : _) : runGates (gs ++ hs) a = runGates hs (runGates gs a) := by
    simp [runGates, List.foldl_append]
  rw [happ, runGates_const]
  change (runGates _ inserted).getD _ false = _
  have hlen1 : old.length = s+n := List.length_ofFn
  have hlen2 : inserted.length = n+s := by simp [inserted]
  apply runGates_rewire C.gates (stampWire s n) old inserted
  · simpa only [hlen1] using C.valid
  · intro j hj
    rw [hlen1] at hj
    rw [hlen2]
    unfold stampWire
    split <;> omega
  · intro k
    simp only [hlen1, hlen2, stampWire]
    split <;> (try split) <;> omega
  · intro j hj
    rw [hlen1] at hj
    have hold : old = List.ofFn b ++ List.ofFn x := by
      dsimp only [old]
      exact List.ofFn_fin_append b x
    change inserted.getD _ false = _
    rw [hold]
    dsimp only [inserted]
    by_cases hs : j < s
    · have hWire : stampWire s n j = n+j := by simp [stampWire, hs]
      rw [hWire, List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa)]
      simp
    · have hWire : stampWire s n j = j-s := by simp [stampWire, hs, hj]
      rw [hWire, List.getD_append _ _ _ _ (by simp; omega),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hs), List.length_ofFn]
  · simpa only [hlen1] using C.outputs_valid i

private def stampHead {s n : ℕ} (C : Circuit (s+n) 1) : List Bool :=
  natCode n ++ natCode (s+C.size)

private def stampTail {s n : ℕ} (C : Circuit (s+n) 1) : List Bool :=
  (C.gates.map (rewireGate (stampWire s n))).flatMap gateCode ++ natCode (stampWire s n (C.outputs 0))

private def stampDataLen {s n : ℕ} (C : Circuit (s+n) 1) : ℕ :=
  (stampHead C).length+3*s+(stampTail C).length

private lemma stamp_encode {s n : ℕ} (C : Circuit (s+n) 1) (b : Bits s) :
    (exportDescription (stamp C b)).encode [] =
       stampHead C ++ (List.ofFn b).flatMap (fun b => [false,false,b]) ++ stampTail C := by
  have h (u : Bool) : gateCode (Gate.const u) = [false,false,u] := by cases u <;> rfl
  simp only [Description.encode, exportDescription, stamp, stampHead, stampTail, Circuit.size,
    List.flatMap_append, List.flatMap_map, List.length_append, List.length_map, List.length_ofFn,
    List.append_nil, List.append_assoc, h]

private lemma flatMap_three_length {α β : Type} (a b : β) (f : α → β) (l : List α) :
    (l.flatMap (fun x => [a,b,f x])).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private lemma stamp_encode_length {s n : ℕ} (C : Circuit (s+n) 1) (b : Bits s) :
    ((exportDescription (stamp C b)).encode []).length = stampDataLen C := by
  rw [stamp_encode]
  simp only [stampDataLen,List.length_append,flatMap_three_length,List.length_ofFn]

private lemma stampDataLen_le {s n : ℕ} (C : Circuit (s+n) 1) :
    stampDataLen C ≤ (s+C.size+1)*(2*(n+(s+C.size))+6) := by
  let b : Bits s := fun _ => false
  rw [← stamp_encode_length C b, ← stamp_size C b]
  exact encode_length_le _ (exportDescription_valid _)

private lemma word_ofFn {s : ℕ} (x : Bits s) : word (List.ofFn x) s = x := by
  funext i
  exact ofFn_getD x i

private def stampEncoding {s n : ℕ} (C : Circuit (s+n) 1) (b : Bits s) : Bits (stampDataLen C) :=
  word ((exportDescription (stamp C b)).encode []) (stampDataLen C)

private lemma realizes_stampEncoding {s n : ℕ} (C : Circuit (s+n) 1) :
    Realizes (stampEncoding C) (stampDataLen C) := by
  let symbols : List (Bool ⊕ Fin s) := (stampHead C).map Sum.inl ++
    (List.finRange s).flatMap (fun i => [.inl false,.inl false,.inr i]) ++ (stampTail C).map Sum.inl
  have hlen : symbols.length = stampDataLen C := by
    dsimp only [symbols, stampDataLen]
    rw [List.length_append, List.length_append, List.length_map, List.length_map, flatMap_three_length]
    simp
  apply realizes_congr (realizes_symbolicBits symbols hlen)
  intro x
  rw [← word_ofFn (symbolicBits symbols hlen x), symbolicBits_values, stampEncoding, stamp_encode]
  congr 1
  simp only [symbols, List.map_append, List.map_map, List.map_flatMap, Function.comp_def, symbolValue,
    Sum.elim_inl, Sum.elim_inr, List.map_id_fun, List.map_cons, List.map_nil]
  simp only [id_eq, List.ofFn_eq_map (f := x), List.flatMap_map]

private lemma stampEncoding_ofFn {s n : ℕ} (C : Circuit (s+n) 1) (b : Bits s) :
    List.ofFn (stampEncoding C b) = (exportDescription (stamp C b)).encode [] :=
  ofFn_word_of_length _ (stamp_encode_length C b)

private lemma realizes_padOfFn {b s : ℕ} (hs : s ≤ b) :
    Realizes (fun x : Bits s => pad b (List.ofFn x)) (paddedWidth b) := by
  let header := List.replicate s true ++ List.replicate (b+1-s) false
  let tail := List.replicate (b-s) false
  let w : List (Bool ⊕ Fin s) := header.map Sum.inl ++ (List.finRange s).map Sum.inr ++ tail.map Sum.inl
  have hlen : w.length = paddedWidth b := by
    simp [w, header, tail, paddedWidth]
    omega
  apply realizes_congr (realizes_symbolicBits w hlen)
  intro x
  rw [← word_ofFn (symbolicBits w hlen x), symbolicBits_values]
  unfold pad
  congr 1
  simp [w, header, tail, List.ofFn_eq_map (f := x), symbolValue, List.append_assoc, Function.comp_def]

private lemma realizes_stampPadded {s n b : ℕ} (C : Circuit (s+n) 1) (hb : stampDataLen C ≤ b) :
    Realizes (fun x => pad b ((exportDescription (stamp C x)).encode [])) (stampDataLen C+paddedWidth b) := by
  apply realizes_congr (realizes_comp (realizes_stampEncoding C) (realizes_padOfFn hb))
  intro x
  simp only [Function.comp_apply, stampEncoding_ofFn]

private def pickPoint {v t : ℕ} (p q : Fin t → Bits v) (u : Bits t) : Bits (t*v) :=
  fun i => let ij := finProdFinEquiv.symm i
           if u ij.1 then q ij.1 ij.2 else p ij.1 ij.2

private def pickedRegion {v t : ℕ} (p q : Fin t → Bits v) (x : Bits (t*v)) : Prop :=
  ∀ i : Fin t, let block := fun j : Fin v => x (finProdFinEquiv (i,j))
               block = p i ∨ block = q i

private def legalPick {v t : ℕ} (p q : Fin t → Bits v) (u : Bits t) : Prop :=
  ∀ i : Fin t, p i = q i → u i = false

private instance {v t : ℕ} (p q : Fin t → Bits v) (u : Bits t) : Decidable (legalPick p q u) :=
  inferInstanceAs (Decidable (∀ i : Fin t, p i = q i → u i = false))

private lemma pickedRegion_image {v t : ℕ} (p q : Fin t → Bits v) (x : Bits (t*v)) :
    pickedRegion p q x ↔ ∃ u, legalPick p q u ∧ pickPoint p q u = x := by
  constructor
  · intro h
    classical
    let u : Bits t := fun i => decide ((fun j : Fin v => x (finProdFinEquiv (i,j))) ≠ p i)
    have hzero (i : Fin t) (he : p i = q i) : (fun j : Fin v => x (finProdFinEquiv (i,j))) = p i :=
      (h i).elim id (fun hh => hh.trans he.symm)
    refine ⟨u, fun i he => by simp [u,hzero i he], ?_⟩
    funext ij
    obtain ⟨⟨i,j⟩,heq⟩ := finProdFinEquiv.surjective ij
    rw [← heq]
    simp only [pickPoint, Equiv.symm_apply_apply]
    by_cases he : (fun j : Fin v => x (finProdFinEquiv (i,j))) = p i
    · have hget := congrFun he j
      simp [u,he,hget]
    · have hh := (h i).resolve_left he
      have hget := congrFun hh j
      simp [u,he,hget]
  · rintro ⟨u,_,rfl⟩ i
    cases h : u i <;> simp [pickPoint, h]

private lemma pickPoint_injOn {v t : ℕ} (p q : Fin t → Bits v) :
    Set.InjOn (pickPoint p q) {u | legalPick p q u} := by
  intro u hu w hw h
  funext i
  have hblock := congrArg (fun (x : Bits (t*v)) (j : Fin v) => x (finProdFinEquiv (i,j))) h
  cases hU : u i <;> cases hW : w i <;> try rfl
  · have he : p i = q i := by simpa [pickPoint,hU,hW] using hblock
    have hf := hw i he
    simp [hW] at hf
  · have he : q i = p i := by simpa [pickPoint,hU,hW] using hblock
    have hf := hu i he.symm
    simp [hU] at hf

private lemma realizes_pickPoint {v t : ℕ} (p q : Fin t → Bits v) :
    Realizes (pickPoint p q) (t*v) := by
  convert realizes_vec_const (pickPoint p q) 1 (fun i => ?_) using 1
  · simp
  · let ij := (finProdFinEquiv : Fin t × Fin v ≃ Fin (t*v)).symm i
    cases hp : p ij.1 ij.2 <;> cases hq : q ij.1 ij.2
    · change Realizes (scalar fun u : Bits t => if u ij.1 then q ij.1 ij.2 else p ij.1 ij.2) 1
      simpa only [hp,hq,ite_self] using realizes_const t false
    · have h : (fun u : Bits t => pickPoint p q u i) = fun u => u ij.1 := by
        funext u
        change (if u ij.1 then q ij.1 ij.2 else p ij.1 ij.2) = _
        rw [hp,hq]
        cases u ij.1 <;> rfl
      rw [h]
      exact realizes_mono (realizes_bit ij.1) (by omega)
    · have h : (fun u : Bits t => pickPoint p q u i) = fun u => !u ij.1 := by
        funext u
        change (if u ij.1 then q ij.1 ij.2 else p ij.1 ij.2) = _
        rw [hp,hq]
        cases u ij.1 <;> rfl
      rw [h]
      exact realizes_scalar_not (realizes_bit ij.1)
    · change Realizes (scalar fun u : Bits t => if u ij.1 then q ij.1 ij.2 else p ij.1 ij.2) 1
      simpa only [hp,hq,ite_self] using realizes_const t true

private lemma realizes_legalPick {v t : ℕ} (p q : Fin t → Bits v) :
    Realizes (scalar fun u => decide (legalPick p q u)) (2*t+1) := by
  classical
  let duplicate := (Finset.univ : Finset (Fin t)).filter fun i => p i = q i
  have h := realizes_all_const duplicate (fun i (u : Bits t) => u i == false) 1
    (fun i _ => realizes_literal i false)
  have hCard : duplicate.card ≤ t := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin t)) _
  apply realizes_congr (realizes_mono h (by omega))
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [scalar, decide_eq_true_eq]
  simp [duplicate, legalPick]

private def coordinateCheck {t : ℕ} (idx : Option (Fin t × Bool)) (u : Bits t) : Bool :=
  match idx with
  | none => true
  | some (i,b) => u i == b

private lemma realizes_coordinateCheck {t : ℕ} (idx : Option (Fin t × Bool)) :
    Realizes (scalar (coordinateCheck idx)) 1 := by
  cases idx with
  | none => exact realizes_const t true
  | some pr => exact realizes_literal pr.1 pr.2

private def regionPredicate (s : ℕ) {v t : ℕ} (p q : Fin t → Bits v) (idx : Option (Fin t × Bool))
    (x : Bits (s+t)) : Bool :=
  let u := x ∘ Fin.natAdd s
  (evalFixed s (t*v) (Fin.addCases (x ∘ Fin.castAdd t) (pickPoint p q u)) && decide (legalPick p q u)) &&
    coordinateCheck idx u

private def regionCost (s v t : ℕ) := t*v+fixedCost s (t*v)+2*t+4

private lemma realizes_regionPredicate (s : ℕ) {v t : ℕ} (p q : Fin t → Bits v)
    (idx : Option (Fin t × Bool)) : Realizes (scalar (regionPredicate s p q idx)) (regionCost s v t) := by
  have hPoint := realizes_precompose_wire (realizes_pickPoint p q) (Fin.natAdd s)
  have hEval := realizes_comp (realizes_join (realizes_wire (Fin.castAdd t)) hPoint) (realizes_evalFixed s (t*v))
  have hLegal := realizes_precompose_wire (realizes_legalPick p q) (Fin.natAdd s)
  have hCoord := realizes_precompose_wire (realizes_coordinateCheck idx) (Fin.natAdd s)
  have h := realizes_scalar_and (realizes_scalar_and hEval hLegal) hCoord
  have he : Realizes (scalar (regionPredicate s p q idx)) _ := h
  refine realizes_mono he ?_
  unfold regionCost
  omega

private lemma regionPredicate_correct {s v t : ℕ} (p q : Fin t → Bits v) (b : Bits s) (u : Bits t)
    (idx : Option (Fin t × Bool)) (D : Description) (hD : decode (List.ofFn b) = some D)
    (hn : D.inputs = t*v) :
    regionPredicate s p q idx (Fin.addCases b u) = true ↔
      (D.eval (fun i => pickPoint p q u (i.cast hn)) = true ∧ legalPick p q u) ∧ coordinateCheck idx u = true := by
  have hLeft : Fin.addCases b u ∘ Fin.castAdd t = b := by
    funext i
    simp
  have hRight : Fin.addCases b u ∘ Fin.natAdd s = u := by
    funext i
    simp
  have hEval := evalFixed_correct (Fin.addCases b (pickPoint p q u)) D hn (by
    have he : Fin.addCases b (pickPoint p q u) ∘ Fin.castAdd (t*v) = b := by funext i; simp
    rwa [he])
  unfold regionPredicate
  rw [hLeft,hRight]
  dsimp only
  rw [hEval]
  simp

private def regionCap (s v t : ℕ) := (s+regionCost s v t+1)*(2*(t+(s+regionCost s v t))+6)

private lemma mem_sol_iff {d : Description} {u : Bits d.inputs} :
    u ∈ d.sol ↔ d.eval u = true := by simp [Description.sol]

private lemma region_query {s v t B : ℕ} (p q : Fin t → Bits v) (idx : Option (Fin t × Bool))
    (hB : regionCap s v t ≤ B) :
    ∃ query : Bits s → Bits (paddedWidth B), Realizes query (B+paddedWidth B) ∧
      ∀ b D (_hD : decode (List.ofFn b) = some D) (hn : D.inputs = t*v),
        CappedSAT B t (query b) ↔
          ∃ u : Bits t,
            (D.eval (fun i => pickPoint p q u (i.cast hn)) = true ∧ legalPick p q u) ∧
              coordinateCheck idx u = true := by
  obtain ⟨F,hF,hEval⟩ := realizes_regionPredicate s p q idx
  have hLen : stampDataLen F ≤ B := by
    refine (stampDataLen_le F).trans (le_trans ?_ hB)
    unfold regionCap
    gcongr
  refine ⟨fun x => pad B ((exportDescription (stamp F x)).encode []),
    realizes_mono (realizes_stampPadded F hLen) (by omega), ?_⟩
  intro b D hD hn
  have hdecode : decodedPadded B (pad B ((exportDescription (stamp F b)).encode [])) =
      some (exportDescription (stamp F b)) := by
    unfold decodedPadded
    rw [unpad_pad (by simpa only [stamp_encode_length] using hLen)]
    exact decode_encode (exportDescription_valid _) []
  have hStamp (u : Bits t) : u ∈ (exportDescription (stamp F b)).sol ↔
      regionPredicate s p q idx (Fin.addCases b u) = true := by
    refine (mem_sol_iff (d := exportDescription (stamp F b)) (u := u)).trans ?_
    change (stamp F b).eval u 0 = true ↔ _
    rw [stamp_eval, hEval]
    rfl
  constructor
  · rintro ⟨d,hd,_,u,hu⟩
    rw [hdecode] at hd
    have he := Option.some.inj hd
    subst d
    exact ⟨u,(regionPredicate_correct p q b u idx D hD hn).mp ((hStamp u).mp hu)⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,hdecode,le_rfl,u,(hStamp u).mpr ((regionPredicate_correct p q b u idx D hD hn).mpr hu)⟩

private lemma unique_iff_coordinates {t : ℕ} (R : Bits t → Prop) :
    (∃! u, R u) ↔ (∃ u, R u) ∧ ∀ i : Fin t,
      ¬ ((∃ u, R u ∧ u i = false) ∧ (∃ u, R u ∧ u i = true)) := by
  constructor
  · rintro ⟨u,hu,hunique⟩
    refine ⟨⟨u,hu⟩,?_⟩
    rintro i ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
    rw [hunique a ha] at ha'
    rw [hunique b hb,ha'] at hb'
    simp at hb'
  · rintro ⟨⟨u,hu⟩,h⟩
    refine ⟨u,hu,?_⟩
    intro w hw
    funext i
    cases hW : w i <;> cases hU : u i <;> try rfl
    · exact (h i ⟨⟨w,hw,hW⟩,⟨u,hu,hU⟩⟩).elim
    · exact (h i ⟨⟨u,hu,hU⟩,⟨w,hw,hW⟩⟩).elim

private lemma unique_pick_iff {v t : ℕ} (p q : Fin t → Bits v) (D : Description)
    (hn : D.inputs = t*v) :
    (∃! u : Bits t, (D.eval (fun i => pickPoint p q u (i.cast hn)) = true ∧ legalPick p q u)) ↔
    (∃! x : Bits (t*v), (D.eval (fun i => x (i.cast hn)) = true ∧ pickedRegion p q x)) := by
  constructor
  · rintro ⟨u,⟨hu,hle⟩,hunique⟩
    refine ⟨pickPoint p q u, ⟨hu,(pickedRegion_image p q _).mpr ⟨u,hle,rfl⟩⟩,?_⟩
    rintro x ⟨hx,hregion⟩
    obtain ⟨w,hwl,rfl⟩ := (pickedRegion_image p q x).mp hregion
    rw [hunique w ⟨hx,hwl⟩]
  · rintro ⟨x,⟨hx,hxR⟩,hunique⟩
    obtain ⟨u,hu,rfl⟩ := (pickedRegion_image p q x).mp hxR
    refine ⟨u,⟨hx,hu⟩,?_⟩
    rintro w ⟨hw,hlegal⟩
    apply pickPoint_injOn p q hlegal hu
    exact hunique _ ⟨hw,(pickedRegion_image p q _).mpr ⟨w,hlegal,rfl⟩⟩

private lemma coordCheck_eq_true {t : ℕ} (u : Bits t) (i : Fin t) (b : Bool) :
    coordinateCheck (some (i,b)) u = true ↔ u i = b := by simp [coordinateCheck]

private def regionTestCost (B t A : ℕ) := (2*t+1)*(B+paddedWidth B+A+2)+3

private lemma sat_region_test {s v t B : ℕ} (p q : Fin t → Bits v) (hB : regionCap s v t ≤ B)
    (A : Circuit (paddedWidth B) 1) (hA : DecidesSAT B t A) :
    ∃ C : Circuit s 1, C.size ≤ regionTestCost B t A.size ∧
      ∀ b D (_hD : decode (List.ofFn b) = some D) (hn : D.inputs = t*v),
        C.accepts b ↔ ∃! x : Bits (t*v), (D.eval (fun i => x (i.cast hn)) = true ∧ pickedRegion p q x) := by
  classical
  choose query hQuery hSem using fun idx => region_query p q idx hB
  let ans (idx : Option (Fin t × Bool)) (b : Bits s) := A.eval (query idx b) 0
  have hAns (idx) : Realizes (scalar (ans idx)) (B+paddedWidth B+A.size) := by
    have h := realizes_comp (hQuery idx) (show Realizes A.eval A.size from ⟨A,le_rfl,fun _ => rfl⟩)
    apply realizes_congr h
    intro x
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  let okay (i : Fin t) (b : Bits s) := !(ans (some (i,false)) b && ans (some (i,true)) b)
  have hOK (i : Fin t) : Realizes (scalar (okay i)) (2*(B+paddedWidth B+A.size)+2) := by
    have h := realizes_scalar_not (realizes_scalar_and (hAns (some (i,false))) (hAns (some (i,true))))
    exact realizes_mono h (by omega)
  have hAll := realizes_all_const (Finset.univ : Finset (Fin t)) okay _ (fun i _ => hOK i)
  obtain ⟨C,hC,hCE⟩ := realizes_scalar_and (hAns none) hAll
  refine ⟨C, hC.trans ?_, ?_⟩
  · simp only [Finset.card_univ,Fintype.card_fin,regionTestCost]
    nlinarith only
  · intro b D hD hn
    have hS (idx : Option (Fin t × Bool)) : ans idx b = true ↔
        ∃ u : Bits t, (D.eval (fun i => pickPoint p q u (i.cast hn)) = true ∧ legalPick p q u) ∧
          coordinateCheck idx u = true := (hA (query idx b)).trans (hSem idx b D hD hn)
    rw [← unique_pick_iff p q D hn, unique_iff_coordinates]
    simp only [Circuit.accepts, hCE, scalar, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_univ, true_implies, okay, Bool.not_eq_true', Bool.and_eq_false_iff]
    constructor <;> rintro ⟨h0,h1⟩ <;> constructor
    · simpa [coordinateCheck] using (hS none).mp h0
    · rintro i ⟨hl,hr⟩
      have hL := (hS (some (i,false))).mpr (by simpa only [coordCheck_eq_true] using hl)
      have hR := (hS (some (i,true))).mpr (by simpa only [coordCheck_eq_true] using hr)
      exact (h1 i).elim (by simp [hL]) (by simp [hR])
    · exact (hS none).mpr (by simpa [coordinateCheck] using h0)
    · intro i
      by_cases hL : ans (some (i,false)) b = true
      · right
        cases hR : ans (some (i,true)) b
        · rfl
        · exfalso
          exact h1 i ⟨by simpa only [coordCheck_eq_true] using (hS _).mp hL,
            by simpa only [coordCheck_eq_true] using (hS _).mp hR⟩
      · left
        simpa using hL

private def paddedPayload (s : ℕ) (x : Bits (paddedWidth s)) : Bits s :=
  fun i => x ⟨s+1+i.val, by have := i.isLt; unfold paddedWidth; omega⟩

private lemma ofFn_paddedPayload {s : ℕ} (x : Bits (paddedWidth s)) :
    List.ofFn (paddedPayload s x) = (List.ofFn x).drop (s+1) := by
  apply List.ext_getElem
  · have hl : (List.ofFn x).length = paddedWidth s := List.length_ofFn
    rw [List.length_ofFn,List.length_drop,hl]
    unfold paddedWidth
    omega
  · intro i hi hi'
    simp [paddedPayload, Nat.add_comm]

private lemma decode_paddedPayload {s : ℕ} (x : Bits (paddedWidth s)) (d : Description)
    (h : decodedPadded s x = some d) : decode (List.ofFn (paddedPayload s x)) = some d := by
  cases hp : unpad s x with
  | none => simp [decodedPadded,hp] at h
  | some w =>
    have hd : decode w = some d := by simpa [decodedPadded,hp] using h
    obtain ⟨hw,rfl⟩ := unpad_exact.mp hp
    obtain ⟨hval,rest,hr⟩ := decode_sound hd
    have hHeader : (List.replicate w.length true ++ List.replicate (s+1-w.length) false).length = s+1 := by
      simp; omega
    have hTail : (w ++ List.replicate (s-w.length) false).length = s := by simp; omega
    rw [ofFn_paddedPayload]
    have ht : List.ofFn (pad s w) = (List.replicate w.length true ++ List.replicate (s+1-w.length) false) ++
        (w ++ List.replicate (s-w.length) false) := by
      unfold pad
      rw [List.append_assoc]
      refine ofFn_word_of_length (_ ++ _) ?_
      rw [List.length_append,hHeader,hTail]
      unfold paddedWidth
      omega
    rw [ht,List.drop_left' hHeader]
    nth_rw 1 [hr]
    simpa only [Description.encode,List.append_assoc] using
      decode_encode hval (rest ++ List.replicate (s-w.length) false)

private def zeroTail {v : ℕ} (n : ℕ) (x : Bits v) : Prop := ∀ i : Fin v, n ≤ i.val → x i = false

private instance {v : ℕ} (n : ℕ) (x : Bits v) : Decidable (zeroTail n x) :=
  inferInstanceAs (Decidable (∀ i : Fin v, n ≤ i.val → x i = false))

private lemma realizes_zeroTail (v n : ℕ) :
    Realizes (scalar fun x : Bits v => decide (zeroTail n x)) (2*v+1) := by
  classical
  let tail := (Finset.univ : Finset (Fin v)).filter fun i => n ≤ i.val
  have h := realizes_all_const tail (fun i (x : Bits v) => x i == false) 1
    (fun i _ => realizes_literal i false)
  have hc : tail.card ≤ v := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin v)) (fun i => n ≤ i.val)
  apply realizes_congr (realizes_mono h (by omega))
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [scalar,decide_eq_true_eq]
  simp [zeroTail,tail]

private def sourceCircuitBranch (s : ℕ) {v : ℕ} (n : Fin (v+1)) (x : Bits (paddedWidth s+v)) : Bool :=
  let data := paddedPayload s (x ∘ Fin.castAdd v)
  let point : Bits v := x ∘ Fin.natAdd (paddedWidth s)
  let arg : Bits n.val := fun i => point (Fin.castLE (Nat.lt_succ_iff.mp n.isLt) i)
  (tapePrefix 0 (natCode n.val) data && evalFixed s n.val (Fin.addCases data arg)) && decide (zeroTail n.val point)

private lemma stateCost_mono_input (s k : ℕ) {n v : ℕ} (hn : n ≤ v) :
    stateCost s n k ≤ stateCost s v k := by unfold stateCost; gcongr

private lemma knownCost_mono_input (s k : ℕ) {n v : ℕ} (hn : n ≤ v) :
    knownCost s n k ≤ knownCost s v k := by
  unfold knownCost
  gcongr
  exact stateCost_mono_input s k hn

private lemma fixedCost_mono_input (s : ℕ) {n v : ℕ} (hn : n ≤ v) :
    fixedCost s n ≤ fixedCost s v := by
  unfold fixedCost
  gcongr
  exact knownCost_mono_input s s hn

private lemma realizes_sourceCircuitBranch (s : ℕ) {v : ℕ} (n : Fin (v+1)) :
    Realizes (scalar (sourceCircuitBranch s n)) (2*s+fixedCost s v+2*v+4) := by
  let dataWire (i : Fin s) : Fin (paddedWidth s+v) :=
    Fin.castAdd v ⟨s+1+i.val, by have := i.isLt; unfold paddedWidth; omega⟩
  let argWire (i : Fin n.val) : Fin (paddedWidth s+v) :=
    Fin.natAdd (paddedWidth s) (i.castLE (Nat.lt_succ_iff.mp n.isLt))
  have hHead := realizes_precompose_wire (realizes_tapePrefix s 0 (natCode n.val)) dataWire
  have hEval := realizes_precompose_wire (realizes_evalFixed s n.val) (Fin.addCases dataWire argWire)
  have hTail := realizes_precompose_wire (realizes_zeroTail v n.val) (Fin.natAdd (paddedWidth s))
  have h := realizes_scalar_and (realizes_scalar_and hHead hEval) hTail
  have he : Realizes (scalar (sourceCircuitBranch s n))
      (2*s+1+fixedCost s n.val+1+(2*v+1)+1) := by
    apply realizes_congr h
    intro x
    have hr : x ∘ Fin.addCases dataWire argWire = Fin.addCases (x ∘ dataWire) (x ∘ argWire) := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    funext i
    simp only [scalar,hr,sourceCircuitBranch]
    rfl
  exact realizes_mono he (by have := fixedCost_mono_input s (Nat.lt_succ_iff.mp n.isLt); omega)

private def sourceEval (s v : ℕ) (x : Bits (paddedWidth s+v)) : Bool :=
  decide (∃ n : Fin (v+1), sourceCircuitBranch s n x = true)

private def sourceCost (s v : ℕ) := (v+1)*(2*s+fixedCost s v+2*v+5)+1

private lemma realizes_sourceEval (s v : ℕ) : Realizes (scalar (sourceEval s v)) (sourceCost s v) := by
  have h := realizes_any_const (Finset.univ : Finset (Fin (v+1))) (sourceCircuitBranch s)
    (2*s+fixedCost s v+2*v+4) (fun i _ => realizes_sourceCircuitBranch s i)
  have hBound : 2*s+fixedCost s v+2*v+4+1 = 2*s+fixedCost s v+2*v+5 := by omega
  apply realizes_congr (by simpa only [Finset.card_univ,Fintype.card_fin,sourceCost,hBound] using h)
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [scalar,decide_eq_true_eq,Finset.mem_univ,true_and,sourceEval]

private lemma sourceEval_correct {s v : ℕ} (a : Bits (paddedWidth s)) (x : Bits v)
    (d : Description) (hd : decodedPadded s a = some d) (hn : d.inputs ≤ v) :
    sourceEval s v (Fin.addCases a x) = true ↔
      d.eval (fun i => x (i.castLE hn)) = true ∧ zeroTail d.inputs x := by
  let data := paddedPayload s a
  have hdec : decode (List.ofFn data) = some d := decode_paddedPayload a d hd
  obtain ⟨_,rest,hRest⟩ := decode_sound hdec
  let n : Fin (v+1) := ⟨d.inputs,by omega⟩
  have hRead : ∃ w, readNat (List.ofFn data) = some (d.inputs,w) := by
    rw [hRest]
    exact ⟨natCode d.gates.length ++ (d.gates.flatMap gateCode ++ (natCode d.output ++ rest)),
      by simp only [Description.encode,List.append_assoc,readNat_code]⟩
  obtain ⟨tail,hRead⟩ := hRead
  have hLeft : Fin.addCases a x ∘ Fin.castAdd v = a := by funext i; simp
  have hRight : Fin.addCases a x ∘ Fin.natAdd (paddedWidth s) = x := by funext i; simp
  have hBr (k : Fin (v+1)) : sourceCircuitBranch s k (Fin.addCases a x) = true ↔
      k.val = d.inputs ∧ d.eval (fun i => x (i.castLE hn)) = true ∧ zeroTail d.inputs x := by
    simp only [sourceCircuitBranch,hLeft,hRight,Bool.and_eq_true,decide_eq_true_eq,tapePrefix,List.drop_zero]
    change ((natCode k.val <+: List.ofFn data ∧ _) ∧ _) ↔ _
    by_cases hk : k.val = d.inputs
    · have he : k = n := Fin.ext hk
      subst k
      have hPrefix : natCode d.inputs <+: List.ofFn data := ⟨tail,(readNat_sound hRead).symm⟩
      have hArgs : Fin.addCases data (fun (i : Fin d.inputs) => x (i.castLE hn)) ∘ Fin.castAdd d.inputs = data := by
        funext i; simp
      have hEval := evalFixed_correct (Fin.addCases data (fun (i : Fin d.inputs) => x (i.castLE hn))) d rfl
        (by rwa [hArgs])
      have hVal : (fun i : Fin d.inputs => Fin.addCases data (fun (i : Fin d.inputs) => x (i.castLE hn))
          (Fin.natAdd s (i.cast rfl))) = fun i => x (i.castLE hn) := by funext i; simp
      rw [hVal] at hEval
      have hEval' : evalFixed s d.inputs (Fin.addCases (paddedPayload s a)
          (fun i => x (Fin.castLE (show d.inputs ≤ v from hn) i))) = _ := hEval
      simp only [n,hPrefix,hEval',true_and]
    · have hNo : ¬ natCode k.val <+: List.ofFn data := by
        rintro ⟨w,hw⟩
        rw [← hw,readNat_code] at hRead
        exact hk (Prod.mk.inj (Option.some.inj hRead)).1
      simp [hNo,hk]
  simp only [sourceEval,decide_eq_true_eq,hBr]
  exact ⟨fun ⟨k,_,h⟩ => h, fun h => ⟨n,rfl,h⟩⟩

private lemma sourceEval_fixed (s v : ℕ) (x : Bits v) :
    Realizes (scalar fun a => sourceEval s v (Fin.addCases a x)) (v+sourceCost s v) := by
  have hx : Realizes (fun _ : Bits (paddedWidth s) => x) v := by
    convert realizes_vec_const (fun _ : Bits (paddedWidth s) => x) 1
      (fun i => realizes_const _ (x i)) using 1
    simp
  have h := realizes_comp (realizes_join (realizes_wire id) hx) (realizes_sourceEval s v)
  have he : Realizes (scalar fun a => sourceEval s v (Fin.addCases a x)) _ := h
  simpa only [Nat.zero_add] using he

private def YesSource (s v : ℕ) (h : Bits (paddedWidth s)) : Prop :=
  ∃ d, decodedPadded s h = some d ∧ d.inputs ≤ v ∧ d.sol.card = 1

private def NoSource (s v : ℕ) (h : Bits (paddedWidth s)) : Prop :=
  ∃ d, decodedPadded s h = some d ∧ d.inputs ≤ v ∧ d.sol.card = 0

private lemma yesSource_disjoint {s v : ℕ} {h : Bits (paddedWidth s)} :
    YesSource s v h → ¬ NoSource s v h := by
  rintro ⟨d,hd,_,hc⟩ ⟨e,he,_,hec⟩
  rw [hd] at he
  have he' := Option.some.inj he
  subst e
  omega

private lemma zeroExtend_spec {n v : ℕ} (hv : n ≤ v) (u : Bits n) (x : Bits v) :
    zeroExtend v u = x ↔ (fun i : Fin n => x (i.castLE hv)) = u ∧ zeroTail n x := by
  constructor
  · rintro rfl
    refine ⟨?_,?_⟩
    · funext i
      have hi := i.isLt
      simp [zeroExtend,hi]
    · intro i hi
      simp [zeroExtend,not_lt.mpr hi]
  · rintro ⟨h,hz⟩
    funext i
    unfold zeroExtend
    split
    · rename_i hi
      have he := congrFun h (⟨i.val,hi⟩ : Fin n)
      exact he.symm
    · rename_i hi
      exact (hz i (Nat.le_of_not_lt hi)).symm

private lemma sourceEval_one {s v : ℕ} (h : Bits (paddedWidth s)) (hh : YesSource s v h) :
    ∃! w : Bits v, sourceEval s v (Fin.addCases h w) = true := by
  obtain ⟨d,hd,hn,hc⟩ := hh
  obtain ⟨u,hu,hUni⟩ := Finset.card_eq_one_iff_existsUnique.mp hc
  refine ⟨zeroExtend v u,?_ ,?_⟩
  · change sourceEval s v (Fin.addCases h (zeroExtend v u)) = true
    rw [sourceEval_correct h _ d hd hn]
    obtain ⟨he,hz⟩ := (zeroExtend_spec hn u _).mp rfl
    refine ⟨?_,hz⟩
    rw [he]
    exact mem_sol_iff.mp hu
  · intro x hx
    obtain ⟨he,hz⟩ := (sourceEval_correct h x d hd hn).mp hx
    exact ((zeroExtend_spec hn u x).mpr ⟨hUni _ (mem_sol_iff.mpr he),hz⟩).symm

private lemma sourceEval_none {s v : ℕ} (h : Bits (paddedWidth s)) (hh : NoSource s v h)
    (x : Bits v) : sourceEval s v (Fin.addCases h x) = false := by
  obtain ⟨d,hd,hn,hc⟩ := hh
  apply Bool.eq_false_iff.mpr
  intro he
  have hm : (fun i : Fin d.inputs => x (i.castLE hn)) ∈ d.sol :=
    mem_sol_iff.mpr ((sourceEval_correct h x d hd hn).mp he).1
  rw [Finset.card_eq_zero.mp hc] at hm
  exact Finset.notMem_empty _ hm

private def sourceWitness {s v : ℕ} (h : {h : Bits (paddedWidth s) // YesSource s v h}) : Bits v :=
  (sourceEval_one h.val h.property).exists.choose

private lemma sourceWitness_spec {s v : ℕ} (h : {h : Bits (paddedWidth s) // YesSource s v h}) (x : Bits v) :
    sourceEval s v (Fin.addCases h.val x) = true ↔ x = sourceWitness h := by
  obtain ⟨w,hw,hUni⟩ := sourceEval_one h.val h.property
  have hsol := (sourceEval_one h.val h.property).exists.choose_spec
  change sourceEval s v (Fin.addCases h.val (sourceWitness h)) = true at hsol
  constructor
  · intro hx
    exact (hUni x hx).trans (hUni _ hsol).symm
  · rintro rfl
    exact hsol

private def lexLess {n : ℕ} (x y : Bits n) : Prop :=
  ∃ i : Fin n, x i = false ∧ y i = true ∧ ∀ j : Fin n, j < i → x j = y j

private instance {n : ℕ} (x y : Bits n) : Decidable (lexLess x y) :=
  inferInstanceAs (Decidable (∃ i : Fin n, x i = false ∧ y i = true ∧ ∀ j : Fin n, j < i → x j = y j))

private lemma lexLess_asymm {n : ℕ} {x y : Bits n} (h : lexLess x y) : ¬lexLess y x := by
  rintro ⟨j,hjy,hjx,hj⟩
  obtain ⟨i,hix,hiy,hi⟩ := h
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h := hj i hij
    simp [hix,hiy] at h
  · simp [hix] at hjx
  · have h := hi j hij
    simp [hjx,hjy] at h

private lemma lexLess_total {n : ℕ} {x y : Bits n} (h : x ≠ y) : lexLess x y ∨ lexLess y x := by
  classical
  let diff := (Finset.univ : Finset (Fin n)).filter fun i => x i ≠ y i
  have hn : diff.Nonempty := by
    by_contra h'
    apply h
    funext i
    by_contra hi
    exact h' ⟨i,by simp [diff,hi]⟩
  let i := diff.min' hn
  have hNe : x i ≠ y i := (Finset.mem_filter.mp (Finset.min'_mem diff hn)).2
  have hEq (j : Fin n) (hji : j < i) : x j = y j := by
    by_contra hNe'
    exact not_le_of_gt hji (Finset.min'_le diff j (by simp [diff,hNe']))
  cases hx : x i <;> cases hy : y i
  · simp [hx,hy] at hNe
  · exact Or.inl ⟨i,hx,hy,hEq⟩
  · exact Or.inr ⟨i,hy,hx,fun j h => (hEq j h).symm⟩
  · simp [hx,hy] at hNe

private def sortSourcePair {n : ℕ} (x y : Bits n) : Bits (n+n) :=
  if lexLess x y then Fin.addCases x y else Fin.addCases y x

private lemma sortSourcePair_comm {n : ℕ} (x y : Bits n) : sortSourcePair x y = sortSourcePair y x := by
  by_cases he : x = y
  · rw [he]
  · rcases lexLess_total he with h | h
    · simp [sortSourcePair,h,lexLess_asymm h]
    · simp [sortSourcePair,h,lexLess_asymm h]

private lemma realizes_lexLess_fixed {n : ℕ} (a : Bits n) :
    Realizes (scalar fun x => decide (lexLess a x)) (n*(2*n+4)+1) := by
  classical
  let merits (i : Fin n) (x : Bits n) :=
    decide (a i = false) && x i && decide (∀ j : Fin n, j < i → x j = a j)
  have hTerm (i : Fin n) : Realizes (scalar (merits i)) (2*n+3) := by
    by_cases ha : a i = false
    · let prior := (Finset.univ : Finset (Fin n)).filter fun j => j < i
      have hPrior := realizes_all_const prior (fun j x => x j == a j) 1 (fun j _ => realizes_literal j (a j))
      have hCard : prior.card ≤ n := by
        simpa only [Finset.card_univ,Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => j < i)
      have hC := realizes_mono (realizes_scalar_and (realizes_bit i) hPrior)
        (by omega : 0+(prior.card*(1+1)+1)+1 ≤ 2*n+3)
      apply realizes_congr hC
      intro x
      funext k
      apply Bool.eq_iff_iff.mpr
      simp only [scalar,merits,ha,decide_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
      simp [prior]
    · apply realizes_congr (realizes_mono (realizes_const n false) (by omega))
      intro x
      funext k
      simp [scalar,merits,ha]
  have h := realizes_any_const Finset.univ merits (2*n+3) (fun i _ => hTerm i)
  apply realizes_congr (by simpa [Nat.add_assoc,Finset.card_univ] using h)
  intro x
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [scalar,decide_eq_true_eq,merits,Bool.and_eq_true]
  unfold lexLess
  apply exists_congr
  intro j
  simp only [and_assoc]
  exact and_congr_right (fun _ => and_congr_right (fun _ => forall_congr' (fun _ => imp_congr_right (fun _ => eq_comm))))

private lemma realizes_ite_bit {n : ℕ} (z p q : Fin n) :
    Realizes (scalar fun x => if x z then x p else x q) 4 := by
  have h := realizes_scalar_or (realizes_scalar_and (realizes_bit z) (realizes_bit p))
    (realizes_scalar_and (realizes_scalar_not (realizes_bit z)) (realizes_bit q))
  apply realizes_congr h
  intro x
  funext i
  cases hZ : x z <;> simp [scalar,hZ]

private lemma realizes_fixedVector (n : ℕ) {m : ℕ} (w : Bits m) :
    Realizes (fun _ : Bits n => w) m := by
  simpa using realizes_vec_const (fun _ : Bits n => w) 1 (fun i => realizes_const _ (w i))

private def sortFixedCost (n : ℕ) := n*(2*n+4)+1+n+4*(n+n)

private lemma realizes_sortFixed {n : ℕ} (a : Bits n) :
    Realizes (sortSourcePair a) (sortFixedCost n) := by
  have hIn := realizes_keep (realizes_join (realizes_fixedVector n a) (realizes_lexLess_fixed a))
  let sel : Fin (n+(n+1)) := Fin.natAdd n (Fin.natAdd n 0)
  let newWire (j : Fin n) : Fin (n+(n+1)) := Fin.castAdd (n+1) j
  let fixWire (j : Fin n) : Fin (n+(n+1)) := Fin.natAdd n (j.castAdd 1)
  have hOut : Realizes (fun (x : Bits (n+(n+1))) (i : Fin (n+n)) =>
      Fin.addCases (fun j => if x sel then x (fixWire j) else x (newWire j))
        (fun j => if x sel then x (newWire j) else x (fixWire j)) i) (4*(n+n)) := by
    have h := realizes_vec_const (fun (x : Bits (n+(n+1))) (i : Fin (n+n)) =>
      Fin.addCases (fun j : Fin n => if x sel then x (fixWire j) else x (newWire j))
        (fun j : Fin n => if x sel then x (newWire j) else x (fixWire j)) i) 4 (fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.addCases_left] using realizes_ite_bit sel (fixWire j) (newWire j)
      · simpa only [Fin.addCases_right] using realizes_ite_bit sel (newWire j) (fixWire j))
    simpa [Nat.mul_comm] using h
  have h := realizes_comp hIn hOut
  apply realizes_congr (realizes_mono h (by unfold sortFixedCost; omega))
  intro x
  funext i
  by_cases he : lexLess a x <;>
    (refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [sortSourcePair,he,sel,newWire,fixWire,scalar])

private abbrev SourcePairWidth (s : ℕ) := paddedWidth s+paddedWidth s
private abbrev ParentDataWidth (s t : ℕ) := t*SourcePairWidth s

private def parentProgram {s t : ℕ} (a b : Fin t → Bits (paddedWidth s)) : Bits (ParentDataWidth s t) :=
  fun i => let ij := finProdFinEquiv.symm i; sortSourcePair (a ij.1) (b ij.1) ij.2

private def parentBlock {s v t : ℕ} (i : Fin t) (x : Bits (ParentDataWidth s t+t*v)) : Bool :=
  let pair : Bits (SourcePairWidth s) := fun k => x ((finProdFinEquiv (i,k)).castAdd (t*v))
  let point : Bits v := fun k => x (Fin.natAdd (ParentDataWidth s t) (finProdFinEquiv (i,k)))
  sourceEval s v (Fin.addCases (pair ∘ Fin.castAdd (paddedWidth s)) point) ||
  sourceEval s v (Fin.addCases (pair ∘ Fin.natAdd (paddedWidth s)) point)

private lemma realizes_parentBlock {s v t : ℕ} (i : Fin t) :
    Realizes (scalar (parentBlock (s := s) (v := v) i)) (2*sourceCost s v+1) := by
  let l (k : Fin (paddedWidth s)) : Fin (ParentDataWidth s t+t*v) :=
    (finProdFinEquiv (i,k.castAdd (paddedWidth s))).castAdd (t*v)
  let r (k : Fin (paddedWidth s)) : Fin (ParentDataWidth s t+t*v) :=
    (finProdFinEquiv (i,Fin.natAdd (paddedWidth s) k)).castAdd (t*v)
  let pt (k : Fin v) : Fin (ParentDataWidth s t+t*v) :=
    Fin.natAdd (ParentDataWidth s t) (finProdFinEquiv (i,k))
  have hl := realizes_precompose_wire (realizes_sourceEval s v) (Fin.addCases l pt)
  have hr := realizes_precompose_wire (realizes_sourceEval s v) (Fin.addCases r pt)
  have h := realizes_scalar_or hl hr
  have he (x : Bits (ParentDataWidth s t+t*v)) (q : Fin (paddedWidth s) → Fin (ParentDataWidth s t+t*v)) :
      x ∘ Fin.addCases q pt = Fin.addCases (x ∘ q) (x ∘ pt) := by
    funext j; refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp
  apply realizes_congr (realizes_mono h (by omega))
  intro x
  funext j
  simp only [parentBlock,scalar,he]
  rfl

private def parentPredicate (s v t : ℕ) (x : Bits (ParentDataWidth s t+t*v)) : Bool :=
  decide (∀ i : Fin t, parentBlock (s := s) (v := v) i x = true)

private def parentCost (s v t : ℕ) := t*(2*sourceCost s v+2)+1

private lemma realizes_parentPredicate (s v t : ℕ) :
    Realizes (scalar (parentPredicate s v t)) (parentCost s v t) := by
  have h := realizes_all_const Finset.univ (parentBlock (s := s) (v := v) (t := t))
    (2*sourceCost s v+1) (fun i _ => realizes_parentBlock i)
  have hA : 2*sourceCost s v+1+1 = 2*sourceCost s v+2 := by omega
  apply realizes_congr (by simpa only [Finset.card_univ,Fintype.card_fin,parentCost,hA] using h)
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [scalar,parentPredicate]

private lemma parentPredicate_correct {s v t : ℕ} (a b : Fin t → Bits (paddedWidth s)) (x : Bits (t*v)) :
    parentPredicate s v t (Fin.addCases (parentProgram a b) x) = true ↔
      ∀ i : Fin t,
        let point : Bits v := fun k => x (finProdFinEquiv (i,k))
        sourceEval s v (Fin.addCases (a i) point) = true ∨ sourceEval s v (Fin.addCases (b i) point) = true := by
  simp only [parentPredicate,decide_eq_true_eq]
  apply forall_congr'
  intro i
  let point : Bits v := fun k => x (finProdFinEquiv (i,k))
  have hPair : (fun k : Fin (SourcePairWidth s) =>
      (Fin.addCases (parentProgram a b) x : Bits (ParentDataWidth s t+t*v))
      ((finProdFinEquiv (i,k)).castAdd (t*v))) = sortSourcePair (a i) (b i) := by
    funext k
    simp [parentProgram]
  simp only [parentBlock,hPair,Fin.addCases_right,Bool.or_eq_true]
  change (sourceEval s v (Fin.addCases (sortSourcePair (a i) (b i) ∘ Fin.castAdd (paddedWidth s)) point) = true ∨
    sourceEval s v (Fin.addCases (sortSourcePair (a i) (b i) ∘ Fin.natAdd (paddedWidth s)) point) = true) ↔ _
  have hL (u w : Bits (paddedWidth s)) : Fin.addCases u w ∘ Fin.castAdd (paddedWidth s) = u := by
    funext k; exact @Fin.addCases_left (paddedWidth s) (paddedWidth s) (fun _ => Bool) u w k
  have hR (u w : Bits (paddedWidth s)) : Fin.addCases u w ∘ Fin.natAdd (paddedWidth s) = w := by
    funext k; exact @Fin.addCases_right (paddedWidth s) (paddedWidth s) (fun _ => Bool) u w k
  by_cases h : lexLess (a i) (b i)
  · simp only [sortSourcePair,h,if_true,hL,hR,point]
  · simpa only [sortSourcePair,h,if_false,hL,hR,point] using or_comm

private def parentTemplate (s v t : ℕ) : Circuit (ParentDataWidth s t+t*v) 1 :=
  (realizes_parentPredicate s v t).choose

private lemma parentTemplate_size (s v t : ℕ) : (parentTemplate s v t).size ≤ parentCost s v t :=
  (realizes_parentPredicate s v t).choose_spec.1

private lemma parentTemplate_eval (s v t : ℕ) (x : Bits (ParentDataWidth s t+t*v)) :
    (parentTemplate s v t).eval x 0 = parentPredicate s v t x :=
  congrFun ((realizes_parentPredicate s v t).choose_spec.2 x) 0

private def parentLength (s v t : ℕ) := stampDataLen (parentTemplate s v t)

private def parentLengthBound (s v t : ℕ) :=
  let P := ParentDataWidth s t+parentCost s v t
  (P+1)*(2*(t*v+P)+6)

private lemma parentLength_le (s v t : ℕ) : parentLength s v t ≤ parentLengthBound s v t := by
  unfold parentLength parentLengthBound
  refine (stampDataLen_le _).trans ?_
  have h := Nat.add_le_add_left (parentTemplate_size s v t) (ParentDataWidth s t)
  exact Nat.mul_le_mul (Nat.add_le_add_right h 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left h (t*v))) 6)

private def parentDesc {s t : ℕ} (v : ℕ) (a b : Fin t → Bits (paddedWidth s)) : Description :=
  exportDescription (stamp (parentTemplate s v t) (parentProgram a b))

private def parentEncoding {s t : ℕ} (v : ℕ) (a b : Fin t → Bits (paddedWidth s)) : Bits (parentLength s v t) :=
  stampEncoding (parentTemplate s v t) (parentProgram a b)

private lemma parentEncoding_dec {s v t : ℕ} (a b : Fin t → Bits (paddedWidth s)) :
    decode (List.ofFn (parentEncoding v a b)) = some (parentDesc v a b) := by
  unfold parentEncoding parentDesc
  exact (congrArg decode (stampEncoding_ofFn (parentTemplate s v t) (parentProgram a b))).trans
    (decode_encode (exportDescription_valid _) [])

private lemma parentDesc_eval {s v t : ℕ} (a b : Fin t → Bits (paddedWidth s)) (x : Bits (t*v)) :
    (parentDesc v a b).eval x = true ↔ ∀ i : Fin t,
      let block : Bits v := fun k => x (finProdFinEquiv (i,k))
      sourceEval s v (Fin.addCases (a i) block) = true ∨
        sourceEval s v (Fin.addCases (b i) block) = true := by
  change (stamp (parentTemplate s v t) (parentProgram a b)).eval x 0 = true ↔ _
  rw [stamp_eval,parentTemplate_eval]
  exact parentPredicate_correct a b x

private lemma parentEncoding_symm {s v t : ℕ} (a b : Fin t → Bits (paddedWidth s)) (z : Bits t) :
    parentEncoding v (fun i => if z i then b i else a i) (fun i => if z i then a i else b i) =
      parentEncoding v a b := by
  change stampEncoding (parentTemplate s v t) _ = stampEncoding (parentTemplate s v t) _
  apply congrArg (stampEncoding (parentTemplate s v t))
  funext j
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
  cases h : z i <;> simp [parentProgram,h,sortSourcePair_comm (b i) (a i)]

private def varyOne {t : ℕ} {A : Type} (i : Fin t) (f : Fin t → A) (x : A) : Fin t → A :=
  Function.update f i x

private lemma realizes_parentProgram_slice {s t : ℕ} (a b : Fin t → Bits (paddedWidth s)) (i : Fin t) :
    Realizes (fun x => parentProgram a (varyOne i b x))
      (ParentDataWidth s t*(sortFixedCost (paddedWidth s)+1)) := by
  apply realizes_vec_const
  intro j
  obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective j
  by_cases hk : k = i
  · subst k
    have h := realizes_comp (realizes_sortFixed (a i)) (realizes_wire (fun _ : Fin 1 => l))
    apply realizes_congr (realizes_mono h (by omega))
    intro x
    funext m
    simp [parentProgram,varyOne,scalar, Function.comp_def]
  · apply realizes_congr (realizes_mono (realizes_const _ (sortSourcePair (a k) (b k) l)) (by omega))
    intro x
    funext m
    simp [parentProgram,varyOne,Function.update_of_ne hk,scalar]

private def parentSliceCost (s v t : ℕ) :=
  ParentDataWidth s t*(sortFixedCost (paddedWidth s)+1)+parentLength s v t

private lemma realizes_parentEncoding_slice {s v t : ℕ} (a b : Fin t → Bits (paddedWidth s)) (i : Fin t) :
    Realizes (fun x => parentEncoding v a (varyOne i b x)) (parentSliceCost s v t) :=
  realizes_comp (realizes_parentProgram_slice a b i) (realizes_stampEncoding (parentTemplate s v t))

private lemma concatBits_eq_addCases {n m : ℕ} (x : Bits n) (y : Bits m) :
    concatBits x y = Fin.addCases x y := by
  unfold concatBits
  rw [← List.ofFn_fin_append]
  exact word_ofFn _

private def pruneBits {L : ℕ} (I : PruningFamily) (h : Bits L) (r : Bits (I.randomLength L)) :
    Bits (I.outputLength L) := (I.implementation L).eval (Fin.addCases h r)

private lemma realizes_pruneBits {L : ℕ} (I : PruningFamily) (r : Bits (I.randomLength L)) :
    Realizes (fun h : Bits L => pruneBits I h r) (I.randomLength L+(I.implementation L).size) := by
  have h := realizes_comp (realizes_join (realizes_wire id) (realizes_fixedVector L r))
    (show Realizes (I.implementation L).eval (I.implementation L).size from ⟨_,le_rfl,fun _ => rfl⟩)
  have he : Realizes (fun x : Bits L => pruneBits I x r) _ := h
  simpa only [Nat.zero_add] using he

private lemma pruneBits_run {L : ℕ} (I : PruningFamily) (h : Bits L) (r : Bits (I.randomLength L)) :
    List.ofFn (pruneBits I h r) = I.run L h r := by rw [PruningFamily.run,concatBits_eq_addCases]; rfl

private def pruneDesc {L : ℕ} (I : PruningFamily) (h : Bits L) (r : Bits (I.randomLength L)) : Description :=
  (decode (List.ofFn (pruneBits I h r))).getD nullDescription

private lemma pruneDesc_spec {s v t : ℕ} (I : PruningFamily) (hI : I.Prunes)
    (a b : Fin t → Bits (paddedWidth s)) (r : Bits (I.randomLength (parentLength s v t))) :
    let D := pruneDesc I (parentEncoding v a b) r
    decode (List.ofFn (pruneBits I (parentEncoding v a b) r)) = some D ∧
      ∃ hn : D.inputs = t*v, ∀ x : Bits (t*v),
        D.eval (fun i => x (i.cast hn)) = true → (parentDesc v a b).eval x = true := by
  obtain ⟨d,hd,hn,hsub⟩ := hI _ _ _ (parentEncoding_dec a b) r
  rw [← pruneBits_run] at hd
  have hD : pruneDesc I (parentEncoding v a b) r = d := by simp [pruneDesc,hd]
  subst d
  refine ⟨hd,hn,?_⟩
  intro x hx
  have len : (List.ofFn x).length = t*v := List.length_ofFn
  have he : word (List.ofFn x) (pruneDesc I (parentEncoding v a b) r).inputs = fun i => x (i.cast hn) :=
    funext (fun i => ofFn_getD x (i.cast hn))
  have ht := hsub (List.ofFn x) len (he.symm ▸ hx)
  change (parentDesc v a b).eval (word (List.ofFn x) (t*v)) = true at ht
  rwa [word_ofFn] at ht

private def boolWeight (b : Bool) : ℝ := if b then 1 else 0

private lemma boolWeight_min (b : Bool) : 0 ≤ boolWeight b := by cases b <;> norm_num [boolWeight]
private lemma boolWeight_max (b : Bool) : boolWeight b ≤ 1 := by cases b <;> norm_num [boolWeight]

private def countVotes {X : Type} (tests : List (X → Bool)) (x : X) : ℕ :=
  (tests.map fun f => if f x then 1 else 0).sum

private lemma countVotes_cons {X : Type} (f : X → Bool) (tests : List (X → Bool)) (x : X) :
    countVotes (f::tests) x = (if f x then 1 else 0)+countVotes tests x := rfl

private def voteGap {X Y : Type} (pos : Y → X) (neg : Y → X) (f : X → Bool) (a : Y) : ℝ :=
  boolWeight (f (pos a)) - boolWeight (f (neg a))

private lemma voteGap_abs_le {X Y : Type} (pos neg : Y → X) (f : X → Bool) (a : Y) :
    |voteGap pos neg f a| ≤ 1 := by
  apply abs_le.mpr
  have h₁ := boolWeight_min (f (pos a))
  have h₂ := boolWeight_max (f (pos a))
  have h₃ := boolWeight_min (f (neg a))
  have h₄ := boolWeight_max (f (neg a))
  constructor <;> unfold voteGap <;> linarith

private lemma countVotes_cons_gap {X Y : Type} (pos neg : Y → X) (f : X → Bool)
    (tests : List (X → Bool)) (a : Y) :
    (countVotes (f::tests) (pos a) : ℝ) - countVotes (f::tests) (neg a) =
      ((countVotes tests (pos a) : ℝ) - countVotes tests (neg a)) + voteGap pos neg f a := by
  simp only [countVotes_cons,Nat.cast_add,voteGap,boolWeight]
  cases f (pos a) <;> cases f (neg a) <;> push_cast <;> simp <;> ring

private lemma exp_vote_bound {ε g : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hg : |g| ≤ 1) :
    Real.exp (-(ε/2)*g) ≤ 1 - (ε/2)*g + (ε/2)^2 := by
  have hAbs : |-(ε/2)*g| ≤ ε/2 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ε/2)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ ε/2)
  have hExp := le_abs_self (Real.exp (-(ε/2)*g) - 1 - (-(ε/2)*g))
  have h := Real.abs_exp_sub_one_sub_id_le (hAbs.trans (by linarith))
  have hSq : (-(ε/2)*g)^2 ≤ (ε/2)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ ε/2)])
  linarith

private def votesWeight {X Y : Type} (pos neg : Y → X) (ε : ℝ) (tests : List (X → Bool)) (a : Y) : ℝ :=
  Real.exp (-(ε/2)*((countVotes tests (pos a) : ℝ)-countVotes tests (neg a)))

private lemma sum_weight_step {X Y : Type} [Fintype Y] (pos neg : Y → X) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (tests : List (X → Bool)) (f : X → Bool)
    (hGap : ε*(∑ a, votesWeight pos neg ε tests a) <
      ∑ a, votesWeight pos neg ε tests a * voteGap pos neg f a) :
    (∑ a, votesWeight pos neg ε (f::tests) a) ≤
      (∑ a, votesWeight pos neg ε tests a) * Real.exp (-(ε^2/4)) := by
  let w := votesWeight pos neg ε tests
  have hStep (a : Y) : votesWeight pos neg ε (f::tests) a ≤
      w a*(1 - (ε/2)*voteGap pos neg f a + (ε/2)^2) := by
    unfold votesWeight
    rw [countVotes_cons_gap,mul_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_vote_bound hε hε1 (voteGap_abs_le pos neg f a)) (by positivity)
  have hSum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset Y)) => hStep a)
  have hRewrite : (∑ a, w a * (1 - (ε/2)*voteGap pos neg f a + (ε/2)^2)) =
      (∑ a, w a) - (ε/2)*(∑ a, w a * voteGap pos neg f a) + (ε/2)^2*(∑ a, w a) := by
    calc
      _ = ∑ a, (w a - (ε/2)*(w a * voteGap pos neg f a) + (ε/2)^2*w a) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  rw [hRewrite] at hSum
  refine hSum.trans (le_trans (b := (∑ a, w a) * (1 - ε^2/4)) ?_ ?_)
  · change _ ≤ (∑ a, w a) * (1 - ε^2/4)
    have hG := mul_lt_mul_of_pos_left hGap (by positivity : 0 < ε/2)
    change (ε/2)*(ε*(∑ a, w a)) < _ at hG
    nlinarith only [hG]
  · apply mul_le_mul_of_nonneg_left
    · linarith only [Real.add_one_le_exp (-(ε^2/4))]
    · exact Finset.sum_nonneg (fun a _ => (Real.exp_pos _).le)

private lemma boosting {X Y : Type} [Fintype Y] (pos neg : Y → X) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (Allowed : (X → Bool) → Prop)
    (weak : ∀ w : Y → ℝ, (∀ a, 0 < w a) → ∃ f, Allowed f ∧
      ε*(∑ a, w a) < ∑ a, w a * voteGap pos neg f a) (M : ℕ) :
    ∃ tests : List (X → Bool), tests.length = M ∧ (∀ f ∈ tests, Allowed f) ∧
      (∑ a, votesWeight pos neg ε tests a) ≤ (Fintype.card Y : ℝ) * Real.exp (-(ε^2/4)*M) := by
  induction M with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    simp [votesWeight,countVotes]
  | succ M ih =>
    obtain ⟨tests,hLen,hTests,hSum⟩ := ih
    obtain ⟨f,hF,hGap⟩ := weak (votesWeight pos neg ε tests) (fun _ => Real.exp_pos _)
    refine ⟨f::tests,by simp [hLen],?_,?_⟩
    · simpa only [List.mem_cons,or_imp,forall_and,forall_eq] using ⟨hF,hTests⟩
    calc
      _ ≤ (∑ a, votesWeight pos neg ε tests a) * Real.exp (-(ε^2/4)) :=
        sum_weight_step pos neg hε hε1 tests f hGap
      _ ≤ ((Fintype.card Y : ℝ) * Real.exp (-(ε^2/4)*M)) * Real.exp (-(ε^2/4)) :=
        mul_le_mul_of_nonneg_right hSum (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add]; push_cast; ring_nf

private lemma boosting_separates {X Y : Type} [Fintype Y] (pos neg : Y → X) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (Allowed : (X → Bool) → Prop)
    (weak : ∀ w : Y → ℝ, (∀ a, 0 < w a) → ∃ f, Allowed f ∧
      ε*(∑ a, w a) < ∑ a, w a * voteGap pos neg f a) (M : ℕ)
    (hM : (Fintype.card Y : ℝ) * Real.exp (-(ε^2/4)*M) < 1) :
    ∃ tests : List (X → Bool), tests.length = M ∧ (∀ f ∈ tests, Allowed f) ∧
      ∀ a, countVotes tests (neg a) < countVotes tests (pos a) := by
  obtain ⟨tests,hLen,hTests,hSum⟩ := boosting pos neg hε hε1 Allowed weak M
  refine ⟨tests,hLen,hTests,?_⟩
  intro a
  have hlt : votesWeight pos neg ε tests a < 1 :=
    ((Finset.single_le_sum (f := votesWeight pos neg ε tests) (fun b _ => (Real.exp_pos _).le)
      (Finset.mem_univ a)).trans hSum).trans_lt hM
  unfold votesWeight at hlt
  rw [← Real.exp_zero] at hlt
  have hExp := Real.exp_lt_exp.mp hlt
  have hGap : (countVotes tests (neg a) : ℝ) < countVotes tests (pos a) := by
    by_contra! hle
    have := mul_nonneg (show 0 ≤ -(ε/2) * (-1) by linarith) (sub_nonneg.mpr hle)
    nlinarith only [this,hExp]
  exact_mod_cast hGap

private lemma countVotes_le_length {X : Type} (tests : List (X → Bool)) (x : X) :
    countVotes tests x ≤ tests.length := by
  induction tests with
  | nil => exact le_rfl
  | cons f fs ih =>
    rw [countVotes_cons,List.length_cons]
    cases f x <;> simp <;> omega

private def voteState {n : ℕ} (H : ℕ) (tests : List (Bits n → Bool)) (x : Bits n) : Bits H :=
  fun j => decide (j.val ≤ countVotes tests x)

private lemma realizes_voteState {n S : ℕ} (H : ℕ) (tests : List (Bits n → Bool))
    (hTests : ∀ f ∈ tests, Realizes (scalar f) S) :
    Realizes (voteState H tests) (H+tests.length*(S+4*H)) := by
  induction tests with
  | nil =>
    have h := realizes_fixedVector n (fun j : Fin H => decide (j.val = 0))
    apply realizes_congr (by simpa only [Nat.zero_mul,Nat.add_zero,List.length_nil] using h)
    intro x
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [voteState,countVotes]
  | cons f fs ih =>
    have hState := ih (fun g hg => hTests g (List.mem_cons_of_mem _ hg))
    have hF := hTests f (List.mem_cons_self)
    let step (x : Bits (H+1)) (j : Fin H) : Bool :=
      if x (Fin.natAdd H 0) then x ((⟨j.val-1,by have := j.isLt; omega⟩ : Fin H).castAdd 1)
      else x (j.castAdd 1)
    have hStep : Realizes step (4*H) := by
      have h := realizes_vec_const step 4 (fun j => realizes_ite_bit (Fin.natAdd H 0)
        ((⟨j.val-1,by have := j.isLt; omega⟩ : Fin H).castAdd 1) (j.castAdd 1))
      simpa only [Nat.mul_comm] using h
    have h := realizes_comp (realizes_join hState hF) hStep
    apply realizes_mono (realizes_congr h ?_) (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)
    intro x
    funext j
    have hInit (k : Fin H) : Fin.addCases (voteState H fs x) (scalar f x) (k.castAdd 1) = voteState H fs x k := by simp
    have hBit : Fin.addCases (voteState H fs x) (scalar f x) (Fin.natAdd H 0) = f x := by simp [scalar]
    simp only [Function.comp_apply,step,hInit,hBit,voteState,countVotes_cons]
    apply Bool.eq_iff_iff.mpr
    by_cases hf : f x = true
    · simp only [hf,if_true,decide_eq_true_eq]
      omega
    · simp [hf]

private lemma realizes_votes {n S : ℕ} (tests : List (Bits n → Bool)) (K : ℕ)
    (hTests : ∀ f ∈ tests, Realizes (scalar f) S) :
    Realizes (scalar fun x => decide (K ≤ countVotes tests x))
      ((K+1)+tests.length*(S+4*(K+1))) := by
  have h := realizes_comp (realizes_voteState (K+1) tests hTests)
    (realizes_wire (fun _ : Fin 1 => (⟨K,by omega⟩ : Fin (K+1))))
  have he : Realizes (scalar fun x => decide (K ≤ countVotes tests x)) _ := h
  simpa using he

private structure FinLaw (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

private def expectation {α : Type} [Fintype α] (μ : FinLaw α) (f : α → ℝ) : ℝ :=
  ∑ a, μ.mass a*f a

private lemma expectation_const {α : Type} [Fintype α] (μ : FinLaw α) (c : ℝ) :
    expectation μ (fun _ => c) = c := by rw [expectation, ← Finset.sum_mul, μ.total, one_mul]

private lemma expectation_congr {α : Type} [Fintype α] (μ : FinLaw α) {f g : α → ℝ}
    (h : ∀ a, μ.mass a ≠ 0 → f a = g a) : expectation μ f = expectation μ g := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : μ.mass a = 0
  · simp [he]
  · rw [h a he]

private lemma expectation_le {α : Type} [Fintype α] (μ : FinLaw α) {f g : α → ℝ}
    (h : ∀ a, μ.mass a ≠ 0 → f a ≤ g a) : expectation μ f ≤ expectation μ g := by
  unfold expectation
  apply Finset.sum_le_sum
  intro a _
  by_cases he : μ.mass a = 0
  · simp [he]
  · exact mul_le_mul_of_nonneg_left (h a he) (μ.nonneg a)

private lemma expectation_add {α : Type} [Fintype α] (μ : FinLaw α) (f g : α → ℝ) :
    expectation μ (fun x => f x + g x) = expectation μ f + expectation μ g := by
  simp only [expectation,mul_add,Finset.sum_add_distrib]

private lemma expectation_sub {α : Type} [Fintype α] (μ : FinLaw α) (f g : α → ℝ) :
    expectation μ (fun x => f x - g x) = expectation μ f - expectation μ g := by
  simp only [expectation,mul_sub,Finset.sum_sub_distrib]

private lemma expectation_swap {α β : Type} [Fintype α] [Fintype β]
    (μ : FinLaw α) (ν : FinLaw β) (f : α → β → ℝ) :
    expectation μ (fun x => expectation ν (f x)) = expectation ν (fun y => expectation μ (fun x => f x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

private def productLaw {α β : Type} [Fintype α] [Fintype β] (μ : FinLaw α) (ν : FinLaw β) : FinLaw (α×β) where
  mass p := μ.mass p.1*ν.mass p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  total := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,ν.total,mul_one,μ.total]

private lemma expectation_product {α β : Type} [Fintype α] [Fintype β] (μ : FinLaw α) (ν : FinLaw β)
    (f : α×β → ℝ) : expectation (productLaw μ ν) f = expectation μ (fun a => expectation ν (fun b => f (a,b))) := by
  unfold expectation
  rw [Fintype.sum_prod_type]
  simp only [productLaw,mul_assoc,Finset.mul_sum]

private def piLaw {ι : Type} {α : ι → Type} [Fintype ι] [∀ i, Fintype (α i)] [DecidableEq ι]
    (μ : ∀ i, FinLaw (α i)) : FinLaw (∀ i, α i) where
  mass x := ∏ i, (μ i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (α i))) (fun i x => (μ i).mass x)
    simpa only [Fintype.piFinset_univ,(μ _).total,Finset.prod_const_one,eq_comm] using h

private def uniformLaw (α : Type) [Fintype α] [Nonempty α] : FinLaw α where
  mass _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul, Fintype.card_ne_zero]

private lemma expect_pi_split {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → FinLaw α) (i : ι) (f : (ι → α) → ℝ) :
    expectation (piLaw μ) f = expectation (piLaw (fun j : {j // j ≠ i} => μ j.val))
      (fun x => expectation (μ i) (fun a => f ((Equiv.funSplitAt i α).symm (a,x)))) := by
  let e := Equiv.funSplitAt i α
  have h := Fintype.sum_equiv e (fun x => (∏ j, (μ j).mass (x j))*f x)
    (fun p => ((μ i).mass p.1 * ∏ j : {j // j ≠ i}, (μ j.val).mass (p.2 j)) * f (e.symm p))
    (by
      intro x
      have hp (j : ι) : j ∈ (Finset.univ : Finset ι) \ {i} ↔ j ≠ i := by simp
      rw [Finset.prod_eq_mul_prod_sdiff_singleton i (fun j => (μ j).mass (x j)) (by simp),
        Finset.prod_subtype (F := inferInstance) _ hp]
      rw [Equiv.symm_apply_apply]
      rfl)
  unfold expectation
  simp only [piLaw]
  rw [h,Fintype.sum_prod_type_right]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

private lemma splitAt_same {ι α : Type} [DecidableEq ι] (i : ι) (a : α) (x : {j // j ≠ i} → α) :
    (Equiv.funSplitAt i α).symm (a,x) i = a := by simp

private lemma splitAt_other {ι α : Type} [DecidableEq ι] (i : ι) (a : α) (x : {j // j ≠ i} → α)
    (j : ι) (hj : j ≠ i) : (Equiv.funSplitAt i α).symm (a,x) j = x ⟨j,hj⟩ := by
  simp [Equiv.funSplitAt_symm_apply,hj]

private lemma piLaw_coord {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → FinLaw α) (i : ι) (f : α → ℝ) :
    expectation (piLaw μ) (fun x => f (x i)) = expectation (μ i) f := by
  rw [expect_pi_split (f := fun (x : ι → α) => f (x i)) μ i]
  simp only [splitAt_same,expectation_const]

private lemma hybrid_one {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ ν : ι → FinLaw α) (i : ι) (f : (ι → α) → ℝ) (ε : ℝ)
    (hEqual : ∀ j, j ≠ i → μ j = ν j)
    (hGap : ∀ x, (∏ j : {j // j ≠ i}, (μ j.val).mass (x j)) ≠ 0 →
      |expectation (μ i) (fun a => f ((Equiv.funSplitAt i α).symm (a,x))) -
        expectation (ν i) (fun a => f ((Equiv.funSplitAt i α).symm (a,x)))| ≤ ε) :
    |expectation (piLaw μ) f - expectation (piLaw ν) f| ≤ ε := by
  have hμν : (fun j : {j // j ≠ i} => μ j.val) = fun j => ν j.val :=
    funext (fun j => hEqual j.val j.property)
  rw [expect_pi_split μ i,expect_pi_split ν i,← hμν,← expectation_sub]
  rw [abs_le]
  constructor
  · rw [← expectation_const (piLaw (fun j : {j // j ≠ i} => μ j.val)) (-ε)]
    apply expectation_le
    intro x hx
    exact (abs_le.mp (hGap x hx)).1
  · rw [← expectation_const (piLaw (fun j : {j // j ≠ i} => μ j.val)) ε]
    apply expectation_le
    intro x hx
    exact (abs_le.mp (hGap x hx)).2

private def expectation_inl {α β : Type} [Fintype α] [Fintype β]
    (μ : FinLaw α) : FinLaw (α ⊕ β) where
  mass := Sum.elim μ.mass (fun _ => 0)
  nonneg := Sum.rec μ.nonneg (by simp)
  total := by simp [Fintype.sum_sum_type,μ.total]

private def expectation_inr {α β : Type} [Fintype α] [Fintype β]
    (ν : FinLaw β) : FinLaw (α ⊕ β) where
  mass := Sum.elim (fun _ => 0) ν.mass
  nonneg := Sum.rec (by simp) ν.nonneg
  total := by simp [Fintype.sum_sum_type,ν.total]

private lemma expect_inl {α β : Type} [Fintype α] [Fintype β]
    (μ : FinLaw α) (f : α ⊕ β → ℝ) :
    expectation (expectation_inl μ) f = expectation μ (fun a => f (.inl a)) := by
  simp [expectation,Fintype.sum_sum_type,expectation_inl]

private lemma expect_inr {α β : Type} [Fintype α] [Fintype β]
    (ν : FinLaw β) (f : α ⊕ β → ℝ) :
    expectation (expectation_inr ν) f = expectation ν (fun b => f (.inr b)) := by
  simp [expectation,Fintype.sum_sum_type,expectation_inr]

private def lawProfile {ι α : Type} [Fintype α] [DecidableEq ι] (μ ν : FinLaw α) (S : Finset ι) (i : ι) :=
  if i ∈ S then ν else μ

private lemma hybrid_finset {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ ν : FinLaw α) (S : Finset ι) (f : (ι → α) → ℝ) (ε : ℝ)
    (hGap : ∀ i ∈ S, ∀ x,
      |expectation ν (fun a => f ((Equiv.funSplitAt i α).symm (a,x))) -
        expectation μ (fun a => f ((Equiv.funSplitAt i α).symm (a,x)))| ≤ ε) :
    |expectation (piLaw (lawProfile μ ν S)) f - expectation (piLaw (fun _ : ι => μ)) f| ≤ S.card*ε := by
  induction S using Finset.induction_on with
  | empty =>
    have he : lawProfile μ ν (∅ : Finset ι) = fun _ => μ := funext (fun j => by simp [lawProfile])
    simp [he]
  | @insert i S hi ih =>
    have h := hybrid_one (lawProfile μ ν (insert i S)) (lawProfile μ ν S) i f ε (by
      intro j hj
      simp [lawProfile,Finset.mem_insert,hj]) (by
      intro x _
      simpa only [lawProfile,Finset.mem_insert_self,if_true,hi,if_false] using hGap i (Finset.mem_insert_self i S) x)
    have h' := ih (fun j hj => hGap j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (le_trans ?_ (add_le_add h h')) |>.trans_eq (add_comm _ _)
    have he : expectation (piLaw (lawProfile μ ν (insert i S))) f - expectation (piLaw (fun _ : ι => μ)) f =
      (expectation (piLaw (lawProfile μ ν (insert i S))) f - expectation (piLaw (lawProfile μ ν S)) f) +
      (expectation (piLaw (lawProfile μ ν S)) f - expectation (piLaw (fun _ : ι => μ)) f) := by ring
    rw [he]
    exact abs_add_le _ _

private lemma expectation_pi_support {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → FinLaw α) (x : ι → α) (h : (piLaw μ).mass x ≠ 0) (i : ι) : (μ i).mass (x i) ≠ 0 := by
  intro hi
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

private lemma expect_pi_inl {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι]
    (μ : ι → FinLaw α) (f : (ι → α ⊕ β) → ℝ) :
    expectation (piLaw (fun i => expectation_inl (μ i))) f =
      expectation (piLaw μ) (fun x => f (fun i => Sum.inl (x i))) := by
  classical
  let F (x : ι → α) (i : ι) : α ⊕ β := Sum.inl (x i)
  have hinj : Function.Injective F := by
    intro x y h
    funext i
    exact Sum.inl.inj (congrFun h i)
  let Q (x : ι → α ⊕ β) : ℝ := (∏ i, (expectation_inl (μ i)).mass (x i))*f x
  change (∑ x, Q x) = ∑ x, (∏ i, (μ i).mass (x i))*f (F x)
  rw [← Finset.sum_subset (show Finset.univ.image F ⊆ Finset.univ by simp) (f := Q) ?_,
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  · rfl
  · intro x _ hx
    have h : ∃ i b, x i = Sum.inr b := by
      by_contra! h
      have h' (i : ι) : ∃ a, Sum.inl a = x i := by
        cases he : x i with
        | inl a => exact ⟨a,rfl⟩
        | inr b => exact (h i b he).elim
      choose a ha using h'
      exact hx (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,funext ha⟩)
    obtain ⟨i,b,hb⟩ := h
    have h0 : ∏ i, (expectation_inl (μ i)).mass (x i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hb]
      rfl
    simp [Q,h0]

private def fieldOfBool (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma fieldOfBool_decode (y : ZMod 2) (b : Bool) :
    decide (y = 1) = b ↔ y = fieldOfBool b := by decide +revert

private lemma field_two_cases : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide

private lemma block_span_iff {v : ℕ} (x p q : Fin v → ZMod 2) :
    x-p ∈ Submodule.span (ZMod 2) {q-p} ↔ x=p ∨ x=q := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k,hk⟩
    rcases field_two_cases k with rfl | rfl
    · exact Or.inl (sub_eq_zero.mp (by simpa only [zero_smul] using hk.symm))
    · rw [one_smul] at hk
      exact Or.inr (sub_left_inj.mp hk.symm)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private def fieldBlock {t v : ℕ} (i : Fin t) :
    (Fin (t*v) → ZMod 2) →ₗ[ZMod 2] (Fin v → ZMod 2) where
  toFun x k := x (finProdFinEquiv (i,k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A product of singleton and two-point regions is an affine coset over `ZMod 2`. -/
private lemma pickedRegion_affine {t v : ℕ} (p q : Fin t → Bits v) :
    ∃ (b : Fin (t*v) → ZMod 2) (V : Submodule (ZMod 2) (Fin (t*v) → ZMod 2)),
      ∀ x : Fin (t*v) → ZMod 2, pickedRegion p q (fun j => decide (x j = 1)) ↔ x-b ∈ V := by
  let b : Fin (t*v) → ZMod 2 := fieldOfBool ∘ pickPoint p q (fun _ => false)
  let line (i : Fin t) := Submodule.span (ZMod 2) { (fieldOfBool ∘ q i) - (fieldOfBool ∘ p i) }
  let V := ⨅ i, (line i).comap (fieldBlock i)
  refine ⟨b,V,fun x => ?_⟩
  simp only [V, line, Submodule.mem_iInf, Submodule.mem_comap, pickedRegion]
  apply forall_congr'
  intro i
  have hb : fieldBlock i (x-b) = fieldBlock i x - (fieldOfBool ∘ p i) := by
    funext k
    change x (finProdFinEquiv (i,k)) - fieldOfBool (pickPoint p q (fun _ => false) (finProdFinEquiv (i,k))) = _
    simp [pickPoint,fieldBlock]
  rw [hb, block_span_iff]
  simp only [fieldOfBool_decode, funext_iff, fieldBlock, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]

private abbrev PosSource (s v : ℕ) := {h : Bits (paddedWidth s) // YesSource s v h}
private abbrev NegSource (s v : ℕ) := {h : Bits (paddedWidth s) // NoSource s v h}
private abbrev Partner (s v : ℕ) := PosSource s v ⊕ NegSource s v

private def partnerBits {s v : ℕ} : Partner s v → Bits (paddedWidth s) := Sum.elim Subtype.val Subtype.val

private def regionPartner {s v t : ℕ} (a : Fin t → PosSource s v) (b : Fin t → Partner s v)
    (j : ℕ) (i : Fin t) : Bits v :=
  if i.val < j then (b i).elim sourceWitness (fun _ => sourceWitness (a i)) else sourceWitness (a i)

private def experimentDesc {s v t : ℕ} (I : PruningFamily) (a : Fin t → PosSource s v)
    (b : Fin t → Partner s v) (r : Bits (I.randomLength (parentLength s v t))) : Description :=
  pruneDesc I (parentEncoding v (fun i => (a i).val) (fun i => partnerBits (b i))) r

private def experimentEvent {s v t : ℕ} (I : PruningFamily) (a : Fin t → PosSource s v)
    (b : Fin t → Partner s v) (r : Bits (I.randomLength (parentLength s v t))) (j : ℕ) : Prop :=
  ∃! x : Bits (t*v), (experimentDesc I a b r).eval (word (List.ofFn x) _) = true ∧
    pickedRegion (fun i => sourceWitness (a i)) (regionPartner a b j) x

private def experimentValue {s v t : ℕ} (I : PruningFamily) (a : Fin t → PosSource s v)
    (b : Fin t → Partner s v) (r : Bits (I.randomLength (parentLength s v t))) (j : ℕ) : ℝ := by
  classical
  exact boolWeight (decide (experimentEvent I a b r j))

private lemma word_cast {n m : ℕ} (h : n = m) (x : Bits m) :
    word (List.ofFn x) n = fun i => x (i.cast h) := by subst m; exact word_ofFn x

private lemma parentDesc_mixed {s v t : ℕ} (a : Fin t → PosSource s v) (b : Fin t → Partner s v)
    (j : ℕ) (hb : ∀ i : Fin t, j ≤ i.val → (b i).isRight = true) (x : Bits (t*v)) :
    (parentDesc v (fun i => (a i).val) (fun i => partnerBits (b i))).eval x = true ↔
      pickedRegion (fun i => sourceWitness (a i)) (regionPartner a b j) x := by
  rw [parentDesc_eval]
  unfold pickedRegion
  apply forall_congr'
  intro i
  dsimp only
  rw [sourceWitness_spec]
  cases he : b i with
  | inl E =>
    have hi : i.val < j := by
      by_contra hi
      have h := hb i (Nat.le_of_not_gt hi)
      simp [he] at h
    simp only [regionPartner,hi,if_true,he,Sum.elim_inl,partnerBits,sourceWitness_spec]
  | inr E =>
    simp [regionPartner,partnerBits,he,sourceEval_none E.val E.property]

private lemma parentDesc_affine {s v t : ℕ} (a : Fin t → PosSource s v) (b : Fin t → Partner s v)
    (j : ℕ) (hb : ∀ i : Fin t, j ≤ i.val → (b i).isRight = true) :
    (parentDesc v (fun i => (a i).val) (fun i => partnerBits (b i))).Affine := by
  obtain ⟨x,V,h⟩ := pickedRegion_affine (fun i => sourceWitness (a i)) (regionPartner a b j)
  refine ⟨x,V,?_⟩
  intro u
  exact (parentDesc_mixed a b j hb _).trans (h u)

private lemma experiment_mixed_event {s v t : ℕ} (I : PruningFamily) (hI : I.Prunes)
    (a : Fin t → PosSource s v) (b : Fin t → Partner s v)
    (r : Bits (I.randomLength (parentLength s v t))) (j : ℕ)
    (hb : ∀ i : Fin t, j ≤ i.val → (b i).isRight = true) :
    experimentEvent I a b r j ↔ (experimentDesc I a b r).sol.card = 1 := by
  have h := pruneDesc_spec I hI (fun i => (a i).val) (fun i => partnerBits (b i)) r
  obtain ⟨_,hn,hsub⟩ := h
  change (experimentDesc I a b r).inputs = t*v at hn
  let D := experimentDesc I a b r
  have hr (x : Bits (t*v)) : D.eval (word (List.ofFn x) D.inputs) = true →
      pickedRegion (fun i => sourceWitness (a i)) (regionPartner a b j) x := by
    rw [word_cast hn]
    exact fun hx => (parentDesc_mixed a b j hb x).mp (hsub x hx)
  rw [Finset.card_eq_one_iff_existsUnique]
  have hEq : experimentEvent I a b r j ↔ ∃! x : Bits (t*v), D.eval (word (List.ofFn x) D.inputs) = true := by
    unfold experimentEvent
    exact existsUnique_congr (fun x => ⟨And.left,fun hx => ⟨hx,hr x hx⟩⟩)
  rw [hEq]
  let e : Bits (t*v) ≃ Bits D.inputs := Equiv.arrowCongr (finCongr hn).symm (Equiv.refl Bool)
  constructor
  · rintro ⟨x,hx,huni⟩
    have he (u : Bits (t*v)) : e u = word (List.ofFn u) D.inputs := by
      rw [word_cast hn]
      rfl
    refine ⟨e x,mem_sol_iff.mpr (by simpa only [he] using hx),?_⟩
    intro u hu
    obtain ⟨y,rfl⟩ := e.surjective u
    apply congrArg e
    apply huni
    simpa only [← he] using (mem_sol_iff.mp hu)
  · rintro ⟨u,hu,hUni⟩
    obtain ⟨x,rfl⟩ := e.surjective u
    have he (u : Bits (t*v)) : e u = word (List.ofFn u) D.inputs := by
      rw [word_cast hn]
      rfl
    refine ⟨x,by simpa only [← he] using mem_sol_iff.mp hu,?_⟩
    intro y hy
    apply e.injective
    exact hUni _ (mem_sol_iff.mpr (by simpa only [he] using hy))

private lemma regionPartner_update {s v t : ℕ} (a : Fin t → PosSource s v)
    (b : Fin t → Partner s v) (j : ℕ) (i : Fin t) (hi : j ≤ i.val) (e : Partner s v) :
    regionPartner a (varyOne i b e) j = regionPartner a b j := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [regionPartner,not_lt.mpr hi]
  · simp [regionPartner,varyOne,Function.update_of_ne hk]

private lemma bindPartner_update {s v t : ℕ} (b : Fin t → Partner s v) (i : Fin t) (e : Partner s v) :
    (fun k => partnerBits (varyOne i b e k)) = varyOne i (fun k => partnerBits (b k)) (partnerBits e) := by
  funext k
  by_cases hk : k = i
  · subst k; simp [varyOne]
  · simp [varyOne, Function.update_of_ne hk]

private def sliceCost (I : PruningFamily) (s v t B Q : ℕ) :=
  let L := parentLength s v t
  parentSliceCost s v t + I.randomLength L + (I.implementation L).size + regionTestCost B t Q

private lemma experiment_slice {s v t B : ℕ} (I : PruningFamily) (hI : I.Prunes)
    (a : Fin t → PosSource s v) (b : Fin t → Partner s v) (j : ℕ) (i : Fin t) (hi : j ≤ i.val)
    (r : Bits (I.randomLength (parentLength s v t))) (A : Circuit (paddedWidth B) 1) (hA : DecidesSAT B t A)
    (hB : regionCap (I.outputLength (parentLength s v t)) v t ≤ B) :
    ∃ C : Circuit (paddedWidth s) 1, C.size ≤ sliceCost I s v t B A.size ∧
      ∀ e : Partner s v, C.accepts (partnerBits e) ↔ experimentEvent I a (varyOne i b e) r j := by
  obtain ⟨T,hT,hTest⟩ := sat_region_test (fun k => sourceWitness (a k)) (regionPartner a b j) hB A hA
  have hPar := realizes_parentEncoding_slice (v := v) (fun k => (a k).val) (fun k => partnerBits (b k)) i
  obtain ⟨D,hD,hEval⟩ := realizes_comp hPar (realizes_pruneBits I r)
  let C := compose D T
  refine ⟨C,?_ ,?_⟩
  · unfold C sliceCost
    rw [compose_size]
    dsimp only
    omega
  · intro e
    have he := pruneDesc_spec I hI (fun k => (a k).val)
      (fun k => partnerBits (varyOne i b e k)) r
    obtain ⟨hDec,hn,_⟩ := he
    change (experimentDesc I a (varyOne i b e) r).inputs = t*v at hn
    have hRead : D.eval (partnerBits e) =
        pruneBits I (parentEncoding v (fun k => (a k).val) (fun k => partnerBits (varyOne i b e k))) r := by
      rw [bindPartner_update]
      exact hEval _
    change (compose D T).eval (partnerBits e) 0 = true ↔ _
    rw [compose_eval,hRead]
    refine (hTest _ _ hDec hn).trans ?_
    rw [← regionPartner_update a b j i hi e]
    unfold experimentEvent
    apply existsUnique_congr
    intro x
    rw [word_cast hn x]
    rfl

private lemma uniform_expect_bool {n : ℕ} (P : Bits n → Prop) [DecidablePred P] :
    expectation (uniformLaw (Bits n)) (fun x => boolWeight (decide (P x))) = uniformProb P := by
  classical
  have he : Fintype.card (Bits n) = 2^n := by simp
  unfold expectation uniformProb uniformLaw
  simp only [boolWeight,decide_eq_true_eq,he,Nat.cast_pow,Nat.cast_ofNat,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv,nsmul_eq_mul,mul_comm]
  congr 1
  ext i
  simp

private lemma experiment_mixed_expectation {s v t : ℕ} (I : PruningFamily) (hI : I.Prunes)
    (p : ℕ → ℝ) (n₀ : ℕ) (hp : GuaranteeFrom I p n₀) (hLen : n₀ ≤ t*v)
    (a : Fin t → PosSource s v) (b : Fin t → Partner s v) (j : ℕ)
    (hb : ∀ i : Fin t, j ≤ i.val → (b i).isRight = true) :
    p (t*v) ≤ expectation (uniformLaw (Bits (I.randomLength (parentLength s v t))))
      (fun r => experimentValue I a b r j) := by
  classical
  let α := fun i : Fin t => (a i).val
  let β := fun i : Fin t => partnerBits (b i)
  have hProb := hp (parentLength s v t) (parentEncoding v α β) (parentDesc v α β)
    (parentEncoding_dec α β) hLen (parentDesc_affine a b j hb)
  refine hProb.trans_eq ?_
  rw [← uniform_expect_bool]
  apply expectation_congr
  intro r _
  unfold experimentValue
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, experiment_mixed_event I hI a b r j hb]
  obtain ⟨hDec,_,_⟩ := pruneDesc_spec I hI α β r
  rw [pruneBits_run] at hDec
  constructor
  · rintro ⟨d,hd,hOne⟩
    rw [hDec] at hd
    exact (congrArg (fun e : Description => e.sol.card) (Option.some.inj hd)).trans hOne
  · intro hOne
    exact ⟨experimentDesc I a b r,hDec,hOne⟩

open scoped Classical

private def flag {t : ℕ} (z : Bits t) (j : ℕ) : Finset (Bits t) :=
  Finset.univ.filter (fun x => ∀ i : Fin t, j ≤ i.val → x i = z i)

private def snocWord {t : ℕ} (b : Bool) : Bits t ↪ Bits (t+1) where
  toFun u := Fin.snoc u b
  inj' := fun _ _ h => (Fin.snoc_injective2 h).1

private def slice {t : ℕ} (T : Finset (Bits (t+1))) (b : Bool) : Finset (Bits t) :=
  Finset.univ.filter (fun u => Fin.snoc u b ∈ T)

private lemma mem_slice {t : ℕ} {T : Finset (Bits (t+1))} {b : Bool} {u : Bits t} :
    u ∈ slice T b ↔ Fin.snoc u b ∈ T := by simp [slice]

private lemma map_slice {t : ℕ} (T : Finset (Bits (t+1))) (b : Bool) :
    (slice T b).map (snocWord b) = T.filter (fun u => u (Fin.last t) = b) := by
  ext x
  simp only [Finset.mem_map, mem_slice, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hu, ?_⟩
    change @Fin.snoc t (fun _ => Bool) u b (Fin.last t) = b
    simp
  · rintro ⟨hx, hb⟩
    refine ⟨Fin.init x, ?_, ?_⟩
    · rwa [← hb, Fin.snoc_init_self]
    · change Fin.snoc (Fin.init x) b = x
      rw [← hb, Fin.snoc_init_self]

private lemma card_slice_sum {t : ℕ} (T : Finset (Bits (t+1))) :
    (slice T false).card + (slice T true).card = T.card := by
  rw [← Finset.card_map (f := snocWord false), map_slice,
    ← Finset.card_map (f := snocWord true) (s := slice T true), map_slice]
  have h : (fun u : Bits (t+1) => u (Fin.last t) = true) =
      (fun u => ¬ u (Fin.last t) = false) := by
    funext u
    apply propext
    cases u (Fin.last t) <;> simp
  simp only [h, Finset.card_filter_add_card_filter_not]

private lemma slice_inter_flag {t j : ℕ} (_hj : j ≤ t) (T : Finset (Bits (t+1)))
    (z : Bits t) (b : Bool) :
    slice (T ∩ flag (Fin.snoc z b) j) b = slice T b ∩ flag z j := by
  ext u
  simp only [mem_slice, Finset.mem_inter, flag, Finset.mem_filter_univ]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i hi
    simpa using h i.castSucc hi
  · intro h i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro _
      simp
    · intro ha
      simpa using h a ha

private lemma inter_flag_last {t j : ℕ} (hj : j ≤ t) (T : Finset (Bits (t+1)))
    (z : Bits t) (b b' : Bool) (hne : b ≠ b') :
    slice (T ∩ flag (Fin.snoc z b) j) b' = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have h := (Finset.mem_filter.mp (Finset.mem_inter.mp (mem_slice.mp hu)).2).2 (Fin.last t)
    (by simpa using hj)
  exact hne (by simpa using h.symm)

private lemma card_inter_flag {t j : ℕ} (hj : j ≤ t) (T : Finset (Bits (t+1)))
    (z : Bits t) (b : Bool) :
    (T ∩ flag (Fin.snoc z b) j).card = (slice T b ∩ flag z j).card := by
  have h := card_slice_sum (T ∩ flag (Fin.snoc z b) j)
  cases b with
  | false =>
      simpa [slice_inter_flag hj, inter_flag_last hj T z false true (by decide)] using h.symm
  | true =>
      simpa [slice_inter_flag hj, inter_flag_last hj T z true false (by decide)] using h.symm

private def flagCount {t : ℕ} (T : Finset (Bits t)) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun z : Bits t => (T ∩ flag z j).card = 1)).card

private lemma flagCount_step {t j : ℕ} (hj : j ≤ t) (T : Finset (Bits (t+1))) :
    flagCount T j = flagCount (slice T false) j + flagCount (slice T true) j := by
  let good : Finset (Bits (t+1)) := Finset.univ.filter (fun z => (T ∩ flag z j).card = 1)
  have hs (b : Bool) : (slice good b).card = flagCount (slice T b) j := by
    congr 1
    ext z
    simp [good, mem_slice, card_inter_flag hj]
  rw [← hs false, ← hs true]
  exact (card_slice_sum good).symm

private lemma flagCount_top {t : ℕ} (T : Finset (Bits t)) :
    flagCount T t = if T.card = 1 then 2^t else 0 := by
  have hflag (z : Bits t) : flag z t = Finset.univ := by
    ext x
    simp only [flag, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    intro i hi
    exact (Nat.not_le_of_lt i.isLt hi).elim
  simp only [flagCount, hflag, Finset.inter_univ]
  split
  · simp [*]
  · simp [*]

private def flagSum {t : ℕ} (T : Finset (Bits t)) : ℕ :=
  ∑ j ∈ Finset.range (t+1), flagCount T j

private lemma flagSum_empty (t : ℕ) : flagSum (∅ : Finset (Bits t)) = 0 := by
  simp [flagSum, flagCount]

private lemma flagSum_step {t : ℕ} (T : Finset (Bits (t+1))) :
    flagSum T = flagSum (slice T false) + flagSum (slice T true) +
      (if T.card = 1 then 2^(t+1) else 0) := by
  unfold flagSum
  rw [Finset.sum_range_succ, flagCount_top, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact flagCount_step (by simpa using hj) T

private lemma flagSum_lt {t : ℕ} (T : Finset (Bits t)) : flagSum T < 2^(t+1) := by
  induction t with
  | zero =>
      simp [flagSum, flagCount_top]
      split <;> decide
  | succ t ih =>
      rw [flagSum_step, pow_succ 2 (t+1)]
      have h₀ := ih (slice T false)
      have h₁ := ih (slice T true)
      split
      · rename_i hc
        have hs := card_slice_sum T
        by_cases hz : (slice T false).card = 0
        · rw [Finset.card_eq_zero.mp hz, flagSum_empty]
          omega
        · have hz' : (slice T true).card = 0 := by omega
          rw [Finset.card_eq_zero.mp hz', flagSum_empty]
          omega
      · omega

private theorem flag_singleton_bound (t : ℕ) (T : Finset (Bits t)) :
    ∑ j ∈ Finset.range (t+1), uniformProb (fun z : Bits t => (T ∩ flag z j).card = 1) < 2 := by
  have h j : uniformProb (fun z : Bits t => (T ∩ flag z j).card = 1) =
      (flagCount T j : ℝ)/(2:ℝ)^t := by
    unfold uniformProb flagCount
    congr 2
    congr 1
    ext z
    simp
  simp only [h]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  change (flagSum T : ℝ)/(2:ℝ)^t < 2
  apply (div_lt_iff₀ (by positivity)).2
  rw [← pow_succ']
  exact_mod_cast flagSum_lt T


private def orient {t : ℕ} {X : Type} (z : Bits t) (a b : Fin t → X) : Fin t → X :=
  fun i => if z i then b i else a i

private lemma orient_eq_self {t : ℕ} {X : Type} (z : Bits t) (a b : Fin t → X) :
    orient z (orient z a b) (orient z b a) = a := by
  funext i
  cases hi : z i <;> simp [orient,hi]

private lemma pickedRegion_orient {t v : ℕ} (p q : Fin t → Bits v)
    (hNe : ∀ i, p i ≠ q i) (z : Bits t) (j : ℕ) (x : Bits (t*v)) :
    pickedRegion (orient z p q) (fun i => if i.val < j then orient z q p i else orient z p q i) x ↔
      ∃ u ∈ flag z j, pickPoint p q u = x := by
  constructor
  · intro hx
    have hAll : pickedRegion p q x := by
      intro i
      have h := hx i
      by_cases hj : i.val < j <;> (cases hz : z i <;> simp [orient,hj,hz,or_comm] at h ⊢) <;> tauto
    obtain ⟨u,_,hu⟩ := (pickedRegion_image p q x).mp hAll
    refine ⟨u,?_ ,hu⟩
    simp only [flag,Finset.mem_filter,Finset.mem_univ,true_and]
    intro i hi
    have h := hx i
    have he : (fun k : Fin v => x (finProdFinEquiv (i,k))) = orient z p q i := by
      simpa only [not_lt.mpr hi,if_false,or_self] using h
    rw [← hu] at he
    cases hz : z i <;> cases hb : u i <;> try rfl
    · exfalso
      apply hNe i
      exact (by simpa [pickPoint,orient,hz,hb] using he.symm)
    · exfalso
      apply hNe i
      simpa [pickPoint,orient,hz,hb] using he
  · rintro ⟨u,hu,rfl⟩ i
    have he := (Finset.mem_filter.mp hu).2
    by_cases hj : i.val < j
    · cases hZ : z i <;> cases hU : u i <;> simp [pickPoint,orient,hj,hZ,hU]
    · have hU := he i (Nat.le_of_not_gt hj)
      cases hZ : z i <;> simp [pickPoint,orient,hj,hZ,hU]

private lemma flag_unique_image {t v : ℕ} (p q : Fin t → Bits v) (hNe : ∀ i, p i ≠ q i)
    (R : Bits (t*v) → Prop) (z : Bits t) (j : ℕ) :
    (∃! x, R x ∧ pickedRegion (orient z p q)
        (fun i => if i.val < j then orient z q p i else orient z p q i) x) ↔
      ∃! u, R (pickPoint p q u) ∧ u ∈ flag z j := by
  have hInj : Function.Injective (pickPoint p q) :=
    fun _ _ h => pickPoint_injOn p q (fun i hp => (hNe i hp).elim) (fun i hp => (hNe i hp).elim) h
  simp only [pickedRegion_orient p q hNe z j]
  constructor
  · rintro ⟨x,⟨hx,u,hu,rfl⟩,hUnique⟩
    refine ⟨u,⟨hx,hu⟩,?_⟩
    rintro w ⟨hw,hm⟩
    exact hInj (hUnique _ ⟨hw,w,hm,rfl⟩)
  · rintro ⟨u,⟨hu,hMem⟩,hUnique⟩
    refine ⟨pickPoint p q u,⟨hu,u,hMem,rfl⟩,?_⟩
    rintro x ⟨hx,w,hw,rfl⟩
    exact congrArg (pickPoint p q) (hUnique w ⟨hx,hw⟩)

set_option maxHeartbeats 1200000 in
private lemma orient_experiment_event {s v t : ℕ} (I : PruningFamily) (a b : Fin t → PosSource s v)
    (hNe : ∀ i, sourceWitness (a i) ≠ sourceWitness (b i))
    (r : Bits (I.randomLength (parentLength s v t))) :
    ∃ T : Finset (Bits t), ∀ (z : Bits t) (j : ℕ),
      experimentEvent I (orient z a b) (fun i => Sum.inl (orient z b a i)) r j ↔
        (T ∩ flag z j).card = 1 := by
  classical
  let p := fun i => sourceWitness (a i)
  let q := fun i => sourceWitness (b i)
  let D := experimentDesc I a (fun i => Sum.inl (b i)) r
  let R := fun x : Bits (t*v) => D.eval (word (List.ofFn x) D.inputs) = true
  refine ⟨Finset.univ.filter (fun u => R (pickPoint p q u)),?_⟩
  intro z j
  have hD : experimentDesc I (orient z a b) (fun i => Sum.inl (orient z b a i)) r = D := by
    let A := fun i : Fin t => (a i).val
    let B := fun i : Fin t => (b i).val
    have he (x y : Fin t → PosSource s v) : (fun i => (orient z x y i).val) =
        orient z (fun i => (x i).val) (fun i => (y i).val) := by
      funext i
      cases hZ : z i <;> simp only [orient,hZ,Bool.false_eq_true,if_false,if_true]
    change pruneDesc I (parentEncoding v (fun i => (orient z a b i).val)
      (fun i => (orient z b a i).val)) r = pruneDesc I (parentEncoding v A B) r
    rw [he,he]
    exact congrArg (fun h => pruneDesc I h r) (parentEncoding_symm (v := v) A B z)
  have hP : (fun i => sourceWitness (orient z a b i)) = orient z p q := by
    funext i
    cases hZ : z i <;> simp [orient,hZ,p,q]
  have hQ : regionPartner (orient z a b) (fun i => Sum.inl (orient z b a i)) j =
      fun i => if i.val < j then orient z q p i else orient z p q i := by
    funext i
    cases hZ : z i <;> simp [regionPartner,orient,p,q,hZ]
  rw [Finset.card_eq_one_iff_existsUnique]
  unfold experimentEvent
  have hEval (x : Bits (t*v)) :
      (experimentDesc I (orient z a b) (fun i => Sum.inl (orient z b a i)) r).eval
        (word (List.ofFn x) _) = D.eval (word (List.ofFn x) _) :=
    congrArg (fun d : Description => d.eval (word (List.ofFn x) d.inputs)) hD
  simp only [hEval,hP,hQ]
  refine (flag_unique_image p q hNe R z j).trans ?_
  exact existsUnique_congr (fun u => by simp [Finset.mem_inter])

private def swapOrient {α : Type} {t : ℕ} (z : Bits t) :
    ((Fin t → α) × (Fin t → α)) ≃ ((Fin t → α) × (Fin t → α)) where
  toFun p := (orient z p.1 p.2,orient z p.2 p.1)
  invFun p := (orient z p.1 p.2,orient z p.2 p.1)
  left_inv p := Prod.ext (orient_eq_self z p.1 p.2) (orient_eq_self z p.2 p.1)
  right_inv p := Prod.ext (orient_eq_self z p.1 p.2) (orient_eq_self z p.2 p.1)

private lemma orient_expectation {α : Type} [Fintype α] {t : ℕ} (μ : FinLaw α) (z : Bits t)
    (f : (Fin t → α) × (Fin t → α) → ℝ) :
    let μt := piLaw (fun _ : Fin t => μ)
    expectation (productLaw μt μt) (fun p => f (swapOrient z p)) = expectation (productLaw μt μt) f := by
  intro μt
  exact Fintype.sum_equiv (swapOrient z) _ _ (by
    intro p
    congr 1
    simp only [productLaw,μt,piLaw,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change μ.mass (p.1 i)*μ.mass (p.2 i) = μ.mass (orient z p.1 p.2 i)*μ.mass (orient z p.2 p.1 i)
    cases hi : z i <;> simp [orient,hi,mul_comm])

private lemma orient_exp_le {s v t : ℕ} (I : PruningFamily) (a b : Fin t → PosSource s v)
    (hNe : ∀ i, sourceWitness (a i) ≠ sourceWitness (b i)) (r : Bits (I.randomLength (parentLength s v t))) :
    expectation (uniformLaw (Fin (t+1))) (fun j => expectation (uniformLaw (Bits t)) (fun z =>
      experimentValue I (orient z a b) (fun i => Sum.inl (orient z b a i)) r j.val)) ≤ 2/((t:ℝ)+1) := by
  classical
  obtain ⟨T,hT⟩ := orient_experiment_event I a b hNe r
  have hh (j : Fin (t+1)) : expectation (uniformLaw (Bits t)) (fun z =>
      experimentValue I (orient z a b) (fun i => Sum.inl (orient z b a i)) r j.val) =
      uniformProb (fun z : Bits t => (T ∩ flag z j.val).card = 1) := by
    rw [← uniform_expect_bool]
    apply expectation_congr
    intro z _
    unfold experimentValue
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,hT]
  simp_rw [hh]
  simp only [expectation,uniformLaw,Fintype.card_fin,Nat.cast_add,Nat.cast_one,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => uniformProb (fun z : Bits t => (T ∩ flag z j).card = 1))]
  rw [div_eq_mul_inv,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (flag_singleton_bound t T).le (by positivity)

private lemma expectation_sum {α ι : Type} [Fintype α] [Fintype ι]
    (μ : FinLaw α) (f : ι → α → ℝ) :
    expectation μ (fun x => ∑ i, f i x) = ∑ i, expectation μ (f i) := by
  simp only [expectation,Finset.mul_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 1200000 in
private lemma reference_collision {s v t : ℕ} [Fintype (PosSource s v)] (μ : FinLaw (PosSource s v))
    (ε : ℝ) (h : ∀ x : Bits v,
      expectation μ (fun a => boolWeight (decide (sourceWitness a = x))) ≤ ε)
    (a : Fin t → PosSource s v) :
    expectation (piLaw (fun _ : Fin t => μ)) (fun b => boolWeight
      (decide (∃ i, sourceWitness (a i) = sourceWitness (b i)))) ≤ t*ε := by
  classical
  calc
    _ ≤ expectation (piLaw (fun _ : Fin t => μ)) (fun b => ∑ i : Fin t,
          boolWeight (decide (sourceWitness (b i) = sourceWitness (a i)))) := by
      apply expectation_le
      intro b _
      by_cases he : ∃ i, sourceWitness (a i) = sourceWitness (b i)
      · obtain ⟨i,hi⟩ := he
        have hWeight : boolWeight (decide (sourceWitness (b i) = sourceWitness (a i))) = 1 := by simp only [hi,decide_true,boolWeight,if_true]
        rw [show boolWeight (decide (∃ i, sourceWitness (a i) = sourceWitness (b i))) = 1 by
          simp [boolWeight,show ∃ i, sourceWitness (a i) = sourceWitness (b i) from ⟨i,hi⟩]]
        let G (k : Fin t) := boolWeight (decide (sourceWitness (b k) = sourceWitness (a k)))
        have hG : G i ≤ ∑ k, G k := Finset.single_le_sum (f := G) (fun k _ => boolWeight_min _) (Finset.mem_univ i)
        show (1:ℝ) ≤ ∑ k, G k
        change G i = 1 at hWeight
        rwa [← hWeight]
      · simpa only [he,decide_false,boolWeight, Bool.false_eq_true,if_false] using
          Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin t))) =>
            boolWeight_min (decide (sourceWitness (b i) = sourceWitness (a i))))
    _ = ∑ i : Fin t, expectation μ (fun b => boolWeight (decide (sourceWitness b = sourceWitness (a i)))) := by
      rw [expectation_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact piLaw_coord (fun _ : Fin t => μ) i
        (fun (x : PosSource s v) => boolWeight (decide (sourceWitness x = sourceWitness (a i))))
    _ ≤ _ := by simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin t))) => h (sourceWitness (a i)))

private lemma reference_value_le_one {s v t : ℕ} (I : PruningFamily) (a : Fin t → PosSource s v)
    (b : Fin t → Partner s v) (r : Bits (I.randomLength (parentLength s v t))) (j : ℕ) :
    experimentValue I a b r j ≤ 1 := boolWeight_max _

private lemma reference_bound {s v t : ℕ} [Fintype (PosSource s v)] (I : PruningFamily)
    (μ : FinLaw (PosSource s v)) (ε : ℝ)
    (hCol : ∀ x : Bits v, expectation μ (fun a => boolWeight (decide (sourceWitness a = x))) ≤ ε) :
    let μt := piLaw (fun _ : Fin t => μ)
    let J := uniformLaw (Fin (t+1))
    let R := uniformLaw (Bits (I.randomLength (parentLength s v t)))
    expectation J (fun j => expectation R (fun r => expectation μt (fun a => expectation μt (fun b =>
      experimentValue I a (fun i => Sum.inl (b i)) r j.val)))) ≤ 2/((t:ℝ)+1) + t*ε := by
  classical
  intro μt J R
  let P := productLaw μt μt
  let Z := uniformLaw (Bits t)
  let F (r : Bits (I.randomLength (parentLength s v t))) (j : Fin (t+1))
      (x : (Fin t → PosSource s v) × (Fin t → PosSource s v)) : ℝ :=
    experimentValue I x.1 (fun i => Sum.inl (x.2 i)) r j.val
  let bad (x : (Fin t → PosSource s v) × (Fin t → PosSource s v)) : ℝ :=
    boolWeight (decide (∃ i, sourceWitness (x.1 i) = sourceWitness (x.2 i)))
  let H := 2/((t:ℝ)+1)
  have hCond (x : (Fin t → PosSource s v) × (Fin t → PosSource s v)) (r : Bits _) :
      expectation J (fun j => expectation Z (fun z => F r j (swapOrient z x))) ≤ H + bad x := by
    by_cases hx : ∃ i, sourceWitness (x.1 i) = sourceWitness (x.2 i)
    · have hOne : expectation J (fun j => expectation Z (fun z => F r j (swapOrient z x))) ≤ 1 := by
        rw [← expectation_const J 1]
        apply expectation_le
        intro j _
        rw [← expectation_const Z 1]
        apply expectation_le
        intro z _
        exact reference_value_le_one _ _ _ _ _
      have hH : 0 ≤ H := by dsimp [H]; positivity
      have hb : bad x = 1 := by simp only [bad,hx,decide_true,boolWeight,if_true]
      rw [hb]
      linarith only [hH,hOne]
    · have hN : ∀ i, sourceWitness (x.1 i) ≠ sourceWitness (x.2 i) := fun i h => hx ⟨i,h⟩
      simpa [bad,hx,H,F,swapOrient,J,Z,boolWeight] using orient_exp_le I x.1 x.2 hN r
  have hAvg (j : Fin (t+1)) (r : Bits (I.randomLength (parentLength s v t))) :
      expectation P (F r j) = expectation P (fun x => expectation Z (fun z => F r j (swapOrient z x))) := by
    rw [expectation_swap P Z, ← expectation_const Z (expectation P (F r j))]
    apply expectation_congr
    intro z _
    symm
    exact orient_expectation μ z _
  calc
    _ = expectation J (fun j => expectation R (fun r => expectation P (F r j))) := by
      simp only [P,F,expectation_product]
    _ = expectation P (fun x => expectation R (fun r => expectation J (fun j => expectation Z (fun z =>
        F r j (swapOrient z x))))) := by
      simp_rw [hAvg, expectation_swap R P]
      rw [expectation_swap J P]
      apply expectation_congr
      intro x _
      exact expectation_swap J R _
    _ ≤ expectation P (fun x => H + bad x) := by
      apply expectation_le
      intro x _
      rw [← expectation_const R (H + bad x)]
      exact expectation_le R (fun r _ => hCond x r)
    _ ≤ _ := by
      rw [expectation_add,expectation_const]
      apply add_le_add (le_refl H)
      rw [expectation_product, ← expectation_const μt (t*ε)]
      exact expectation_le μt (fun a _ => reference_collision μ ε hCol a)

private def HardPair (s v S : ℕ) [Fintype (PosSource s v)] [Fintype (NegSource s v)]
    (μ : FinLaw (PosSource s v)) (ν : FinLaw (NegSource s v)) (ε : ℝ) : Prop :=
  ∀ C : Circuit (paddedWidth s) 1, C.size ≤ S →
    |expectation μ (fun a => boolWeight (C.eval a.val 0)) -
      expectation ν (fun b => boolWeight (C.eval b.val 0))| ≤ ε

private lemma hardPair_collision {s v S : ℕ} [Fintype (PosSource s v)] [Fintype (NegSource s v)]
    (μ : FinLaw (PosSource s v)) (ν : FinLaw (NegSource s v)) (ε : ℝ) (hh : HardPair s v S μ ν ε)
    (hS : v+sourceCost s v ≤ S) (x : Bits v) :
    expectation μ (fun a => boolWeight (decide (sourceWitness a = x))) ≤ ε := by
  classical
  obtain ⟨C,hC,hSem⟩ := sourceEval_fixed s v x
  have hν : expectation ν (fun b => boolWeight (C.eval b.val 0)) = 0 := by
    rw [← expectation_const ν 0]
    apply expectation_congr
    intro b _
    rw [hSem]
    change boolWeight (sourceEval s v (Fin.addCases b.val x)) = 0
    rw [sourceEval_none b.val b.property x]
    rfl
  have hμ : expectation μ (fun a => boolWeight (C.eval a.val 0)) =
      expectation μ (fun a => boolWeight (decide (sourceWitness a = x))) := by
    apply expectation_congr
    intro a _
    rw [hSem]
    congr 1
    apply Bool.eq_iff_iff.mpr
    change sourceEval s v (Fin.addCases a.val x) = true ↔ _
    rw [sourceWitness_spec,decide_eq_true_eq]
    exact eq_comm
  have h := hh C (hC.trans hS)
  rw [hμ,hν,sub_zero] at h
  exact (le_abs_self _).trans h

private lemma hardPair_hybrid {s v t B S : ℕ} [Fintype (PosSource s v)] [Fintype (NegSource s v)]
    (I : PruningFamily) (hI : I.Prunes) (A : Circuit (paddedWidth B) 1) (hA : DecidesSAT B t A)
    (hB : regionCap (I.outputLength (parentLength s v t)) v t ≤ B) (hS : sliceCost I s v t B A.size ≤ S)
    (μ : FinLaw (PosSource s v)) (ν : FinLaw (NegSource s v)) {ε : ℝ} (hh : HardPair s v S μ ν ε)
    (a : Fin t → PosSource s v) (r : Bits (I.randomLength (parentLength s v t))) (j : ℕ)
    (inactive : Finset (Fin t)) (hInactive : ∀ i ∈ inactive, j ≤ i.val) :
    |expectation (piLaw (lawProfile (expectation_inl μ) (expectation_inr ν) inactive))
        (fun b => experimentValue I a b r j) -
      expectation (piLaw (fun _ : Fin t => expectation_inl μ)) (fun b => experimentValue I a b r j)| ≤ inactive.card*ε := by
  apply hybrid_finset
  intro i hi context
  let e := Equiv.funSplitAt i (Partner s v)
  let fixed := e.symm (Sum.inl (a i),context)
  obtain ⟨C,hC,hEval⟩ := experiment_slice I hI a fixed j i (hInactive i hi) r A hA hB
  have hCtx (x : Partner s v) : e.symm (x,context) = varyOne i fixed x := by
    funext k
    by_cases hk : k = i
    · subst k; simp [e,varyOne]
    · simp [e,fixed,varyOne,Function.update_of_ne hk,splitAt_other _ _ _ _ hk]
  have hValue (x : Partner s v) : experimentValue I a (e.symm (x,context)) r j = boolWeight (C.eval (partnerBits x) 0) := by
    unfold experimentValue
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,hCtx]
    exact (hEval x).symm
  have hhValue (x : Partner s v) : experimentValue I a
      ((Equiv.funSplitAt i (Partner s v)).symm (x,context)) r j = boolWeight (C.eval (partnerBits x) 0) := hValue x
  simp only [expect_inr,expect_inl,hhValue]
  change |expectation ν (fun b => boolWeight (C.eval b.val 0)) -
    expectation μ (fun a => boolWeight (C.eval a.val 0))| ≤ ε
  rw [abs_sub_comm]
  exact hh C (hC.trans hS)

private lemma no_hardPair {s v t B S : ℕ} [Fintype (PosSource s v)] [Fintype (NegSource s v)]
    (I : PruningFamily) (hI : I.Prunes) (p : ℕ → ℝ) (n₀ : ℕ) (hp : GuaranteeFrom I p n₀)
    (hN : n₀ ≤ t*v) (A : Circuit (paddedWidth B) 1) (hA : DecidesSAT B t A)
    (hB : regionCap (I.outputLength (parentLength s v t)) v t ≤ B)
    (hS : sliceCost I s v t B A.size ≤ S) (hS' : v+sourceCost s v ≤ S) (ε : ℝ) (hε : 0 ≤ ε)
    (hGap : 2/((t:ℝ)+1) + 2*t*ε < p (t*v)) :
    ¬ ∃ μ ν, HardPair s v S μ ν ε := by
  classical
  rintro ⟨μ,ν,hh⟩
  let J := uniformLaw (Fin (t+1))
  let R := uniformLaw (Bits (I.randomLength (parentLength s v t)))
  let μt := piLaw (fun _ : Fin t => μ)
  let inactive (j : Fin (t+1)) := (Finset.univ : Finset (Fin t)).filter fun i => j.val ≤ i.val
  let mixed (j : Fin (t+1)) := piLaw (lawProfile (expectation_inl μ) (expectation_inr ν) (inactive j))
  let baseLaw : FinLaw (Fin t → Partner s v) := piLaw (fun _ : Fin t => expectation_inl μ)
  let mixVal := expectation J (fun j => expectation R (fun r => expectation μt (fun a => expectation (mixed j) (fun b =>
    experimentValue I a b r j.val))))
  let refVal := expectation J (fun j => expectation R (fun r => expectation μt (fun a => expectation baseLaw (fun b =>
    experimentValue I a b r j.val))))
  have hMix : p (t*v) ≤ mixVal := by
    rw [← expectation_const J (p (t*v))]
    apply expectation_le
    intro j _
    rw [expectation_swap R μt,← expectation_const μt (p (t*v))]
    apply expectation_le
    intro a _
    rw [expectation_swap R (mixed j),← expectation_const (mixed j) (p (t*v))]
    apply expectation_le
    intro b hmass
    apply experiment_mixed_expectation I hI p n₀ hp hN a b j.val
    intro i hi
    have hμ := expectation_pi_support
      (lawProfile (expectation_inl μ) (expectation_inr ν) (inactive j)) b hmass i
    have hIn : i ∈ inactive j := by simp [inactive,hi]
    simp only [lawProfile,hIn,if_true] at hμ
    cases he : b i with
    | inl y => exact False.elim (hμ (by rw [he];rfl))
    | inr y => simp
  have hHy : mixVal - refVal ≤ t*ε := by
    dsimp only [mixVal,refVal]
    simp_rw [← expectation_sub]
    rw [← expectation_const J (t*ε)]
    apply expectation_le
    intro j _
    rw [← expectation_const R (t*ε)]
    apply expectation_le
    intro r _
    rw [← expectation_const μt (t*ε)]
    apply expectation_le
    intro a _
    have hInactive : ∀ i ∈ inactive j, j.val ≤ i.val := fun i hi => (Finset.mem_filter.mp hi).2
    have h := hardPair_hybrid I hI A hA hB hS μ ν hh a r j.val (inactive j) hInactive
    have hc : (inactive j).card ≤ t := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin t)) (fun i => j.val ≤ i.val)
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hε))
  have hRef : refVal ≤ 2/((t:ℝ)+1)+t*ε := by
    have hCol := hardPair_collision μ ν ε hh hS'
    simpa only [refVal,baseLaw,expect_pi_inl] using reference_bound I μ ε hCol (t := t)
  linarith

private def leftMarginal {Y N : Type} [Fintype Y] [Fintype N] (w : Y×N → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hW : 0 < ∑ p, w p) : FinLaw Y where
  mass y := (∑ n, w (y,n))/(∑ p, w p)
  nonneg y := div_nonneg (Finset.sum_nonneg (fun n _ => hw (y,n))) hW.le
  total := by rw [← Finset.sum_div,← Fintype.sum_prod_type w,div_self hW.ne']

private def rightMarginal {Y N : Type} [Fintype Y] [Fintype N] (w : Y×N → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hW : 0 < ∑ p, w p) : FinLaw N where
  mass n := (∑ y, w (y,n))/(∑ p, w p)
  nonneg n := div_nonneg (Finset.sum_nonneg (fun y _ => hw (y,n))) hW.le
  total := by rw [← Finset.sum_div,← Fintype.sum_prod_type_right w,div_self hW.ne']

private lemma marginal_difference {X Y N : Type} [Fintype Y] [Fintype N] (pos : Y → X) (neg : N → X)
    (w : Y×N → ℝ) (hw : ∀ p, 0 ≤ w p) (hW : 0 < ∑ p, w p) (f : X → Bool) :
    (∑ p, w p)*(expectation (leftMarginal w hw hW) (fun y => boolWeight (f (pos y))) -
      expectation (rightMarginal w hw hW) (fun n => boolWeight (f (neg n)))) =
        ∑ p, w p * voteGap (fun p : Y×N => pos p.1) (fun p => neg p.2) f p := by
  have hl : (∑ p, w p)*expectation (leftMarginal w hw hW) (fun y => boolWeight (f (pos y))) =
      ∑ p : Y×N, w p * boolWeight (f (pos p.1)) := by
    rw [Fintype.sum_prod_type (fun p : Y×N => w p * boolWeight (f (pos p.1)))]
    simp only [expectation,leftMarginal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul]
    field_simp
  have hr : (∑ p, w p)*expectation (rightMarginal w hw hW) (fun n => boolWeight (f (neg n))) =
      ∑ p : Y×N, w p * boolWeight (f (neg p.2)) := by
    rw [Fintype.sum_prod_type_right (fun p : Y×N => w p * boolWeight (f (neg p.2)))]
    simp only [expectation,rightMarginal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Finset.sum_mul]
    field_simp
  rw [mul_sub,hl,hr,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p _ => (mul_sub _ _ _).symm)

private lemma voteGap_not {X Y : Type} (p n : Y → X) (f : X → Bool) (a : Y) :
    voteGap p n (fun x => !f x) a = -voteGap p n f a := by
  unfold voteGap boolWeight
  cases hP : f (p a) <;> cases hN : f (n a) <;> norm_num [hP,hN]

private lemma no_hardPair_positive {s v S : ℕ} [Fintype (PosSource s v)] [Fintype (NegSource s v)]
    [Nonempty (PosSource s v)] [Nonempty (NegSource s v)] (ε : ℝ)
    (hHard : ¬ ∃ μ ν, HardPair s v S μ ν ε)
    (w : PosSource s v × NegSource s v → ℝ) (hw : ∀ p, 0 < w p) :
    ∃ f : Bits (paddedWidth s) → Bool, Realizes (scalar f) (S+1) ∧
      ε*(∑ p, w p) < ∑ p, w p * voteGap (fun p => p.1.val) (fun p => p.2.val) f p := by
  classical
  have hTot : 0 < ∑ p, w p := Finset.sum_pos (fun p _ => hw p) Finset.univ_nonempty
  let μ := leftMarginal w (fun p => (hw p).le) hTot
  let ν := rightMarginal w (fun p => (hw p).le) hTot
  have hn : ¬HardPair s v S μ ν ε := fun h => hHard ⟨μ,ν,h⟩
  unfold HardPair at hn
  push Not at hn
  obtain ⟨C,hC,hGap⟩ := hn
  let F := fun h : Bits (paddedWidth s) => C.eval h 0
  have hReal : Realizes (scalar F) S := ⟨C,hC,fun x => funext (fun i => congrArg (C.eval x) (Subsingleton.elim i 0))⟩
  let d := expectation μ (fun a => boolWeight (F a.val)) - expectation ν (fun b => boolWeight (F b.val))
  have hD : ε < |d| := hGap
  have h := marginal_difference (fun y : PosSource s v => y.val) (fun n : NegSource s v => n.val)
    w (fun p => (hw p).le) hTot F
  change (∑ p, w p)*d = _ at h
  by_cases hd : 0 ≤ d
  · refine ⟨F,realizes_mono hReal (by omega),?_⟩
    rw [← h,mul_comm (∑ p, w p)]
    exact mul_lt_mul_of_pos_right (by simpa [abs_of_nonneg hd] using hD) hTot
  · refine ⟨fun x => !F x, realizes_scalar_not hReal,?_⟩
    simp only [voteGap_not,mul_neg,Finset.sum_neg_distrib]
    rw [← h,← mul_neg,mul_comm (∑ p, w p)]
    exact mul_lt_mul_of_pos_right (by simpa [abs_of_neg (lt_of_not_ge hd)] using hD) hTot

private def boostRounds (n : ℕ) (ε : ℝ) : ℕ := ⌈(8*(n:ℝ)+4)/ε^2⌉₊

private lemma boostRounds_mass_bound {n : ℕ} {Y N : Type} [Fintype Y] [Fintype N]
    (y : Y ↪ Bits n) (z : N ↪ Bits n) {ε : ℝ} (hε : 0 < ε) :
    (Fintype.card (Y×N) : ℝ) * Real.exp (-(ε^2/4)*boostRounds n ε) < 1 := by
  have hy : Fintype.card Y ≤ 2^n := by simpa using Fintype.card_le_of_injective y y.injective
  have hz : Fintype.card N ≤ 2^n := by simpa using Fintype.card_le_of_injective z z.injective
  have hCard : (Fintype.card (Y×N) : ℝ) ≤ (2:ℝ)^(n+n) := by
    rw [Fintype.card_prod,pow_add, ← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow,← Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul hy hz
  have hPow : (2:ℝ)^(n+n) ≤ Real.exp ((n:ℝ)+n) := by
    have hTwo : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hTwo (n+n)
    rwa [← Real.exp_nat_mul, Nat.cast_add,mul_one] at h
  have hR : (8*(n:ℝ)+4)/ε^2 ≤ (boostRounds n ε : ℝ) := Nat.le_ceil _
  have hRM := (div_le_iff₀ (sq_pos_of_pos hε)).mp hR
  calc
    _ ≤ Real.exp ((n:ℝ)+n) * Real.exp (-(ε^2/4)*boostRounds n ε) :=
      mul_le_mul_of_nonneg_right (hCard.trans hPow) (Real.exp_pos _).le
    _ < 1 := by
      rw [← Real.exp_add,← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith only [hRM])

private lemma separator_of_no_hardPair {s v S : ℕ} [Fintype (PosSource s v)] [Fintype (NegSource s v)]
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hHard : ¬ ∃ μ ν, HardPair s v S μ ν ε) :
    let M := boostRounds (paddedWidth s) ε
    ∃ C : Circuit (paddedWidth s) 1, SeparatesUnique s v C ∧
      C.size ≤ (M+2)+M*(S+1+4*(M+2)) := by
  classical
  intro M
  by_cases hY : Nonempty (PosSource s v)
  · by_cases hN : Nonempty (NegSource s v)
    · letI := hY
      letI := hN
      let yp (p : PosSource s v × NegSource s v) := p.1.val
      let np (p : PosSource s v × NegSource s v) := p.2.val
      have hSize := boostRounds_mass_bound (⟨Subtype.val,Subtype.val_injective⟩ : PosSource s v ↪ Bits (paddedWidth s))
        (⟨Subtype.val,Subtype.val_injective⟩ : NegSource s v ↪ Bits (paddedWidth s)) hε
      obtain ⟨tests,hlen,hTests,hgap⟩ := boosting_separates yp np hε hε1
        (fun f => Realizes (scalar f) (S+1)) (no_hardPair_positive ε hHard) M hSize
      let negatives := (Finset.univ : Finset (NegSource s v)).image (fun y => countVotes tests y.val)
      let K := negatives.sup id + 1
      have hK : K ≤ M+1 := by
        refine Nat.add_le_add_right (Finset.sup_le ?_) 1
        intro k hk
        obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hk
        exact hlen ▸ countVotes_le_length tests n.val
      obtain ⟨C,hC,hEval⟩ := realizes_votes tests K hTests
      refine ⟨C,?_,?_⟩
      · intro x d hdec hle
        simp only [Circuit.accepts,hEval,scalar,decide_eq_true_eq]
        constructor
        · intro hy
          let y : PosSource s v := ⟨x,d,hdec,hle,hy⟩
          have hNonempty : negatives.Nonempty := ⟨_,Finset.mem_image.mpr ⟨Classical.choice hN,Finset.mem_univ _,rfl⟩⟩
          obtain ⟨k,hk,hEq⟩ := Finset.exists_mem_eq_sup negatives hNonempty id
          obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hk
          have h := hgap (y,n)
          change countVotes tests n.val < countVotes tests x at h
          unfold K
          rw [hEq]
          exact h
        · intro hn h
          have hb : countVotes tests x ∈ negatives := Finset.mem_image.mpr ⟨⟨x,d,hdec,hle,hn⟩,Finset.mem_univ _,rfl⟩
          have hh : countVotes tests x ≤ negatives.sup id := Finset.le_sup (f := id) hb
          change negatives.sup id + 1 ≤ _ at h
          omega
      · refine hC.trans ?_
        rw [hlen]
        have hk1 : K+1 ≤ M+2 := by omega
        exact Nat.add_le_add hk1 (Nat.mul_le_mul_left M
          (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hk1) (S+1)))
    · obtain ⟨C,hC,hEval⟩ := realizes_const (paddedWidth s) true
      refine ⟨C,?_,by omega⟩
      intro x d hd hle
      exact ⟨fun _ => by simp [Circuit.accepts,hEval,scalar],fun h _ => hN ⟨⟨x,d,hd,hle,h⟩⟩⟩
  · obtain ⟨C,hC,hEval⟩ := realizes_const (paddedWidth s) false
    refine ⟨C,?_,by omega⟩
    intro x d hd hle
    exact ⟨fun h => (hY ⟨⟨x,d,hd,hle,h⟩⟩).elim,fun _ => by simp [Circuit.accepts,hEval,scalar]⟩

private abbrev LengthArgs := ℕ × ℕ × ℕ
private def lengthBase (x : LengthArgs) := x.1+x.2.1+x.2.2+2

private lemma lengthBase_pos (x : LengthArgs) : 1 ≤ lengthBase x := by unfold lengthBase; omega

private lemma gateIndex_card (s : ℕ) : Fintype.card (GateIndex s) = 2+(s+1)+2*(s+1)*(s+1) := by
  simp [GateIndex]
  ring

private lemma polynomialBound_comp {X Y : Type} {Bx : X → ℕ} {By f : Y → ℕ}
    (h : polynomialBound By f) (g : X → Y) (hg : polynomialBound Bx (By ∘ g)) :
    polynomialBound Bx (f ∘ g) := by
  obtain ⟨c,k,hk⟩ := h
  exact polynomialBound_le (polynomialBound_mul (polynomialBound_const _ c) (polynomialBound_power hg k))
    (fun x => hk (g x))

private lemma polynomialBound_positive {X : Type} {base f : X → ℕ} (h : polynomialBound base f) :
    ∃ c k : ℕ, 1 ≤ c ∧ ∀ x, f x ≤ c*(base x)^k := by
  obtain ⟨c,k,hk⟩ := h
  exact ⟨c+1,k,by omega,fun x => (hk x).trans (Nat.mul_le_mul_right _ (by omega))⟩

private lemma length_coordinates :
    polynomialBound lengthBase (fun x => x.1) ∧ polynomialBound lengthBase (fun x => x.2.1) ∧
      polynomialBound lengthBase (fun x => x.2.2) := by
  refine ⟨polynomialBound_le (polynomialBound_base _) ?_, polynomialBound_le (polynomialBound_base _) ?_,
    polynomialBound_le (polynomialBound_base _) ?_⟩ <;>
    (intro x; unfold lengthBase; omega)

private lemma fixedCost_polynomial {X : Type} {B s n : X → ℕ} (hB : ∀ x, 1 ≤ B x)
    (hs : polynomialBound B s) (hn : polynomialBound B n) : polynomialBound B (fun x => fixedCost (s x) (n x)) := by
  let add {f g : X → ℕ} := @polynomialBound_add X B f g hB
  let mul {f g : X → ℕ} := @polynomialBound_mul X B f g
  let cn := polynomialBound_const B
  have hs1 := add hs (cn 1)
  have h2s := mul (cn 2) hs
  have hGate : polynomialBound B (fun x => Fintype.card (GateIndex (s x))) := by
    simpa only [gateIndex_card] using add (add (cn 2) hs1) (mul (mul (cn 2) hs1) hs1)
  have hTick : polynomialBound B (fun x => pointerStepCost (s x)) :=
    mul hs1 (add (mul hs1 (add (mul hGate (add h2s (cn 2))) (cn 3))) (cn 1))
  have hTape : polynomialBound B (fun x => tapeGateCost (s x)) :=
    add (mul (mul hs1 hGate) (add h2s (cn 7))) (cn 1)
  have hOut : polynomialBound B (fun x => tapeOutputCost (s x)) :=
    add (mul (mul hs1 hs1) (add h2s (cn 5))) (cn 1)
  have hSt : polynomialBound B (fun x => stateCost (s x) (n x) (s x)) :=
    add (add hn hs) (mul hs (add (add hs1 (mul hs hTick)) (mul (add hn hs) (add hTape (cn 1)))))
  have hKnown : polynomialBound B (fun x => knownCost (s x) (n x) (s x)) :=
    add (add (add hs1 (mul hs hTick)) hSt) hOut
  exact add (mul hs1 (add (add h2s (cn 3)) hKnown)) (cn 1)

private lemma regionCap_polynomial : polynomialBound lengthBase (fun x => regionCap x.1 x.2.1 x.2.2) := by
  obtain ⟨hs,hv,ht⟩ := length_coordinates
  let add {f g : LengthArgs → ℕ} := @polynomialBound_add LengthArgs lengthBase f g lengthBase_pos
  let mul {f g : LengthArgs → ℕ} := @polynomialBound_mul LengthArgs lengthBase f g
  let cn := polynomialBound_const lengthBase
  have htv := mul ht hv
  have hEval := fixedCost_polynomial lengthBase_pos hs htv
  have hCost : polynomialBound lengthBase (fun x => regionCost x.1 x.2.1 x.2.2) :=
    add (add (add htv hEval) (mul (cn 2) ht)) (cn 4)
  exact mul (add (add hs hCost) (cn 1)) (add (mul (cn 2) (add ht (add hs hCost))) (cn 6))

private lemma sourceCost_polynomial : polynomialBound lengthBase (fun x => sourceCost x.1 x.2.1) := by
  obtain ⟨hs,hv,_⟩ := length_coordinates
  let add {f g : LengthArgs → ℕ} := @polynomialBound_add LengthArgs lengthBase f g lengthBase_pos
  let mul {f g : LengthArgs → ℕ} := @polynomialBound_mul LengthArgs lengthBase f g
  let cn := polynomialBound_const lengthBase
  have hEval := fixedCost_polynomial lengthBase_pos hs hv
  exact add (mul (add hv (cn 1)) (add (add (add (mul (cn 2) hs) hEval) (mul (cn 2) hv)) (cn 5))) (cn 1)

private lemma parentData_polynomial : polynomialBound lengthBase (fun x => ParentDataWidth x.1 x.2.2) := by
  obtain ⟨hs,_,ht⟩ := length_coordinates
  let add {f g : LengthArgs → ℕ} := @polynomialBound_add LengthArgs lengthBase f g lengthBase_pos
  let mul {f g : LengthArgs → ℕ} := @polynomialBound_mul LengthArgs lengthBase f g
  let cn := polynomialBound_const lengthBase
  have hPad : polynomialBound lengthBase (fun x => paddedWidth x.1) := add (mul (cn 2) hs) (cn 1)
  exact mul ht (add hPad hPad)

private lemma parentLength_polynomial : polynomialBound lengthBase (fun x => parentLength x.1 x.2.1 x.2.2) := by
  apply polynomialBound_le (g := fun x => parentLengthBound x.1 x.2.1 x.2.2)
  · obtain ⟨_,hv,ht⟩ := length_coordinates
    let add {f g : LengthArgs → ℕ} := @polynomialBound_add LengthArgs lengthBase f g lengthBase_pos
    let mul {f g : LengthArgs → ℕ} := @polynomialBound_mul LengthArgs lengthBase f g
    let cn := polynomialBound_const lengthBase
    have hCost : polynomialBound lengthBase (fun x => parentCost x.1 x.2.1 x.2.2) :=
      add (mul ht (add (mul (cn 2) sourceCost_polynomial) (cn 2))) (cn 1)
    have hP := add parentData_polynomial hCost
    exact mul (add hP (cn 1)) (add (mul (cn 2) (add (mul ht hv) hP)) (cn 6))
  · intro x
    exact parentLength_le _ _ _

private def queryLimit (I : PruningFamily) (x : LengthArgs) :=
    regionCap (I.outputLength (parentLength x.1 x.2.1 x.2.2)) x.2.1 x.2.2

private lemma queryLimit_polynomial (I : PruningFamily) (hI : I.Polynomial) : polynomialBound lengthBase (queryLimit I) := by
  obtain ⟨hs,hv,ht⟩ := length_coordinates
  obtain ⟨c,k,h⟩ := hI
  have hL := parentLength_polynomial
  have hO : polynomialBound lengthBase (fun x => I.outputLength (parentLength x.1 x.2.1 x.2.2)) := by
    apply polynomialBound_le (g := fun x => c*(parentLength x.1 x.2.1 x.2.2+2)^k)
    · exact polynomialBound_mul (polynomialBound_const _ c)
        (polynomialBound_power (polynomialBound_add lengthBase_pos hL (polynomialBound_const _ 2)) k)
    · intro x
      exact (h _).2.2.1
  apply polynomialBound_comp regionCap_polynomial (fun x : LengthArgs =>
    (I.outputLength (parentLength x.1 x.2.1 x.2.2),x.2.1,x.2.2))
  change polynomialBound lengthBase (fun x => I.outputLength (parentLength x.1 x.2.1 x.2.2)+x.2.1+x.2.2+2)
  exact polynomialBound_add lengthBase_pos (polynomialBound_add lengthBase_pos
    (polynomialBound_add lengthBase_pos hO hv) ht) (polynomialBound_const _ 2)

private def baseSlice (I : PruningFamily) (x : LengthArgs) (B : ℕ) : ℕ :=
  x.2.1+sourceCost x.1 x.2.1 + sliceCost I x.1 x.2.1 x.2.2 B 0 + (2*x.2.2+1)+1

private lemma baseSlice_polynomial (I : PruningFamily) (hI : I.Polynomial) {B : LengthArgs → ℕ}
    (hB : polynomialBound lengthBase B) : polynomialBound lengthBase (fun x => baseSlice I x (B x)) := by
  obtain ⟨hs,hv,ht⟩ := length_coordinates
  obtain ⟨c,k,h⟩ := hI
  have hL := parentLength_polynomial
  let add {f g : LengthArgs → ℕ} := @polynomialBound_add LengthArgs lengthBase f g lengthBase_pos
  let mul {f g : LengthArgs → ℕ} := @polynomialBound_mul LengthArgs lengthBase f g
  let cn := polynomialBound_const lengthBase
  have hOver : polynomialBound lengthBase (fun x => c*(parentLength x.1 x.2.1 x.2.2+2)^k) :=
    mul (cn c) (polynomialBound_power (add hL (cn 2)) k)
  have hR : polynomialBound lengthBase (fun x => I.randomLength (parentLength x.1 x.2.1 x.2.2)) :=
    polynomialBound_le hOver (fun x => (h _).2.1)
  have hS : polynomialBound lengthBase (fun x => (I.implementation (parentLength x.1 x.2.1 x.2.2)).size) :=
    polynomialBound_le hOver (fun x => (h _).1)
  have hPad : polynomialBound lengthBase (fun x => paddedWidth x.1) := add (mul (cn 2) hs) (cn 1)
  have hSort : polynomialBound lengthBase (fun x => sortFixedCost (paddedWidth x.1)) :=
    add (add (add (mul hPad (add (mul (cn 2) hPad) (cn 4))) (cn 1)) hPad)
      (mul (cn 4) (add hPad hPad))
  have hEncode : polynomialBound lengthBase (fun x => parentSliceCost x.1 x.2.1 x.2.2) :=
    add (mul parentData_polynomial (add hSort (cn 1))) parentLength_polynomial
  have hFactor := add (mul (cn 2) ht) (cn 1)
  have hRegion : polynomialBound lengthBase (fun x => regionTestCost (B x) x.2.2 0) :=
    add (mul hFactor (add (add (add hB (add (mul (cn 2) hB) (cn 1))) (cn 0)) (cn 2))) (cn 3)
  exact add (add (add (add hv sourceCost_polynomial) (add (add (add hEncode hR) hS) hRegion)) hFactor) (cn 1)

private abbrev FullArgs := LengthArgs × ℕ
private def fullBase (x : FullArgs) := x.1.1+x.1.2.1+x.1.2.2+x.2+2
private lemma fullBase_pos (x : FullArgs) : 1 ≤ fullBase x := by unfold fullBase; omega

private def totalBudget (M U : ℕ) := (M+2)+M*(U+4*(M+2))

private lemma totalBudget_polynomial (I : PruningFamily) (hI : I.Polynomial) (d e : ℕ) :
    polynomialBound fullBase (fun x => totalBudget (512*(fullBase x)^5)
      (baseSlice I x.1 (d*(lengthBase x.1)^e))) := by
  have hb : polynomialBound lengthBase (fun x => d*(lengthBase x)^e) :=
    polynomialBound_mul (polynomialBound_const _ d) (polynomialBound_power (polynomialBound_base _) e)
  have hU := polynomialBound_comp (baseSlice_polynomial I hI hb) Prod.fst
    (polynomialBound_le (polynomialBound_base fullBase) (by
      intro x
      change lengthBase x.1 ≤ fullBase x
      unfold lengthBase fullBase
      omega))
  have hh : polynomialBound fullBase (fun x => baseSlice I x.1 (d*(lengthBase x.1)^e)) := hU
  let add {f g : FullArgs → ℕ} := @polynomialBound_add FullArgs fullBase f g fullBase_pos
  let mul {f g : FullArgs → ℕ} := @polynomialBound_mul FullArgs fullBase f g
  let cn := polynomialBound_const fullBase
  have hM := mul (cn 512) (polynomialBound_power (polynomialBound_base fullBase) 5)
  exact add (add hM (cn 2)) (mul hM (add hh (mul (cn 4) (add hM (cn 2)))))

private lemma boostRounds_le (ℓ v t : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (ht : 0 < t) :
    boostRounds (paddedWidth ℓ) (Δ/(4*(t:ℝ))) ≤ 512*(fullBase ((ℓ,v,t),⌈Δ⁻¹⌉₊))^5 := by
  let X := fullBase ((ℓ,v,t),⌈Δ⁻¹⌉₊)
  have hX : 1 ≤ X := fullBase_pos _
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hsX : ℓ ≤ X := by dsimp only [X,fullBase]; omega
  have htX : t ≤ X := by dsimp only [X,fullBase]; omega
  have hDX : ⌈Δ⁻¹⌉₊ ≤ X := by dsimp only [X,fullBase]; omega
  have hinv : Δ⁻¹ ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hDX)
  have hε : 0 < Δ/(4*(t:ℝ)) := by positivity
  unfold boostRounds
  apply Nat.ceil_le.mpr
  have hεEq : (8*(paddedWidth ℓ:ℝ)+4)/(Δ/(4*(t:ℝ)))^2 =
      (8*(paddedWidth ℓ:ℝ)+4)*(4*(t:ℝ))^2*(Δ⁻¹)^2 := by
    field_simp
  rw [hεEq]
  push_cast
  change _ ≤ 512*(X:ℝ)^5
  have hN : 8*(paddedWidth ℓ:ℝ)+4 ≤ 28*(X:ℝ) := by
    unfold paddedWidth
    push_cast
    have hh : (ℓ:ℝ) ≤ X := by exact_mod_cast hsX
    have hh' : (1:ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have hT : (4*(t:ℝ))^2 ≤ (4*(X:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast htX) (by norm_num)
  have hD : (Δ⁻¹)^2 ≤ (X:ℝ)^2 := pow_le_pow_left₀ (by positivity) hinv 2
  calc
    _ ≤ 28*(X:ℝ)*(4*(X:ℝ))^2*(X:ℝ)^2 := by gcongr
    _ = 448*(X:ℝ)^5 := by ring
    _ ≤ _ := by gcongr <;> norm_num

/-- The SAT cap is bounded before any SAT-answering circuit is chosen. -/
theorem solution (I : PruningFamily) (hI : IsPruner I) :
    ∃ c k d e : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (p : ℕ → ℝ) (n₀ : ℕ), GuaranteeFrom I p n₀ →
      ∀ ℓ v t : ℕ, 1 ≤ v → v ≤ ℓ → 2 ≤ t → n₀ ≤ t*v →
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 → 2/((t:ℝ)+1)+Δ ≤ p (t*v) →
      ∃ C : Circuit (paddedWidth ℓ) 1, SeparatesUnique ℓ v C ∧
        (C.size : ℕ∞) ≤ (c*(ℓ+v+t+Nat.ceil Δ⁻¹+2)^k : ℕ) *
          (1 + satComplexity (d*(ℓ+v+t+2)^e) t) := by
  classical
  obtain ⟨d,e,hd,hQ⟩ := polynomialBound_positive (queryLimit_polynomial I hI.1)
  obtain ⟨c,k,hc,hP⟩ := polynomialBound_positive (totalBudget_polynomial I hI.1 d e)
  refine ⟨c,k,d,e,hc,hd,?_⟩
  intro p n₀ hp ℓ v t _ _ ht hN Δ hΔ hΔ1 hGap
  let par : LengthArgs := (ℓ,v,t)
  let B := d*(lengthBase par)^e
  let ε := Δ/(4*(t:ℝ))
  have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
  have htPos : 0 < (t:ℝ) := by linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith)
  have hMul : 2*(t:ℝ)*ε = Δ/2 := by dsimp [ε]; field_simp; norm_num
  have hStrict : 2/((t:ℝ)+1)+2*t*ε < p (t*v) := by rw [hMul]; linarith
  have hB : regionCap (I.outputLength (parentLength ℓ v t)) v t ≤ B := hQ par
  obtain ⟨A,hA,hSat⟩ := satComplexity_attains B t
  let S := v+sourceCost ℓ v+sliceCost I ℓ v t B A.size
  let M := boostRounds (paddedWidth ℓ) ε
  let U := baseSlice I par B
  letI : Fintype (PosSource ℓ v) := Fintype.ofFinite _
  letI : Fintype (NegSource ℓ v) := Fintype.ofFinite _
  have hHard : ¬ ∃ μ ν, HardPair ℓ v S μ ν ε :=
    no_hardPair I hI.2 p n₀ hp hN A hA hB (by dsimp [S]; omega) (by dsimp only [S]; omega) ε hε.le hStrict
  obtain ⟨C,hC,hSize⟩ := separator_of_no_hardPair ε hε hε1 hHard
  refine ⟨C,hC,?_⟩
  have hS : S+1 ≤ U*(A.size+1) := by
    have hU : 2*t+1 ≤ U := by unfold U baseSlice; dsimp only [par]; omega
    have hEq : S+1+(2*t+1) = U+(2*t+1)*A.size := by
      unfold S U baseSlice sliceCost regionTestCost
      dsimp only [par]
      ring
    have hM := Nat.mul_le_mul_right A.size hU
    rw [Nat.mul_add,mul_one]
    omega
  have hCost : C.size ≤ totalBudget M U*(A.size+1) := by
    refine hSize.trans ?_
    have hFactor : 1 ≤ A.size+1 := by omega
    have ha := Nat.le_mul_of_pos_right (M+2) (show 0 < A.size+1 by omega)
    have hb : S+1+4*(M+2) ≤ (U+4*(M+2))*(A.size+1) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hS (Nat.le_mul_of_pos_right _ (by omega))
    simpa only [totalBudget,Nat.add_mul,Nat.mul_assoc] using Nat.add_le_add ha (Nat.mul_le_mul_left M hb)
  let X : FullArgs := (par,Nat.ceil Δ⁻¹)
  have hRounds : M ≤ 512*(fullBase X)^5 := boostRounds_le ℓ v t hΔ (by omega)
  have hPoly : totalBudget M U ≤ c*(fullBase X)^k := by
    apply le_trans _ (hP X)
    unfold totalBudget
    gcongr
  have hTotal := hCost.trans (Nat.mul_le_mul_right (A.size+1) hPoly)
  change (C.size : ℕ∞) ≤ ((c*(fullBase X)^k : ℕ) : ℕ∞) * (1+satComplexity B t)
  rw [hSat,add_comm (1 : ℕ∞),← ENat.natCast_one,← ENat.natCast_add,← ENat.natCast_mul]
  exact ENat.natCast_le_natCast.mpr hTotal
