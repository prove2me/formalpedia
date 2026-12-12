-- Prove2me | solution 1 for WitnessIsolation.AffineCollapse.witness_preserving_promise_transfer
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:32:07.352311+00:00
-- url     : https://prove2.me/submissions/c44e8be4-359e-491c-a603-89d0bda2e0e1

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

private def shapeStart (s n k : ℕ) : ℕ := s+1+(natCode n).length+(natCode k).length

private def shapeChecks {s : ℕ} (n k len out : ℕ) (start finish : Fin (paddedWidth s+1))
    (x : Bits (paddedWidth s)) : Fin 5 → Bool :=
  ![decide (natCode len ++ List.replicate (s-len) false <+: List.ofFn x),
    decide (natCode n ++ natCode k <+: (List.ofFn x).drop (s+1)),
    gatePointers n start k x finish,
    decide (natCode out <+: (List.ofFn x).drop finish.val),
    decide (List.replicate (s-len) false <+: (List.ofFn x).drop (s+1+len))]

private def shapeRecognized {s : ℕ} (n k len out : ℕ) (start finish : Fin (paddedWidth s+1))
    (x : Bits (paddedWidth s)) : Bool :=
  decide (∀ i : Fin 5, shapeChecks n k len out start finish x i = true)

private lemma realizes_shapeRecognized {s n k len out : ℕ} {start finish : Fin (paddedWidth s+1)}
    (hStart : start.val = shapeStart s n k) (hLen : len ≤ s)
    (hFinish : finish.val+(natCode out).length ≤ s+1+len) :
    let width := paddedWidth s
    let g := width+1+k*((width+1)*((width+1)*(Fintype.card (GateIndex width)*(2*width+2)+3)+1))
    Realizes (scalar (shapeRecognized n k len out start finish)) (5*(2*width+1+g)+6) := by
  dsimp only
  let width := paddedWidth s
  let g := width+1+k*((width+1)*((width+1)*(Fintype.card (GateIndex width)*(2*width+2)+3)+1))
  have hn : (natCode len ++ List.replicate (s-len) false).length ≤ width := by
    simp only [natCode, List.length_append, List.length_replicate, List.length_singleton, width, paddedWidth]
    omega
  have hk : s+1+(natCode n ++ natCode k).length ≤ width := by
    have := start.isLt
    simp only [hStart, shapeStart] at this
    simp only [List.length_append, width]
    omega
  have hout : finish.val+(natCode out).length ≤ width := by dsimp [width, paddedWidth]; omega
  have ht : s+1+len+(List.replicate (s-len) false).length ≤ width := by
    simp only [List.length_replicate, width, paddedWidth]
    omega
  have hg' : Realizes (scalar fun x : Bits width => gatePointers n start k x finish) g := by
    have hr := realizes_comp (realizes_gatePointers n start k) (realizes_bit finish)
    change Realizes (scalar fun x : Bits width => gatePointers n start k x finish) (g+0) at hr
    simpa only [Nat.add_zero] using hr
  have h (i : Fin 5) : Realizes (scalar fun x : Bits width => shapeChecks n k len out start finish x i)
      (2*width+1+g) := by
    have h0 := realizes_mono (realizes_pattern (start := 0) _ (by simpa only [Nat.zero_add] using hn))
      (by omega : 2*(natCode len ++ List.replicate (s-len) false).length+1 ≤ 2*width+1+g)
    have h1 := realizes_mono (realizes_pattern _ hk)
      (by omega : 2*(natCode n ++ natCode k).length+1 ≤ 2*width+1+g)
    have h2 := realizes_mono hg' (by omega : g ≤ 2*width+1+g)
    have h3 := realizes_mono (realizes_pattern _ hout)
      (by omega : 2*(natCode out).length+1 ≤ 2*width+1+g)
    have h4 := realizes_mono (realizes_pattern _ ht)
      (by omega : 2*(List.replicate (s-len) false).length+1 ≤ 2*width+1+g)
    fin_cases i
    · simpa [shapeChecks] using h0
    · simpa [shapeChecks] using h1
    · exact h2
    · simpa [shapeChecks] using h3
    · simpa [shapeChecks] using h4
  have hAll := realizes_all Finset.univ (fun (i : Fin 5) x => shapeChecks n k len out start finish x i)
    (fun _ => 2*width+1+g) (fun i _ => h i)
  have hCost : (∑ _i : Fin 5, (2*width+1+g))+(Finset.univ : Finset (Fin 5)).card+1 =
      5*(2*width+1+g)+6 := by simp
  rw [hCost] at hAll
  exact realizes_congr hAll (fun x => by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [scalar, shapeRecognized])

private lemma shapeRecognized_sound {s n k len out : ℕ} {start finish : Fin (paddedWidth s+1)}
    (hStart : start.val = shapeStart s n k) (hLen : len ≤ s)
    (hFinish : finish.val+(natCode out).length ≤ s+1+len) (hOut : out < n+k)
    (x : Bits (paddedWidth s)) (h : shapeRecognized n k len out start finish x = true) :
    ∃ d, decodedPadded s x = some d ∧ d.inputs = n ∧ d.gates.length = k ∧ d.output = out ∧
      ((List.ofFn x).drop start.val).take (finish.val-start.val) = d.gates.flatMap gateCode := by
  let xs := List.ofFn x
  let hdr := natCode len ++ List.replicate (s-len) false
  let pre := natCode n ++ natCode k
  let payload := xs.drop (s+1)
  have hd : ∀ i : Fin 5, shapeChecks n k len out start finish x i = true := by
    simpa [shapeRecognized] using h
  have h0 : hdr <+: xs := by simpa [shapeChecks, hdr, xs] using hd 0
  have h1 : pre <+: payload := by simpa [shapeChecks, pre, xs, payload] using hd 1
  have h2 : gatePointers n start k x finish = true := hd 2
  have h3 : natCode out <+: xs.drop finish.val := by simpa [shapeChecks, xs] using hd 3
  have h4 : List.replicate (s-len) false <+: xs.drop (s+1+len) := by
    simpa [shapeChecks, xs] using hd 4
  have hhLen : hdr.length = s+1 := by
    simp only [hdr,natCode,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have hWhole : xs = hdr++payload := by
    rw [List.prefix_iff_eq_take.mp h0, hhLen]
    exact (List.take_append_drop _ _).symm
  have hPre : payload = pre ++ xs.drop start.val := by
    obtain ⟨rest, hpre⟩ := h1
    have hPos : start.val = s+1+pre.length := by simp [hStart, shapeStart, pre, Nat.add_assoc]
    have hd : xs.drop start.val = rest := by
      rw [hPos, ← List.drop_drop]
      change payload.drop pre.length = rest
      rw [← hpre, List.drop_left]
    rw [hd, hpre]
  obtain ⟨gs, hRead, hValid⟩ := (gatePointers_correct n start finish k x).mp h2
  obtain ⟨hgLen, hGateData⟩ := readGates_sound hRead
  have hPos : finish.val = start.val + (gs.flatMap gateCode).length := by
    have ht := congrArg List.length hGateData
    simp only [List.length_drop, List.length_ofFn, List.length_append] at ht
    have := start.isLt
    have := finish.isLt
    omega
  obtain ⟨rest,hCode⟩ := h3
  let d : Description := ⟨n,gs,out⟩
  have hdValid : d.Valid := ⟨hValid, by simpa [d,hgLen] using hOut⟩
  have hCore : payload = d.encode [] ++ rest := by
    have hc : xs.drop finish.val = natCode out ++ rest := hCode.symm
    rw [hPre, hGateData, hc]
    simp [d, Description.encode, pre, hgLen, List.append_assoc]
  have hCoreLen : (d.encode []).length ≤ len := by
    have hp : start.val = s+1+(natCode n).length+(natCode k).length := hStart
    simp only [d, Description.encode, hgLen, List.length_append, List.length_nil, Nat.add_zero]
    omega
  have hTail : payload.drop len = List.replicate (s-len) false := by
    have hl : (xs.drop (s+1+len)).length = s-len := by
      have hxs : xs.length = paddedWidth s := List.length_ofFn
      rw [List.length_drop, hxs, paddedWidth]
      omega
    have ht := List.prefix_iff_eq_take.mp h4
    rw [List.length_replicate, ← hl, List.take_length, hl] at ht
    simpa only [payload, List.drop_drop] using ht.symm
  have hUnpad : unpad s x = some (payload.take len) := by
    simp only [unpad, show List.ofFn x = hdr++payload from hWhole,
      List.take_left' hhLen, List.drop_left' hhLen]
    simp [hdr, hLen, hTail, readNat_code]
  have hEncoded : payload.take len = d.encode (rest.take (len-(d.encode []).length)) := by
    rw [hCore, List.take_append, List.take_of_length_le hCoreLen]
    simp [Description.encode, List.append_assoc]
  refine ⟨d, ?_, rfl, hgLen, rfl, ?_⟩
  · simp only [decodedPadded, hUnpad, hEncoded]
    exact decode_encode hdValid _
  · rw [hPos, Nat.add_sub_cancel_left, hGateData, List.take_left]

private lemma ofFn_pad_data {s : ℕ} {w : List Bool} (hw : w.length ≤ s) :
    List.ofFn (pad s w) = (natCode w.length ++ List.replicate (s-w.length) false) ++
      (w ++ List.replicate (s-w.length) false) := by
  let z := (natCode w.length ++ List.replicate (s-w.length) false) ++ (w ++ List.replicate (s-w.length) false)
  have hz : z.length = paddedWidth s := by
    simp only [z,natCode,List.length_append,List.length_replicate,List.length_singleton,paddedWidth]
    omega
  have h : pad s w = word z (paddedWidth s) := by
    simp only [pad, z, natCode, List.append_assoc, List.nil_append,
      show s+1-w.length = s-w.length+1 by omega, List.replicate_succ, List.cons_append]
  rw [h, ofFn_word_of_length _ hz]

private lemma shapeRecognized_complete {s : ℕ} {x : Bits (paddedWidth s)} {d : Description}
    (h : decodedPadded s x = some d) :
    ∃ (len : Fin (s+1)) (start finish : Fin (paddedWidth s+1)),
      d.inputs ≤ s ∧ d.gates.length ≤ s ∧ d.output ≤ s ∧ d.output < d.inputs+d.gates.length ∧
      start.val = shapeStart s d.inputs d.gates.length ∧
      start.val ≤ finish.val ∧ finish.val+(natCode d.output).length ≤ s+1+len.val ∧
      shapeRecognized d.inputs d.gates.length len.val d.output start finish x = true := by
  cases hu : unpad s x with
  | none => simp [decodedPadded, hu] at h
  | some w =>
      have hD : decode w = some d := by simpa [decodedPadded, hu] using h
      have ⟨hw, hx⟩ := unpad_exact.mp hu
      obtain ⟨hValid,rest,hW⟩ := decode_sound hD
      let xs := List.ofFn x
      let len : Fin (s+1) := ⟨w.length, by omega⟩
      let header := natCode w.length ++ List.replicate (s-w.length) false
      let pre := natCode d.inputs ++ natCode d.gates.length
      let codes := d.gates.flatMap gateCode
      let out := natCode d.output
      let zeros := List.replicate (s-w.length) false
      have hHeader : header.length = s+1 := by
        simp only [header,natCode,List.length_append,List.length_replicate,List.length_singleton]
        omega
      have hList : xs = header ++ (w ++ zeros) := by rw [show xs = List.ofFn x from rfl,hx, ofFn_pad_data hw]
      have hW' : w = pre ++ codes ++ out ++ rest := by
        simpa only [pre,codes,out,Description.encode] using hW
      have hLengths : w.length = pre.length+codes.length+out.length+rest.length := by
        conv_lhs => rw [hW']
        simp only [List.length_append]
      have hFin : s+1+pre.length+codes.length+out.length ≤ s+1+w.length := by omega
      let start : Fin (paddedWidth s+1) := ⟨s+1+pre.length, by unfold paddedWidth; omega⟩
      let finish : Fin (paddedWidth s+1) := ⟨s+1+pre.length+codes.length, by unfold paddedWidth; omega⟩
      have hStart : start.val = shapeStart s d.inputs d.gates.length := by
        simp only [start,shapeStart,pre,List.length_append]
        omega
      have hCaps : d.inputs ≤ s ∧ d.gates.length ≤ s ∧ d.output ≤ s := by
        simp only [pre,out,natCode,List.length_append,List.length_replicate,List.length_singleton] at hLengths
        omega
      refine ⟨len,start,finish,hCaps.1,hCaps.2.1,hCaps.2.2,hValid.2,hStart,
        by dsimp [start,finish]; omega,hFin,?_⟩
      unfold shapeRecognized
      apply decide_eq_true
      intro i
      have hPayload : xs.drop (s+1) = w++zeros := by rw [hList,List.drop_left' hHeader]
      have hPre : xs.drop (s+1) = pre ++ (codes ++ (out ++ (rest ++ zeros))) := by
        rw [hPayload,hW']
        simp only [List.append_assoc]
      have hDropStart : xs.drop start.val = codes ++ (out ++ (rest ++ zeros)) := by
        dsimp only [start]
        rw [← List.drop_drop, hPre, List.drop_left]
      have hDropFinish : xs.drop finish.val = out ++ (rest ++ zeros) := by
        change xs.drop (start.val+codes.length) = _
        rw [← List.drop_drop,hDropStart,List.drop_left]
      have hGate : gatePointers d.inputs start d.gates.length x finish = true := by
        apply (gatePointers_correct _ _ _ _ _).mpr
        refine ⟨d.gates, ?_, hValid.1⟩
        change readGates _ (xs.drop start.val) = some (_, xs.drop finish.val)
        rw [hDropStart,hDropFinish]
        exact readGates_code _ _
      fin_cases i
      · simpa [shapeChecks,len,show List.ofFn x = xs from rfl,hList, header] using List.prefix_append header (w++zeros)
      · simpa [shapeChecks,show List.ofFn x = xs from rfl,hPre,pre] using
          List.prefix_append pre (codes ++ (out ++ (rest ++ zeros)))
      · exact hGate
      · simpa [shapeChecks,show List.ofFn x = xs from rfl,hDropFinish,out] using
          List.prefix_append out (rest ++ zeros)
      · have ht : xs.drop (s+1+w.length) = zeros := by
          rw [← List.drop_drop,hPayload,List.drop_left]
        simp [shapeChecks,len,show List.ofFn x = xs from rfl,ht,zeros]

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

/-- Turn a family of restrictions into an exact SAT circuit using a given unique separator.
The guard rejects malformed and over-cap inputs before the separator output is used. -/
private lemma sat_le_of_restriction_queries {s v ℓ : ℕ} {Seed : Type} [Fintype Seed]
    (c g : ℕ) (guard : Bits (paddedWidth s) → Bool) (query : Seed → Bits (paddedWidth s) → Bits (paddedWidth ℓ))
    (hGuard : ∀ x, guard x = true ↔ ∃ d, decodedPadded s x = some d ∧ d.inputs ≤ v)
    (hGuardCost : Realizes (scalar guard) g) (hQueryCost : ∀ a, Realizes (query a) c)
    (hSat : ∀ x, CappedSAT s v x → ∃ a d, decodedPadded ℓ (query a x) = some d ∧
      d.inputs ≤ v ∧ d.sol.card = 1)
    (hNull : ∀ x, guard x = true → ¬CappedSAT s v x → ∀ a, ∃ d,
      decodedPadded ℓ (query a x) = some d ∧ d.inputs ≤ v ∧ d.sol.card = 0)
    (C : Circuit (paddedWidth ℓ) 1) (hC : SeparatesUnique ℓ v C) :
    satComplexity s v ≤ (g+Fintype.card Seed*(c+C.size+1)+2 : ℕ) := by
  classical
  have hAnswer (a : Seed) : Realizes (scalar fun x => C.eval (query a x) 0) (c+C.size) := by
    have hRaw : Realizes C.eval C.size := ⟨C, le_rfl, fun _ => rfl⟩
    apply realizes_congr (realizes_comp (hQueryCost a) hRaw)
    intro x
    funext i
    simp [scalar, Fin.eq_zero i]
  have hAny := realizes_any Finset.univ (fun a x => C.eval (query a x) 0) (fun _ => c+C.size)
    (fun a _ => hAnswer a)
  have hCost : (∑ _a : Seed, (c+C.size))+(Finset.univ : Finset Seed).card+1 =
      Fintype.card Seed*(c+C.size+1)+1 := by simp [mul_add, add_assoc]
  rw [hCost] at hAny
  obtain ⟨D, hDSize, hDEval⟩ := realizes_scalar_and hGuardCost hAny
  have hDec : DecidesSAT s v D := by
    intro x
    rw [Circuit.accepts, hDEval]
    change (guard x && decide (∃ a ∈ (Finset.univ : Finset Seed), C.eval (query a x) 0 = true)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hG,a,hAccept⟩
      by_contra hNo
      obtain ⟨d,hd,hv,hn⟩ := hNull x hG hNo a
      exact (hC (query a x) d hd hv).2 hn hAccept
    · rintro h
      obtain ⟨d, hd, hv, hNonempty⟩ := h
      refine ⟨(hGuard x).mpr ⟨d,hd,hv⟩, ?_⟩
      obtain ⟨a,e,he,hv',hOne⟩ := hSat x ⟨d,hd,hv,hNonempty⟩
      exact ⟨a, (hC (query a x) e he hv').1 hOne⟩
  refine (iInf_le (fun D : {D : Circuit (paddedWidth s) 1 // DecidesSAT s v D} =>
    (D.val.size : ℕ∞)) ⟨D,hDec⟩).trans ?_
  exact_mod_cast hDSize.trans_eq (by omega)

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

private def spliceSymbols {n start len : ℕ} (headBits suffix : List Bool) (h : start+len ≤ n) :
    List (Bool ⊕ Fin n) :=
  headBits.map Sum.inl ++ (List.ofFn fun i : Fin len => Sum.inr ⟨start+i.val, by have := i.isLt; omega⟩) ++
    suffix.map Sum.inl

private lemma spliceSymbols_values {n start len : ℕ} (headBits suffix : List Bool) (h : start+len ≤ n)
    (x : Bits n) : (spliceSymbols headBits suffix h).map (symbolValue x) =
      headBits ++ ((List.ofFn x).drop start).take len ++ suffix := by
  have hSegment : (List.ofFn fun i : Fin len => x ⟨start+i.val, by have := i.isLt; omega⟩) =
      ((List.ofFn x).drop start).take len := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take, List.length_drop]
      omega
    · intro i hi hi'
      simp
  have hm (w : List Bool) : List.map (fun b : Bool => b) w = w := by simp
  simp only [spliceSymbols, List.map_append, List.map_map, List.map_ofFn, Function.comp_def,
    symbolValue, Sum.elim_inl, Sum.elim_inr, id_eq]
  rw [hm, hm, hSegment]

/-- For a fixed splice location and length, the encoded query consists solely of
constant bits and copies of input wires. -/
private lemma realizes_splice {n start len : ℕ} (headBits suffix : List Bool) (h : start+len ≤ n) :
    ∃ f : Bits n → Bits (headBits.length+len+suffix.length),
      Realizes f (headBits.length+len+suffix.length) ∧
      ∀ x, List.ofFn (f x) = headBits ++ ((List.ofFn x).drop start).take len ++ suffix := by
  have hL : (spliceSymbols headBits suffix h).length = headBits.length+len+suffix.length := by
    simp [spliceSymbols, Nat.add_assoc]
  refine ⟨symbolicBits _ hL, realizes_symbolicBits _ _, ?_⟩
  intro x
  rw [symbolicBits_values, spliceSymbols_values]

private lemma realizes_guard_override {n m c g : ℕ} (f : Bits n → Bits m) (fallback : Bits m)
    (guard : Bits n → Bool) (hf : Realizes f c) (hg : Realizes (scalar guard) g) :
    Realizes (fun x => if guard x then f x else fallback) (m*(c+g+2)) := by
  have hi (i : Fin m) : Realizes (scalar fun x => (if guard x then f x else fallback) i) (c+g+2) := by
    have hF : Realizes (scalar fun x => f x i) c := by
      have h := realizes_comp hf (realizes_bit i)
      change Realizes (scalar fun x => f x i) (c+0) at h
      simpa only [Nat.add_zero] using h
    cases hi : fallback i with
    | false =>
        have h := realizes_mono (realizes_scalar_and hg hF) (by omega : g+c+1 ≤ c+g+2)
        apply realizes_congr h
        intro x
        funext j
        cases hx : guard x <;> simp [scalar, hi, hx]
    | true =>
        have h := realizes_mono (realizes_scalar_or (realizes_scalar_not hg) hF)
          (by omega : g+1+c+1 ≤ c+g+2)
        apply realizes_congr h
        intro x
        funext j
        cases hx : guard x <;> simp [scalar, hi, hx]
  simpa using realizes_vector (fun x => if guard x then f x else fallback) (fun _ => c+g+2) hi

private def shiftHashWire (n offset j : ℕ) : ℕ := if j < n then j else offset+j

private lemma shiftHashWire_lt {n offset old j : ℕ} (h : j < n+old) :
    shiftHashWire n offset j < n+offset+old := by
  unfold shiftHashWire
  split <;> omega

private def restrictionSuffix {n : ℕ} (offset output : ℕ) (H : Circuit n 1) : List Gate :=
  H.gates.map (rewireGate (shiftHashWire n offset)) ++ [.conj output (shiftHashWire n offset (H.outputs 0))]

private def appendRestriction {n : ℕ} (C H : Circuit n 1) : Circuit n 1 where
  gates := C.gates ++ restrictionSuffix C.size (C.outputs 0) H
  valid := by
    apply valid_gates_append C.valid
    unfold restrictionSuffix
    rw [← Circuit.size]
    apply valid_gates_append
    · intro i g hg j hj
      rw [List.getElem?_map] at hg
      cases h : H.gates[i]? with
      | none => simp [h] at hg
      | some a =>
          have hg' : g = rewireGate (shiftHashWire n C.size) a := by simpa [h] using hg.symm
          rw [hg', rewireGate_refs] at hj
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
          exact shiftHashWire_lt (H.valid i a h k hk)
    · intro i g hg j hj
      cases i with
      | zero =>
          have he : g = Gate.conj (C.outputs 0) (shiftHashWire n C.size (H.outputs 0)) := by
            simpa using hg.symm
          rw [he, Gate.refs] at hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          simp only [List.length_map, Nat.add_zero]
          rcases hj with h | h
          · have hC := C.outputs_valid 0
            rw [h]
            dsimp [Circuit.size]
            omega
          · rw [h]
            exact shiftHashWire_lt (H.outputs_valid 0)
      | succ i => simp at hg
  outputs _ := n+C.size+H.size
  outputs_valid _ := by simp [restrictionSuffix, Circuit.size, Nat.add_assoc]

private lemma appendRestriction_size {n : ℕ} (C H : Circuit n 1) :
    (appendRestriction C H).size = C.size+H.size+1 := by
  simp [appendRestriction, restrictionSuffix, Circuit.size, Nat.add_assoc]

private lemma appendRestriction_eval {n : ℕ} (C H : Circuit n 1) (x : Bits n) :
    (appendRestriction C H).eval x 0 = (C.eval x 0 && H.eval x 0) := by
  let a := List.ofFn x
  let b := runGates C.gates a
  let f := shiftHashWire n C.size
  let gs := H.gates.map (rewireGate f)
  have ha : a.length = n := List.length_ofFn
  have hb : b.length = n+C.size := by rw [runGates_length, ha]; rfl
  have hg : gs.length = H.size := List.length_map _
  have he := runGates_rewire H.gates f a b (by simpa only [ha] using H.valid)
    (by
      intro j hj
      rw [ha] at hj
      rw [show f j = j by simp [f, shiftHashWire, hj], hb]
      omega)
    (by
      intro k
      rw [ha, hb]
      simp [f, shiftHashWire, Nat.not_lt.mpr (Nat.le_add_right n k)]
      omega)
    (by
      intro j hj
      have hj' : j < n := by omega
      rw [show f j = j by simp [f, shiftHashWire, hj']]
      exact runGates_getD_input C.gates a hj)
  have ht := he (H.outputs 0) (by simpa only [ha] using H.outputs_valid 0)
  have hC : (runGates gs b).getD (C.outputs 0) false = C.eval x 0 := by
    have h := C.outputs_valid 0
    unfold Circuit.size at hb
    have hc : C.outputs 0 < b.length := by omega
    rw [runGates_getD_input _ _ hc]
    rfl
  have hH : (runGates gs b).getD (f (H.outputs 0)) false = H.eval x 0 := ht
  have hRun : (runGates gs b).length = n+C.size+H.size := by
    rw [runGates_length, hb, hg]
  change (runGates (C.gates ++ (gs ++ [.conj (C.outputs 0) (f (H.outputs 0))])) a).getD
    (n+C.size+H.size) false = _
  simp only [runGates, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (runGates gs b ++ [(Gate.conj (C.outputs 0) (f (H.outputs 0))).value (runGates gs b)]).getD
    (n+C.size+H.size) false = _
  rw [List.getD_append_right _ _ _ _ (by rw [hRun]), hRun, Nat.sub_self]
  change ((runGates gs b).getD (C.outputs 0) false && (runGates gs b).getD (f (H.outputs 0)) false) = _
  rw [hC, hH]
open scoped Classical

private lemma offDiag_filter_eq {X : Type} (T : Finset X) (p : X → Prop) :
    (T.filter p).offDiag = T.offDiag.filter (fun a => p a.1 ∧ p a.2) := by
  ext a
  simp only [Finset.mem_offDiag, Finset.mem_filter]
  tauto

/-- Pairwise independence and a mean in `[1/4, 1/2]` imply that at
least an eighth of the seeds retain a unique element. -/
lemma unique_count_ge {Seed X : Type} [Fintype Seed] (T : Finset X)
    (retain : Seed → X → Prop) (q D : ℕ)
    (hLo : 2*T.card ≤ q) (hHi : q ≤ 4*T.card)
    (hTotal : Fintype.card Seed = q*q*D)
    (hOne : ∀ x ∈ T, (Finset.univ.filter (fun r => retain r x)).card = q*D)
    (hTwo : ∀ a ∈ T.offDiag,
      (Finset.univ.filter (fun r => retain r a.1 ∧ retain r a.2)).card = D) :
    Fintype.card Seed ≤ 8*(Finset.univ.filter (fun r => (T.filter (retain r)).card = 1)).card := by
  let survivors (r : Seed) := T.filter (retain r)
  let good := Finset.univ.filter (fun r => (survivors r).card = 1)
  have hFirst : ∑ r : Seed, (survivors r).card = T.card*(q*D) := by
    simp_rw [survivors, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl hOne, Finset.sum_const, smul_eq_mul]
  have hSecond : ∑ r : Seed, (survivors r).offDiag.card = (T.card*(T.card-1))*D := by
    calc
      _ = ∑ r : Seed, ∑ a ∈ T.offDiag, if retain r a.1 ∧ retain r a.2 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        change (T.filter (retain r)).offDiag.card = _
        rw [offDiag_filter_eq, Finset.card_filter]
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.card_filter]
        rw [Finset.sum_congr rfl hTwo, Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hCount : T.card*(q*D) ≤ good.card + (T.card*(T.card-1))*D := by
    have hGood : good.card = ∑ r : Seed, if (survivors r).card = 1 then 1 else 0 :=
      Finset.card_filter (fun r => (survivors r).card = 1) Finset.univ
    rw [← hFirst, ← hSecond, hGood, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    rw [show (survivors r).offDiag.card = (survivors r).card*((survivors r).card-1) by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]]
    let n := (survivors r).card
    change n ≤ (if n = 1 then 1 else 0) + n*(n-1)
    by_cases hn : n ≤ 1
    · have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with h | h <;> simp [h]
    · simp [show n ≠ 1 by omega]
      exact Nat.le_mul_of_pos_right n (by omega)
  have hGeom : q*q ≤ 8*T.card*q - 8*T.card*(T.card-1) := by
    have h₁ := Nat.mul_le_mul_right q hHi
    have h₂ : 4*T.card*q + 8*T.card*(T.card-1) ≤ 8*T.card*q := by
      have h₂ := Nat.mul_le_mul_left (4*T.card) (show q + 2*(T.card-1) ≤ 2*q by omega)
      nlinarith only [h₂]
    omega
  rw [hTotal]
  have hg := Nat.mul_le_mul_right D hGeom
  rw [Nat.sub_mul] at hg
  have hCount₈ := Nat.mul_le_mul_left 8 hCount
  rw [Nat.mul_add, show 8*(T.card*(q*D)) = (8*T.card*q)*D by ring,
    show 8*((T.card*(T.card-1))*D) = (8*T.card*(T.card-1))*D by ring] at hCount₈
  change q*q*D ≤ 8*good.card
  omega

private lemma card_fiber_of_surjective {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (b : H) :
    Fintype.card G = Fintype.card H * (Finset.univ.filter (fun a => f a = b)).card := by
  let representative (c : H) : G := Classical.choose (hf c)
  have hRep (c : H) : f (representative c) = c := Classical.choose_spec (hf c)
  let e : G ≃ H × {a : G // f a = b} :=
    { toFun := fun a => (f a, ⟨a - representative (f a - b), by simp [hRep]⟩)
      invFun := fun p => p.2 + representative (p.1 - b)
      left_inv := fun a => sub_add_cancel _ _
      right_inv := by
        intro ⟨c, a⟩
        have h : f (a.val + representative (c-b)) = c := by
          rw [map_add, hRep, a.property]; abel
        apply Prod.ext
        · exact h
        · apply Subtype.ext
          change a.val + representative (c-b) - representative (f (a.val + representative (c-b)) - b) = a.val
          rw [h, add_sub_cancel_right] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype]

private abbrev Word₂ (v : ℕ) := Fin v → ZMod 2
private abbrev AffineRow (v : ℕ) := Word₂ v × ZMod 2
private abbrev HashSeed (v k : ℕ) := Fin k → AffineRow v

private def evaluateRow {v : ℕ} (x : Word₂ v) : AffineRow v →+ ZMod 2 where
  toFun r := (∑ i, r.1 i * x i) + r.2
  map_zero' := by simp
  map_add' r s := by
    change (∑ i, (r.1 i+s.1 i)*x i) + (r.2+s.2) =
      ((∑ i, r.1 i*x i)+r.2) + ((∑ i, s.1 i*x i)+s.2)
    simp only [add_mul, Finset.sum_add_distrib]
    abel

private lemma evaluateRow_surjective {v : ℕ} (x : Word₂ v) :
    Function.Surjective (evaluateRow x) := by
  intro y
  exact ⟨(0,y), by simp [evaluateRow]⟩

private lemma evaluatePair_surjective {v : ℕ} {x y : Word₂ v} (hxy : x ≠ y) :
    Function.Surjective ((evaluateRow x).prod (evaluateRow y)) := by
  intro z
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let c := (z.1-z.2)/(x i-y i)
  have h : c*(x i-y i) = z.1-z.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
  let a : Word₂ v := Pi.single i c
  refine ⟨(a, z.1 - c*x i), ?_⟩
  have hsum (u : Word₂ v) : (∑ j, a j * u j) = c*u i := by
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro j _ hj
      simp [a, Pi.single_eq_of_ne hj]
    · simp
  apply Prod.ext
  · change (∑ j, a j * x j) + (z.1 - c*x i) = z.1
    rw [hsum]
    abel
  · change (∑ j, a j * y j) + (z.1 - c*x i) = z.2
    rw [hsum]
    linear_combination -h

private def mapRows {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (k : ℕ) (f : G →+ H) : (Fin k → G) →+ (Fin k → H) where
  toFun r i := f (r i)
  map_zero' := by ext; simp
  map_add' r s := by ext; simp

private lemma mapRows_surj {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (k : ℕ) (f : G →+ H) (hf : Function.Surjective f) : Function.Surjective (mapRows k f) := by
  intro a
  exact ⟨fun i => Classical.choose (hf (a i)), funext fun i => Classical.choose_spec (hf (a i))⟩

private def retained {v k : ℕ} (r : HashSeed v k) (x : Word₂ v) : Prop :=
  ∀ i, evaluateRow x (r i) = 0

private lemma affineHash_fiber {v k : ℕ} (x : Word₂ v) :
    Fintype.card (HashSeed v k) = (2^k)*(Finset.univ.filter (fun r : HashSeed v k => retained r x)).card := by
  have h := card_fiber_of_surjective (mapRows k (evaluateRow x))
    (mapRows_surj k _ (evaluateRow_surjective x)) 0
  have hRet (r : HashSeed v k) : mapRows k (evaluateRow x) r = 0 ↔ retained r x := by
    exact funext_iff
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, hRet] using h

private lemma affineHash_pair_fiber {v k : ℕ} {x y : Word₂ v} (hxy : x ≠ y) :
    Fintype.card (HashSeed v k) = (2^k*2^k)*
      (Finset.univ.filter (fun r : HashSeed v k => retained r x ∧ retained r y)).card := by
  have h := card_fiber_of_surjective (mapRows k ((evaluateRow x).prod (evaluateRow y)))
    (mapRows_surj k _ (evaluatePair_surjective hxy)) 0
  have hRet (r : HashSeed v k) : mapRows k ((evaluateRow x).prod (evaluateRow y)) r = 0 ↔
      retained r x ∧ retained r y := by
    constructor
    · intro he
      exact ⟨fun i => congrArg Prod.fst (congr_fun he i), fun i => congrArg Prod.snd (congr_fun he i)⟩
    · rintro ⟨hx, hy⟩
      exact funext fun i => Prod.ext (hx i) (hy i)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, mul_pow, hRet] using h

lemma affine_hash_unique_seeds {v k : ℕ} (hv : 0 < v) (T : Finset (Word₂ v))
    (hLo : 2*T.card ≤ 2^k) (hHi : 2^k ≤ 4*T.card) :
    Fintype.card (HashSeed v k) ≤ 8*(Finset.univ.filter
      (fun r : HashSeed v k => (T.filter (retained r)).card = 1)).card := by
  have hne : (0 : Word₂ v) ≠ 1 := by
    intro h
    exact zero_ne_one (congr_fun h ⟨0,hv⟩)
  let D := (Finset.univ.filter (fun r : HashSeed v k => retained r 0 ∧ retained r 1)).card
  have hTotal := affineHash_pair_fiber (k := k) hne
  have hq : 0 < 2^k := by positivity
  apply unique_count_ge T retained (2^k) D hLo hHi hTotal
  · intro x _
    have h := (affineHash_fiber (k := k) x).symm.trans hTotal
    rw [mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left hq h
  · intro a ha
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k*2^k)
      ((affineHash_pair_fiber (k := k) (Finset.mem_offDiag.mp ha).2.2).symm.trans hTotal)
/-- A common list of linearly many samples hits every event of density at least 1/8
when there are at most `2^w` events. -/
lemma fixed_seed_cover {U Seed : Type} [Fintype U] [Fintype Seed] [Nonempty Seed]
    (w : ℕ) (hU : Fintype.card U ≤ 2^w) (good : U → Finset Seed)
    (hGood : ∀ a, Fintype.card Seed ≤ 8*(good a).card) :
    ∃ sample : Fin (8*(w+1)) → Seed, ∀ a, ∃ j, sample j ∈ good a := by
  let m := 8*(w+1)
  let N := Fintype.card Seed
  let bad (a : U) : Finset Seed := Finset.univ \ good a
  let avoid (a : U) := Fintype.piFinset (fun _ : Fin m => bad a)
  have hBad₈ (a : U) : 2*(bad a).card^8 ≤ N^8 := by
    have hCard : (bad a).card + (good a).card = N := by
      simpa only [bad, N, Finset.card_univ] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (good a))
    have hBad : 8*(bad a).card ≤ 7*N := by have := hGood a; dsimp [N] at *; omega
    have hPow := Nat.pow_le_pow_left hBad 8
    rw [mul_pow, mul_pow] at hPow
    norm_num at hPow
    omega
  have hAvoid (a : U) : (avoid a).card ≤ N^m / 2^(w+1) := by
    dsimp only [avoid]
    rw [Fintype.card_piFinset_const]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have hPower := Nat.pow_le_pow_left (hBad₈ a) (w+1)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hPower
    simpa only [m, mul_comm] using hPower
  let failed := Finset.univ.biUnion avoid
  have hFailed : failed.card ≤ Fintype.card U * (N^m / 2^(w+1)) := by
    simpa only [failed, Finset.card_univ] using
      Finset.card_biUnion_le_card_mul Finset.univ avoid _ (fun a _ => hAvoid a)
  have hLess : failed.card < (Finset.univ : Finset (Fin m → Seed)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hBound : failed.card ≤ 2^w * (N^m / 2^(w+1)) :=
      hFailed.trans (Nat.mul_le_mul_right _ hU)
    have hDiv := Nat.mul_div_le (N^m) (2^(w+1))
    rw [pow_succ' 2 w, mul_assoc] at hDiv
    rw [pow_succ' 2 w] at hBound
    have hPos : 0 < N^m := pow_pos Fintype.card_pos _
    change failed.card < N^m
    omega
  obtain ⟨sample, -, hSample⟩ := Finset.exists_mem_notMem_of_card_lt_card hLess
  refine ⟨sample, ?_⟩
  intro a
  by_contra! h
  apply hSample
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Fintype.mem_piFinset.mpr
    (fun j => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h j⟩)⟩

private lemma choose_prefix {v : ℕ} (T : Finset (Word₂ v)) (hT : T.Nonempty) :
    ∃ k : Fin (v+2), 2*T.card ≤ 2^k.val ∧ 2^k.val ≤ 4*T.card := by
  let k := Nat.clog 2 T.card
  have hTpos := Finset.card_pos.mpr hT
  have hTV : T.card ≤ 2^v := by
    simpa [Fintype.card_fun, ZMod.card] using T.card_le_univ
  have hkv : k ≤ v := Nat.clog_le_of_le_pow hTV
  have hlow : T.card ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hhigh : 2^k ≤ 2*T.card := by
    by_cases h : 1 < T.card
    · have hl : k-1 < k := by
        dsimp [k]
        have hpos := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (y := 0)).mpr (by simpa using h)
        omega
      have ht : 2^(k-1) < T.card := Nat.pow_lt_of_lt_clog hl
      rw [show k = k-1+1 by omega, pow_succ']
      apply Nat.mul_le_mul_left
      simpa using ht.le
    · have hn : T.card = 1 := by omega
      simp [k, hn]
  refine ⟨⟨k+1, by omega⟩, ?_, ?_⟩ <;> simp only [pow_succ']
  · exact Nat.mul_le_mul_left _ hlow
  · exact (Nat.mul_le_mul_left 2 hhigh).trans_eq (by ring)

/-- Fix a polynomial number of affine hashes that isolate every nonempty member of
an arbitrary family indexed by `w` input bits. Each hash uses at most `v+1` rows. -/
lemma affine_hash_common_seeds {v : ℕ} (hv : 0 < v) (w : ℕ)
    (T : (Fin w → Bool) → Finset (Word₂ v)) :
    ∃ samples : (k : Fin (v+2)) → Fin (8*(w+1)) → HashSeed v k.val,
      ∀ a, (T a).Nonempty → ∃ k j, ((T a).filter (retained (samples k j))).card = 1 := by
  classical
  have h (k : Fin (v+2)) : ∃ sample : Fin (8*(w+1)) → HashSeed v k.val,
      ∀ a, 2*(T a).card ≤ 2^k.val → 2^k.val ≤ 4*(T a).card →
        ∃ j, ((T a).filter (retained (sample j))).card = 1 := by
    let U := {a : Fin w → Bool // 2*(T a).card ≤ 2^k.val ∧ 2^k.val ≤ 4*(T a).card}
    have hCard : Fintype.card U ≤ 2^w := by
      have : Fintype.card U ≤ Fintype.card (Fin w → Bool) := Fintype.card_subtype_le _
      simpa [Fintype.card_fun] using this
    let good (a : U) := Finset.univ.filter fun r : HashSeed v k.val =>
      ((T a.val).filter (retained r)).card = 1
    obtain ⟨sample, hs⟩ := fixed_seed_cover w hCard good
      (fun a => affine_hash_unique_seeds hv (T a.val) a.property.1 a.property.2)
    refine ⟨sample, fun a hlo hhi => ?_⟩
    obtain ⟨j, hj⟩ := hs ⟨a,hlo,hhi⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  choose samples hs using h
  refine ⟨samples, fun a ha => ?_⟩
  obtain ⟨k, hlo, hhi⟩ := choose_prefix (T a) ha
  obtain ⟨j, hj⟩ := hs k a hlo hhi
  exact ⟨k, j, hj⟩

private def bitField (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma field02 (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private lemma bitField_eq_one (b : Bool) : decide (bitField b = 1) = b := by
  cases b <;> decide

private lemma fieldBool_xor (a b : ZMod 2) :
    decide (a+b = 1) = ((decide (a=1)) ^^ (decide (b=1))) := by decide +revert

private lemma realizes_scalar_xor {n k l : ℕ} {f g : Bits n → Bool}
    (hf : Realizes (scalar f) k) (hg : Realizes (scalar g) l) :
    Realizes (scalar fun x => f x ^^ g x) (k+l+25) := by
  let P (x : Bits 2) : Prop := (x 0 ^^ x 1) = true
  have hC : Realizes (scalar fun x : Bits 2 => x 0 ^^ x 1) 25 := by
    have h := realizes_truth_table P
    have hc : (Finset.univ.filter P).card ≤ 4 := by
      simpa [Fintype.card_fun] using (Finset.univ.filter P).card_le_univ
    have h' := realizes_mono h (by omega : (Finset.univ.filter P).card*(2*2+2)+1 ≤ 25)
    apply realizes_congr h'
    intro x
    funext i
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [scalar, P, h0, h1]
  exact realizes_comp (realizes_join hf hg) hC

private lemma realizes_field_sum {n : ℕ} {α : Type} (S : Finset α) (f : α → Bits n → ZMod 2)
    (c : ℕ) (hf : ∀ a ∈ S, Realizes (scalar fun x => decide (f a x = 1)) c) :
    Realizes (scalar fun x => decide ((∑ a ∈ S, f a x) = 1)) (S.card*(c+25)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [scalar] using realizes_const n false
  | @insert a S ha ih =>
      have hS := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have h := realizes_scalar_xor (hf a (Finset.mem_insert_self a S)) hS
      rw [Finset.card_insert_of_notMem ha]
      have hCost : (S.card+1)*(c+25)+1 = c+(S.card*(c+25)+1)+25 := by ring
      rw [hCost]
      apply realizes_congr h
      intro x
      funext i
      simp only [scalar, Finset.sum_insert ha, fieldBool_xor]

private lemma realizes_hash_input_bit {v : ℕ} (coeff : Word₂ v) (i : Fin v) :
    Realizes (scalar fun x : Bits v => decide (coeff i * bitField (x i) = 1)) 1 := by
  obtain h | h := field02 (coeff i)
  · simpa [h, scalar] using realizes_const v false
  · simp only [h, one_mul, bitField_eq_one]
    exact realizes_mono (realizes_bit i) (by decide)

private lemma field_zero_iff_false (a b : ZMod 2) :
    decide (a+b=0) = if b = 0 then !(decide (a = 1)) else decide (a = 1) := by decide +revert

private lemma realizes_affineRow {v : ℕ} (r : AffineRow v) :
    Realizes (scalar fun x : Bits v => decide (evaluateRow (bitField ∘ x) r = 0)) (26*v+2) := by
  have h : Realizes (scalar fun x : Bits v => decide ((∑ i, r.1 i * bitField (x i)) = 1)) (26*v+1) := by
    simpa [Nat.mul_comm] using realizes_field_sum Finset.univ
      (fun (i : Fin v) (x : Bits v) => r.1 i * bitField (x i)) 1
      (fun i _ => realizes_hash_input_bit r.1 i)
  by_cases hzero : r.2 = 0
  · apply realizes_congr (realizes_scalar_not h)
    intro x
    funext i
    change (!(decide ((∑ i, r.1 i * bitField (x i)) = 1))) =
      decide ((∑ i, r.1 i * bitField (x i)) + r.2 = 0)
    rw [field_zero_iff_false, if_pos hzero]
  · apply realizes_congr (realizes_mono h (by omega : 26*v+1 ≤ 26*v+2))
    intro x
    funext i
    change decide ((∑ i, r.1 i * bitField (x i)) = 1) =
      decide ((∑ i, r.1 i * bitField (x i)) + r.2 = 0)
    rw [field_zero_iff_false, if_neg hzero]

private lemma realizes_affine_hash {v k : ℕ} (r : HashSeed v k) :
    Realizes (scalar fun x : Bits v => decide (retained r (bitField ∘ x))) (k*(26*v+3)+1) := by
  have h := realizes_all Finset.univ (fun (i : Fin k) (x : Bits v) =>
    decide (evaluateRow (bitField ∘ x) (r i) = 0)) (fun _ => 26*v+2)
    (fun i _ => realizes_affineRow (r i))
  have hCost : (∑ _i : Fin k, (26*v+2))+(Finset.univ : Finset (Fin k)).card+1 = k*(26*v+3)+1 := by
    simp [Nat.mul_add, Nat.add_assoc]
    omega
  rw [hCost] at h
  apply realizes_congr h
  intro x
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [scalar, retained]
  exact (@decide_eq_true_iff (retained r (bitField ∘ x)) (Classical.propDecidable _)).symm

private lemma realizes_padded_splice {n start copyLen cap : ℕ} (headBits tailBits : List Bool)
    (hCopy : start+copyLen ≤ n) (hCap : headBits.length+copyLen+tailBits.length ≤ cap) :
    Realizes (fun x : Bits n =>
      pad cap (headBits ++ ((List.ofFn x).drop start).take copyLen ++ tailBits)) (paddedWidth cap) := by
  let len := headBits.length+copyLen+tailBits.length
  let pre := (natCode len ++ List.replicate (cap-len) false) ++ headBits
  let post := tailBits ++ List.replicate (cap-len) false
  have hLength : (spliceSymbols pre post hCopy).length = paddedWidth cap := by
    simp only [spliceSymbols,List.length_append,List.length_map,List.length_ofFn,
      pre,post,natCode,List.length_replicate,List.length_singleton,paddedWidth]
    dsimp [len]
    omega
  apply realizes_congr (realizes_symbolicBits _ hLength)
  intro x
  apply List.ofFn_injective
  rw [symbolicBits_values, spliceSymbols_values]
  have hCopyLen : (((List.ofFn x).drop start).take copyLen).length = copyLen := by
    rw [List.length_take,List.length_drop,List.length_ofFn]
    omega
  have hRawLen : (headBits ++ ((List.ofFn x).drop start).take copyLen ++ tailBits).length = len := by
    simp only [List.length_append,hCopyLen,len]
  rw [ofFn_pad_data (hRawLen.symm ▸ hCap), hRawLen]
  simp [pre, post, List.append_assoc]

private def nullDescription : Description := ⟨0,[.const false],0⟩

private lemma nullQuery_decodes {cap : ℕ} (hc : 7 ≤ cap) :
    decodedPadded cap (pad cap (nullDescription.encode [])) = some nullDescription := by
  rw [decodedPadded, unpad_pad (by exact hc : (nullDescription.encode []).length ≤ cap)]
  exact decode_encode (d := nullDescription) (by decide) []

private lemma nullDescription_card : nullDescription.sol.card = 0 := by
  simp [Description.sol, Description.eval, nullDescription, Gate.value]

private structure SourceShape (s : ℕ) where
  arity : Fin (s+1)
  gateCount : Fin (s+1)
  actualLength : Fin (s+1)
  output : Fin (s+1)
  gateEnd : Fin (paddedWidth s+1)
  deriving DecidableEq, Fintype

private def SourceShape.ready {s : ℕ} (v : ℕ) (q : SourceShape s) : Prop :=
  q.arity.val ≤ v ∧ q.output.val < q.arity.val+q.gateCount.val ∧
    shapeStart s q.arity.val q.gateCount.val ≤ q.gateEnd.val ∧
    q.gateEnd.val+(natCode q.output.val).length ≤ s+1+q.actualLength.val

private def SourceShape.start {s v : ℕ} (q : SourceShape s) (hq : q.ready v) : Fin (paddedWidth s+1) :=
  ⟨shapeStart s q.arity.val q.gateCount.val, hq.2.2.1.trans_lt q.gateEnd.isLt⟩

private def SourceShape.recognizes {s : ℕ} (v : ℕ) (q : SourceShape s) (x : Bits (paddedWidth s)) : Bool :=
  if hq : q.ready v then
    shapeRecognized q.arity.val q.gateCount.val q.actualLength.val q.output.val (q.start hq) q.gateEnd x
  else false

private lemma SourceShape.sound {s v : ℕ} {q : SourceShape s} {x : Bits (paddedWidth s)}
    (hq : q.ready v) (h : q.recognizes v x = true) :
    ∃ d, decodedPadded s x = some d ∧ d.inputs = q.arity.val ∧
      d.gates.length = q.gateCount.val ∧ d.output = q.output.val ∧
      ((List.ofFn x).drop (q.start hq).val).take (q.gateEnd.val-(q.start hq).val) = d.gates.flatMap gateCode := by
  apply shapeRecognized_sound rfl (by have := q.actualLength.isLt; omega) hq.2.2.2 hq.2.1
  simpa only [SourceShape.recognizes, dif_pos hq] using h

private lemma SourceShape.complete {s v : ℕ} {x : Bits (paddedWidth s)} {d : Description}
    (h : decodedPadded s x = some d) (hd : d.inputs ≤ v) :
    ∃ q : SourceShape s, q.recognizes v x = true := by
  obtain ⟨l,a,b,hi,hg,ho,hout,ha,hab,hb,hyes⟩ := shapeRecognized_complete h
  let q : SourceShape s := ⟨⟨d.inputs, by omega⟩,⟨d.gates.length, by omega⟩,l,
    ⟨d.output, by omega⟩,b⟩
  have hReady : q.ready v := ⟨hd,hout, ha ▸ hab,hb⟩
  refine ⟨q, ?_⟩
  simp only [SourceShape.recognizes, dif_pos hReady]
  have hStart : q.start hReady = a := Fin.ext ha.symm
  simpa only [hStart] using hyes

private def sourceGuardCost (s : ℕ) : ℕ :=
  let width := paddedWidth s
  5*(2*width+1+(width+1+s*((width+1)*((width+1)*(Fintype.card (GateIndex width)*(2*width+2)+3)+1))))+6

private lemma SourceShape.realizes {s : ℕ} (v : ℕ) (q : SourceShape s) :
    Realizes (scalar (q.recognizes v)) (sourceGuardCost s) := by
  by_cases hq : q.ready v
  · have h := realizes_shapeRecognized (start := q.start hq) (finish := q.gateEnd)
      (n := q.arity.val) (k := q.gateCount.val) rfl (by have := q.actualLength.isLt; omega) hq.2.2.2
    have hg : q.gateCount.val ≤ s := by have := q.gateCount.isLt; omega
    apply realizes_congr (realizes_mono (b := sourceGuardCost s) h ?_)
    · intro x
      funext i
      change shapeRecognized q.arity.val q.gateCount.val q.actualLength.val q.output.val
        (q.start hq) q.gateEnd x = q.recognizes v x
      unfold SourceShape.recognizes
      rw [dif_pos hq]
    · unfold sourceGuardCost
      dsimp only
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _) _)) _
  · apply realizes_congr (realizes_mono (b := sourceGuardCost s) (realizes_const (paddedWidth s) false)
      (by
        unfold sourceGuardCost
        exact (Nat.le_add_left 1 _).trans (Nat.add_le_add_left (by decide : 1 ≤ 6) _)))
    intro x
    funext i
    change false = q.recognizes v x
    unfold SourceShape.recognizes
    rw [dif_neg hq]

private def zeroExtend {n : ℕ} (v : ℕ) (x : Bits n) : Bits v :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else false

private lemma zeroExtend_realizes (n v : ℕ) : Realizes (zeroExtend (n := n) v) v := by
  have h (i : Fin v) : Realizes (scalar fun x : Bits n => zeroExtend v x i) 1 := by
    by_cases hi : i.val < n
    · simpa [zeroExtend, hi] using realizes_mono (realizes_bit ⟨i.val,hi⟩) (by decide : 0 ≤ 1)
    · simpa [zeroExtend, hi] using realizes_const n false
  simpa using realizes_vector _ (fun _ => 1) h

private lemma bitField_injective : Function.Injective bitField := by
  intro b c he
  cases b <;> cases c <;> simp [bitField] at he ⊢

private def embedWitness {n v : ℕ} (h : n ≤ v) : Bits n ↪ Word₂ v where
  toFun x := bitField ∘ zeroExtend v x
  inj' := by
    intro x y e
    funext i
    have hL := congr_fun e (Fin.castLE h i)
    apply bitField_injective
    simpa [zeroExtend, i.isLt] using hL

private def sourceWitnesses (s v : ℕ) (x : Bits (paddedWidth s)) : Finset (Word₂ v) :=
  match decodedPadded s x with
  | none => ∅
  | some d => if h : d.inputs ≤ v then d.sol.map (embedWitness h) else ∅

private lemma sourceWitnesses_eq {s v : ℕ} {x : Bits (paddedWidth s)} {d : Description}
    (h : decodedPadded s x = some d) (hd : d.inputs ≤ v) :
    sourceWitnesses s v x = d.sol.map (embedWitness hd) := by
  simp [sourceWitnesses,h,hd]

private lemma sourceWitnesses_nonempty {s v : ℕ} (x : Bits (paddedWidth s)) :
    (sourceWitnesses s v x).Nonempty ↔ CappedSAT s v x := by
  cases he : decodedPadded s x with
  | none => simp [sourceWitnesses, CappedSAT, he]
  | some d =>
      by_cases hv : d.inputs ≤ v <;> simp [sourceWitnesses, CappedSAT, he, hv]

private lemma hash_input_realizes {v k : ℕ} (R : HashSeed v k) (n : ℕ) :
    Realizes (scalar fun x : Bits n => decide (retained R (bitField ∘ zeroExtend v x)))
      (v+(k*(26*v+3)+1)) := realizes_comp (zeroExtend_realizes n v) (realizes_affine_hash R)

private lemma appendRestriction_encode {n : ℕ} (C H : Circuit n 1) :
    (exportDescription (appendRestriction C H)).encode [] =
      (natCode n ++ natCode (C.size+H.size+1)) ++ C.gates.flatMap gateCode ++
      ((restrictionSuffix C.size (C.outputs 0) H).flatMap gateCode ++ natCode (n+C.size+H.size)) := by
  simp [Description.encode,exportDescription,appendRestriction,restrictionSuffix,Circuit.size,
    List.flatMap_append, List.append_assoc, Nat.add_assoc]

private lemma decodedPadded_valid {s : ℕ} {x : Bits (paddedWidth s)} {d : Description}
    (h : decodedPadded s x = some d) : d.Valid := by
  cases he : unpad s x with
  | none => simp [decodedPadded,he] at h
  | some w =>
      have hw : decode w = some d := by simpa [decodedPadded,he] using h
      exact (decode_sound hw).1

private def promiseCap (s v : ℕ) : ℕ := 4096*(s+v+2)^4

private lemma restriction_fits {s v k n : ℕ} (hk : k ≤ v+1) (hn : n ≤ v)
    (C H : Circuit n 1) (hC : C.size ≤ s) (hH : H.size ≤ v+(k*(26*v+3)+1)) :
    ((exportDescription (appendRestriction C H)).encode []).length ≤ promiseCap s v := by
  let x := s+v+2
  let E := appendRestriction C H
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hMul : k*(26*v+3) ≤ 26*x^2 := by
    calc
      _ ≤ x*(26*x) := Nat.mul_le_mul (by dsimp [x]; omega) (by dsimp [x]; omega)
      _ = _ := by ring
  have hE : E.size ≤ 30*x^2 := by
    dsimp only [E]
    rw [appendRestriction_size]
    dsimp [x] at *
    nlinarith only [hC,hH,hMul]
  have hBound := encode_length_le (exportDescription E) (exportDescription_valid E)
  change ((exportDescription E).encode []).length ≤ (E.size+1)*(2*(n+E.size)+6) at hBound
  calc
    _ ≤ (E.size+1)*(2*(n+E.size)+6) := hBound
    _ ≤ (31*x^2)*(64*x^2) := Nat.mul_le_mul
      (by nlinarith only [hE,hx]) (by
        have hn' : n ≤ x := by dsimp [x]; omega
        have hx' : x ≤ x^2 := by nlinarith only [hx, Nat.mul_le_mul_right x hx]
        have h6 : 6 ≤ 2*x^2 := by nlinarith only [hx, Nat.mul_le_mul_right x hx]
        nlinarith only [hn', hx', h6, hE])
    _ ≤ promiseCap s v := by
      have hPow : (31*x^2)*(64*x^2) = 1984*x^4 := by ring
      rw [hPow]
      exact Nat.mul_le_mul_right _ (by decide)

private lemma seven_le_promiseCap (s v : ℕ) : 7 ≤ promiseCap s v := by
  have hp : 1 ≤ (s+v+2)^4 := Nat.one_le_pow _ _ (by omega)
  exact (by decide : 7 ≤ 4096*1).trans (Nat.mul_le_mul_left _ hp)

private def restrictionHeader {s : ℕ} (q : SourceShape s) (H : Circuit q.arity.val 1) : List Bool :=
  natCode q.arity.val ++ natCode (q.gateCount.val+H.size+1)

private def restrictionTrailer {s : ℕ} (q : SourceShape s) (H : Circuit q.arity.val 1) : List Bool :=
  (restrictionSuffix q.gateCount.val q.output.val H).flatMap gateCode ++
    natCode (q.arity.val+q.gateCount.val+H.size)

private def spliceRestriction {s v : ℕ} (q : SourceShape s) (hq : q.ready v) (H : Circuit q.arity.val 1)
    (x : Bits (paddedWidth s)) : List Bool :=
  restrictionHeader q H ++ ((List.ofFn x).drop (q.start hq).val).take
    (q.gateEnd.val-(q.start hq).val) ++ restrictionTrailer q H

private def restrictionLength {s v : ℕ} (q : SourceShape s) (hq : q.ready v) (H : Circuit q.arity.val 1) : ℕ :=
  (restrictionHeader q H).length + (q.gateEnd.val-(q.start hq).val) + (restrictionTrailer q H).length

private lemma copyInterval_fits {s v : ℕ} (q : SourceShape s) (hq : q.ready v) :
    (q.start hq).val + (q.gateEnd.val-(q.start hq).val) ≤ paddedWidth s := by
  have hs : (q.start hq).val ≤ q.gateEnd.val := hq.2.2.1
  have hf := q.gateEnd.isLt
  omega

private lemma spliceRestriction_length {s v : ℕ} (q : SourceShape s) (hq : q.ready v)
    (H : Circuit q.arity.val 1) (x : Bits (paddedWidth s)) :
    (spliceRestriction q hq H x).length = restrictionLength q hq H := by
  have hFit := copyInterval_fits q hq
  have hLen : q.gateEnd.val-(q.start hq).val ≤ paddedWidth s-(q.start hq).val := by omega
  simp [spliceRestriction, restrictionLength, List.length_take, hLen, Nat.add_assoc]

private def nullQuery (s v : ℕ) : Bits (paddedWidth (promiseCap s v)) :=
  pad (promiseCap s v) (nullDescription.encode [])

private def shapeQuery {s : ℕ} (v : ℕ) (q : SourceShape s) (H : Circuit q.arity.val 1)
    (x : Bits (paddedWidth s)) : Bits (paddedWidth (promiseCap s v)) :=
  if hq : q.ready v then
    if restrictionLength q hq H ≤ promiseCap s v ∧ q.recognizes v x = true then
      pad (promiseCap s v) (spliceRestriction q hq H x)
    else nullQuery s v
  else nullQuery s v

private def queryCost (s v : ℕ) : ℕ := paddedWidth (promiseCap s v) *
  (paddedWidth (promiseCap s v)+sourceGuardCost s+2)

private lemma realizes_constant_query {s v : ℕ} :
    Realizes (fun _ : Bits (paddedWidth s) => nullQuery s v) (queryCost s v) := by
  have h := realizes_vector (fun _ : Bits (paddedWidth s) => nullQuery s v) (fun _ => 1)
    (fun i => realizes_const (paddedWidth s) (nullQuery s v i))
  apply realizes_mono h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
  unfold queryCost
  exact Nat.le_mul_of_pos_right _ (by omega)

private lemma SourceShape.query_realizes {s : ℕ} (v : ℕ) (q : SourceShape s) (H : Circuit q.arity.val 1) :
    Realizes (shapeQuery v q H) (queryCost s v) := by
  by_cases hq : q.ready v
  · by_cases hFit : restrictionLength q hq H ≤ promiseCap s v
    · have hSplice := realizes_padded_splice (restrictionHeader q H) (restrictionTrailer q H)
        (copyInterval_fits q hq) hFit
      apply realizes_congr (realizes_guard_override _ (nullQuery s v) (q.recognizes v) hSplice (q.realizes v))
      intro x
      unfold shapeQuery
      rw [dif_pos hq]
      cases h : q.recognizes v x <;> simp [hFit, spliceRestriction]
    · apply realizes_congr realizes_constant_query
      intro x
      simp [shapeQuery, hq, hFit]
  · apply realizes_congr realizes_constant_query
    intro x
    simp [shapeQuery, hq]

private lemma mem_sol_iff {d : Description} {y : Bits d.inputs} : y ∈ d.sol ↔ d.eval y = true := by
  simp [Description.sol]

private lemma restricted_sol_card {v k n : ℕ} (hn : n ≤ v) (R : HashSeed v k)
    (d : Description) (hd : d.Valid) (hInputs : d.inputs = n) (H : Circuit n 1)
    (hH : ∀ y : Bits n, H.eval y = scalar (fun x => decide (retained R (bitField ∘ zeroExtend v x))) y) :
    ∃ E : Description, E.Valid ∧ E.inputs = n ∧
      E.sol.card = ((d.sol.map (embedWitness (hInputs ▸ hn))).filter (retained R)).card ∧
      (E.encode []).length = ((exportDescription (appendRestriction (hInputs ▸ descriptionCircuit d hd) H)).encode []).length ∧
      E = exportDescription (appendRestriction (hInputs ▸ descriptionCircuit d hd) H) := by
  subst n
  let E := exportDescription (appendRestriction (descriptionCircuit d hd) H)
  refine ⟨E, exportDescription_valid _, rfl, ?_, rfl, rfl⟩
  have hset : E.sol = d.sol.filter (fun y => retained R (embedWitness hn y)) := by
    apply @Finset.ext (Bits d.inputs)
    intro y
    have he : E.eval y = (appendRestriction (descriptionCircuit d hd) H).eval y 0 := rfl
    refine (mem_sol_iff (d := E) (y := y)).trans ?_
    refine Iff.trans ?_ Finset.mem_filter.symm
    rw [he, appendRestriction_eval, hH]
    change (d.eval y && decide (retained R (embedWitness hn y))) = true ↔ _
    simp [mem_sol_iff (d := d)]
  rw [hset, Finset.filter_map, Finset.card_map]
  rfl

private lemma castCircuit_data {n m : ℕ} (h : n = m) (C : Circuit n 1) :
    (h ▸ C : Circuit m 1).size = C.size ∧ (h ▸ C : Circuit m 1).outputs 0 = C.outputs 0 ∧
      (h ▸ C : Circuit m 1).gates = C.gates := by subst m; exact ⟨rfl,rfl,rfl⟩

private lemma shapeQuery_decodes {s v k : ℕ} (q : SourceShape s) (R : HashSeed v k) (hk : k ≤ v+1)
    (H : Circuit q.arity.val 1) (hH : H.size ≤ v+(k*(26*v+3)+1))
    (hEval : ∀ y, H.eval y = scalar (fun x => decide (retained R (bitField ∘ zeroExtend v x))) y)
    {x : Bits (paddedWidth s)} (h : q.recognizes v x = true) :
    ∃ E, decodedPadded (promiseCap s v) (shapeQuery v q H x) = some E ∧
      E.inputs ≤ v ∧ E.sol.card = ((sourceWitnesses s v x).filter (retained R)).card := by
  have hq : q.ready v := by
    by_contra hn
    simp [SourceShape.recognizes, hn] at h
  obtain ⟨d, hd, hi, hg, ho, hcopy⟩ := q.sound hq h
  obtain ⟨E, hValid, hInputs, hCard, _, hE⟩ := restricted_sol_card hq.1 R d
    (decodedPadded_valid hd) hi H hEval
  have hSource : sourceWitnesses s v x = d.sol.map (embedWitness (hi ▸ hq.1)) := sourceWitnesses_eq hd _
  obtain ⟨hSize, hOut, hGates⟩ := castCircuit_data hi (descriptionCircuit d (decodedPadded_valid hd))
  have hg' : (hi ▸ descriptionCircuit d (decodedPadded_valid hd) : Circuit q.arity.val 1).size = q.gateCount.val :=
    hSize.trans hg
  have ho' : (hi ▸ descriptionCircuit d (decodedPadded_valid hd) : Circuit q.arity.val 1).outputs 0 = q.output.val :=
    hOut.trans ho
  have hs' : (hi ▸ descriptionCircuit d (decodedPadded_valid hd) : Circuit q.arity.val 1).gates = d.gates := hGates
  have hGate := hg'.trans_le (Nat.le_of_lt_succ q.gateCount.isLt)
  have hFit : (E.encode []).length ≤ promiseCap s v := by
    rw [hE]
    exact restriction_fits hk hq.1 _ _ hGate hH
  have hRaw : spliceRestriction q hq H x = E.encode [] := by
    rw [hE, appendRestriction_encode, hg', ho', hs']
    simp [spliceRestriction, restrictionHeader, restrictionTrailer, hcopy, List.append_assoc]
  have hLen : restrictionLength q hq H ≤ promiseCap s v := by
    rw [← spliceRestriction_length q hq H x, hRaw]
    exact hFit
  refine ⟨E, ?_, hInputs.trans_le hq.1, by rwa [hSource]⟩
  have hQuery : shapeQuery v q H x = pad (promiseCap s v) (E.encode []) := by
    unfold shapeQuery
    rw [dif_pos hq, if_pos ⟨hLen,h⟩, hRaw]
  rw [hQuery, decodedPadded, unpad_pad hFit]
  exact decode_encode hValid []

private lemma shapeQuery_mismatch {s v : ℕ} (q : SourceShape s) (H : Circuit q.arity.val 1)
    (x : Bits (paddedWidth s)) (h : q.recognizes v x ≠ true) :
    decodedPadded (promiseCap s v) (shapeQuery v q H x) = some nullDescription := by
  have hEq : shapeQuery v q H x = nullQuery s v := by
    by_cases hq : q.ready v <;> simp [shapeQuery, hq, h]
  rw [hEq]
  exact nullQuery_decodes (seven_le_promiseCap s v)

private def shapeGuard (s v : ℕ) (x : Bits (paddedWidth s)) : Bool :=
  decide (∃ q : SourceShape s, q.recognizes v x = true)

private def guardCost (s : ℕ) : ℕ := Fintype.card (SourceShape s)*(sourceGuardCost s+1)+1

private lemma shapeGuard_realizes (s v : ℕ) : Realizes (scalar (shapeGuard s v)) (guardCost s) := by
  have h := realizes_any Finset.univ (fun (q : SourceShape s) => q.recognizes v)
    (fun _ => sourceGuardCost s) (fun q _ => q.realizes v)
  have hCost : (∑ _ : SourceShape s, sourceGuardCost s) + Fintype.card (SourceShape s) + 1 =
      guardCost s := by simp [guardCost, mul_add]
  have he : Realizes (scalar fun x => decide (∃ q ∈ (Finset.univ : Finset (SourceShape s)),
      (q : SourceShape s).recognizes v x = true)) (guardCost s) := by
    rw [← hCost]
    exact h
  apply realizes_congr he
  intro x
  funext i
  change decide (∃ q ∈ (Finset.univ : Finset (SourceShape s)),
      q.recognizes v x = true) = shapeGuard s v x
  unfold shapeGuard
  simp

private lemma shapeGuard_iff {s v : ℕ} (x : Bits (paddedWidth s)) :
    shapeGuard s v x = true ↔ ∃ d, decodedPadded s x = some d ∧ d.inputs ≤ v := by
  simp only [shapeGuard, decide_eq_true_eq]
  constructor
  · rintro ⟨q, h⟩
    have hq : q.ready v := by
      by_contra hn
      simp [SourceShape.recognizes, hn] at h
    obtain ⟨d, hd, hi, _⟩ := q.sound hq h
    exact ⟨d, hd, hi.trans_le hq.1⟩
  · rintro ⟨d, hd, hv⟩
    exact SourceShape.complete hd hv

private abbrev QueryIndex (s v : ℕ) := Fin (v+2) × Fin (8*(paddedWidth s+1)) × SourceShape s

private lemma promise_transfer_aux (s v : ℕ) (hv : 1 ≤ v)
    (C : Circuit (paddedWidth (promiseCap s v)) 1) (hC : SeparatesUnique (promiseCap s v) v C) :
    satComplexity s v ≤ (guardCost s + Fintype.card (QueryIndex s v)*(queryCost s v+C.size+1)+2 : ℕ) := by
  obtain ⟨samples, hSamples⟩ := affine_hash_common_seeds hv (paddedWidth s) (sourceWitnesses s v)
  have hHash (a : QueryIndex s v) := hash_input_realizes (samples a.1 a.2.1) a.2.2.arity.val
  choose H hSize hEval using hHash
  let query (a : QueryIndex s v) := shapeQuery v a.2.2 (H a)
  apply sat_le_of_restriction_queries (queryCost s v) (guardCost s) (shapeGuard s v) query
    shapeGuard_iff (shapeGuard_realizes s v) (fun a => a.2.2.query_realizes v (H a)) _ _ C hC
  · intro x hSat
    obtain ⟨k, j, hCount⟩ := hSamples x ((sourceWitnesses_nonempty x).mpr hSat)
    obtain ⟨d, hd, hv', _⟩ := hSat
    obtain ⟨q, hq⟩ := SourceShape.complete hd hv'
    let a : QueryIndex s v := (k,j,q)
    have hk : k.val ≤ v+1 := by have := k.isLt; omega
    obtain ⟨E, he, hi, hCard⟩ := shapeQuery_decodes q (samples k j) hk (H a) (hSize a) (hEval a) hq
    exact ⟨a,E,he,hi,hCard.trans hCount⟩
  · intro x _ hNull a
    by_cases hq : a.2.2.recognizes v x = true
    · have hk : a.1.val ≤ v+1 := by have := a.1.isLt; omega
      obtain ⟨E, he, hi, hCard⟩ := shapeQuery_decodes a.2.2 (samples a.1 a.2.1) hk (H a) (hSize a) (hEval a) hq
      have hEmpty := Finset.not_nonempty_iff_eq_empty.mp (fun h => hNull ((sourceWitnesses_nonempty x).mp h))
      exact ⟨E,he,hi,by simp [hCard, hEmpty]⟩
    · exact ⟨nullDescription,shapeQuery_mismatch a.2.2 (H a) x hq, Nat.zero_le _, nullDescription_card⟩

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

private lemma sourceShape_card (s : ℕ) :
    Fintype.card (SourceShape s) ≤ (s+1)^4*(paddedWidth s+1) := by
  let f (q : SourceShape s) : Fin (s+1) × Fin (s+1) × Fin (s+1) × Fin (s+1) × Fin (paddedWidth s+1) :=
    (q.arity, q.gateCount, q.actualLength, q.output, q.gateEnd)
  have h : Function.Injective f := by
    rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    rfl
  refine (Fintype.card_le_of_injective f h).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

private lemma promise_polynomial_bound :
    ∃ d e : ℕ, 1 ≤ d ∧ ∀ s v,
      guardCost s + Fintype.card (QueryIndex s v)*(queryCost s v+1)+2 ≤ d*(s+v+2)^e := by
  let base (a : ℕ × ℕ) := a.1+a.2+2
  let P := polynomialBound base
  have hp (x : ℕ × ℕ) : 1 ≤ base x := by dsimp [base]; omega
  have hAdd {f g : ℕ × ℕ → ℕ} (hf : P f) (hg : P g) : P (fun x => f x + g x) :=
    polynomialBound_add hp hf hg
  have hMul {f g : ℕ × ℕ → ℕ} (hf : P f) (hg : P g) : P (fun x => f x * g x) :=
    polynomialBound_mul hf hg
  have hConst (n : ℕ) : P (fun _ => n) := polynomialBound_const base n
  have hS : P Prod.fst := polynomialBound_le (polynomialBound_base base) (fun a => by dsimp [base]; omega)
  have hV : P Prod.snd := polynomialBound_le (polynomialBound_base base) (fun a => by dsimp [base]; omega)
  have hWidth {f : ℕ × ℕ → ℕ} (hf : P f) : P (fun x => paddedWidth (f x)) :=
    hAdd (hMul (hConst 2) hf) (hConst 1)
  have hW := hWidth hS
  have hW1 := hAdd hW (hConst 1)
  have hShape : P (fun x => Fintype.card (SourceShape x.1)) :=
    polynomialBound_le (hMul (polynomialBound_power (hAdd hS (hConst 1)) 4) hW1) (fun x => sourceShape_card x.1)
  have hGate : P (fun x => Fintype.card (GateIndex (paddedWidth x.1))) := by
    simp only [GateIndex, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
    exact hAdd (hConst 2) (hAdd hW1 (hMul (hConst 2) (hMul hW1 hW1)))
  have hDouble := hMul (hConst 2) hW
  have hEdges := hMul hGate (hAdd hDouble (hConst 2))
  have hParser := hMul hW1 (hAdd (hMul hW1 (hAdd hEdges (hConst 3))) (hConst 1))
  have hScan : P (fun x => sourceGuardCost x.1) :=
    hAdd (hMul (hConst 5) (hAdd (hAdd hDouble (hConst 1)) (hAdd hW1 (hMul hS hParser)))) (hConst 6)
  have hGuard : P (fun x => guardCost x.1) := hAdd (hMul hShape (hAdd hScan (hConst 1))) (hConst 1)
  have hQueries : P (fun x => Fintype.card (QueryIndex x.1 x.2)) := by
    simp only [QueryIndex, Fintype.card_prod, Fintype.card_fin]
    exact hMul (hAdd hV (hConst 2)) (hMul (hMul (hConst 8) hW1) hShape)
  have hCap : P (fun x => promiseCap x.1 x.2) :=
    hMul (hConst 4096) (polynomialBound_power (polynomialBound_base base) 4)
  have hQW := hWidth hCap
  have hQ : P (fun x => queryCost x.1 x.2) := hMul hQW (hAdd (hAdd hQW hScan) (hConst 2))
  obtain ⟨d,e,h⟩ := hAdd (hAdd hGuard (hMul hQueries (hAdd hQ (hConst 1)))) (hConst 2)
  refine ⟨d+1,e,by omega,fun s v => (h (s,v)).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.le_succ d)

/-- Lemma 3.3, with polynomial encoding and circuit overheads fixed before the separator. -/
theorem solution :
    ∃ c k d e : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ s v : ℕ, 1 ≤ v → v ≤ s →
      ∀ C : Circuit (paddedWidth (c*(s+v+2)^k)) 1,
        SeparatesUnique (c*(s+v+2)^k) v C →
        satComplexity s v ≤ (d*(s+v+2)^e*(C.size+1) : ℕ) := by
  obtain ⟨d,e,hd,hBound⟩ := promise_polynomial_bound
  refine ⟨4096,4,d,e,by decide,hd,fun s v hv _ C hC => ?_⟩
  apply (promise_transfer_aux s v hv C hC).trans
  apply ENat.natCast_le_natCast.mpr
  apply le_trans _ (Nat.mul_le_mul_right _ (hBound s v))
  have hr : (guardCost s + Fintype.card (QueryIndex s v)*(queryCost s v+1)+2)*(C.size+1) =
      (guardCost s + Fintype.card (QueryIndex s v)*(queryCost s v+C.size+1)+2) +
      C.size*(guardCost s + Fintype.card (QueryIndex s v)*queryCost s v + 2) := by ring
  rw [hr]
  exact Nat.le_add_right _ _
