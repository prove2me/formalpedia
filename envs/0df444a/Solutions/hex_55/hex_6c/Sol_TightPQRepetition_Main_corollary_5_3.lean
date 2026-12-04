-- Prove2me | solution 1 for TightPQRepetition.Main.corollary_5_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:40:27.427247+00:00
-- url     : https://prove2.me/submissions/55e39c82-ce19-420c-855f-9f9d802518e1

import Mathlib
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Theorems.hex_90.hex_9e.Thm_TightPQRepetition_Main_lemma_3_5
import Theorems.hex_94.hex_80.Thm_TightPQRepetition_Main_lemma_3_7
import Theorems.hex_3c.hex_8f.Thm_TightPQRepetition_Main_theorem_5_1

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma circuit_unitary {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  unfold Circuit.unitary
  refine list_prod_mem (fun x hx => ?_)
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.mem.2 g.wires

lemma loadX_unitary {n : ℕ} (w : List (Fin n)) (x : Bits) :
    loadX w x ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, loadX, Matrix.of_apply]
  let m := flipMask w x
  have hx : ∀ y z : Qubits n, (y = fun a => xor (z a) (m a)) ↔ (y = fun a => xor (z a) (m a)) :=
    fun _ _ => Iff.rfl
  rw [Finset.sum_eq_single (fun a => xor (y a) (m a))]
  · rw [if_pos rfl]
    have : ((fun a => xor (y a) (m a)) = fun a => xor (z a) (m a)) ↔ y = z := by
      constructor
      · intro h; funext a
        have := congrFun h a
        simpa using this
      · rintro rfl; rfl
    by_cases h : y = z
    · subst h; simp [m]
    · rw [if_neg (mt this.1 h)]; simp [h]
  · intro b _ hb
    have : ¬ b = fun a => xor (y a) (flipMask w x a) := hb
    rw [if_neg this]; simp
  · simp

lemma norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act U v‖ = ‖v‖ := by
  have h : act U v = Matrix.toEuclideanLin U v := rfl
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have key : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U v) = v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU']
    rw [this]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

lemma sum_outcomeProj {n : ℕ} (w : List (Fin n)) (v : EuclideanSpace ℂ (Qubits n)) :
    ∑ c : Qubits w.length, ‖act (outcomeProj w (toBits c)) v‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hv : ∀ c : Qubits w.length, (act (outcomeProj w (toBits c)) v) y =
      if w.map y = toBits c then v y else 0 := by
    intro c
    simp [act, outcomeProj, Matrix.mulVec_diagonal]
  simp only [hv]
  have : ∀ c : Qubits w.length, (w.map y = toBits c) ↔ c = fun i => y (w.get i) := by
    intro c
    have e : w.map y = List.ofFn (fun i => y (w.get i)) := by
      apply List.ext_getElem <;> simp
    rw [e]
    unfold toBits
    rw [List.ofFn_inj]
    exact eq_comm
  simp only [this, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero]
  rw [Finset.sum_eq_single (fun i => y (w.get i))]
  · simp
  · intro b _ hb; rw [if_neg hb]; simp
  · simp

lemma outcomeList_snoc (S : Strategy) {m : ℕ} (f : S.Outcomes (m + 1)) :
    S.outcomeList f = S.outcomeList (m := m) (fun j => f j.castSucc) ++ [toBits (f (Fin.last m))] := by
  unfold Strategy.outcomeList
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

lemma run_append (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits)
    (c : Bits) : S.run query u (cs ++ [c]) = S.runStep query u (S.run query u cs) c := by
  simp [Strategy.run, List.foldl_append]

lemma run_hist_length (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits) :
    (S.run query u cs).hist.length = cs.length := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih => rw [run_append]; simp [Strategy.runStep, ih]

lemma sum_step (S : Strategy) (hS : S.Valid) (query : ℕ → List Bits → Bits) (u : Bits)
    (st : RunState S.n) (j : ℕ) (hj : st.hist.length = j) :
    ∑ c : Qubits (S.outLen j), ‖(S.runStep query u st (toBits c)).ket‖ ^ 2 = ‖st.ket‖ ^ 2 := by
  subst hj
  simp only [Strategy.runStep, act_mul]
  have := sum_outcomeProj (S.stepAt st.hist.length).outW
    (act ((S.stepAt st.hist.length).op
      (S.toCore st.hist.length (pack (controllerView u st.hist ++
        [query st.hist.length st.answers])))) st.ket)
  refine this.trans ?_
  rw [norm_act_unitary]
  unfold RoundStep.op
  exact mul_mem (circuit_unitary _) (loadX_unitary _ _)

lemma sum_run (S : Strategy) (hS : S.Valid) (query : ℕ → List Bits → Bits) (u : Bits) (m : ℕ) :
    ∑ f : S.Outcomes m, ‖(S.run query u (S.outcomeList f)).ket‖ ^ 2 = 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    have h0 : ∀ f : S.Outcomes 0, S.outcomeList f = [] := fun f => by simp [Strategy.outcomeList]
    simp only [h0]
    have : ‖S.init‖ = 1 := hS.1
    simp [Strategy.run, this]
  | succ m ih =>
    rw [← ih]
    let e := Fin.snocEquiv (fun j : Fin (m + 1) => Qubits (S.outLen j))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have := sum_step S hS query u (S.run query u (S.outcomeList g)) m
      (by rw [run_hist_length]; simp [Strategy.outcomeList])
    refine Eq.trans (Finset.sum_congr rfl (fun c _ => ?_)) this
    have hl : S.outcomeList (e (c, g)) = S.outcomeList g ++ [toBits c] := by
      rw [outcomeList_snoc]
      have h1 : (fun j : Fin m => e (c, g) j.castSucc) = g := by
        funext j; simp [e, Fin.snocEquiv]
      have h2 : e (c, g) (Fin.last m) = c := by simp [e, Fin.snocEquiv]
      rw [h1, h2]
    rw [hl, run_append]

lemma avgCoins_mono (c : ℕ) {g h : Bits → ℝ} (H : ∀ r, g r ≤ h r) : avgCoins c g ≤ avgCoins c h := by
  unfold avgCoins
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => H _)) (by positivity)

lemma avgCoins_const (c : ℕ) (a : ℝ) : avgCoins c (fun _ => a) = a := by
  unfold avgCoins
  simp [Finset.sum_const, Qubits]

lemma avgCoins_add (c : ℕ) (g h : Bits → ℝ) :
    avgCoins c (fun r => g r + h r) = avgCoins c g + avgCoins c h := by
  unfold avgCoins
  rw [Finset.sum_add_distrib, mul_add]

open Classical in
lemma eventProb_le_one (S : Strategy) (hS : S.Valid) (V : Verifier) (lam : ℕ)
    (E : Bits → List (Bits × Bits) → Prop) : S.eventProb V lam E ≤ 1 := by
  unfold Strategy.eventProb
  refine le_trans (avgCoins_mono _ (h := fun _ => 1) (fun r => ?_)) (avgCoins_const _ _).le
  refine le_trans (avgCoins_mono _ (h := fun _ => 1) (fun u => ?_)) (avgCoins_const _ _).le
  refine le_trans (Finset.sum_le_sum (fun f _ => ?_))
    (sum_run S hS (V.query lam r) u (V.rounds lam)).le
  unfold Strategy.runAgainst
  split_ifs
  · exact le_rfl
  · positivity

lemma acceptProb_le_one (S : Strategy) (hS : S.Valid) (V : Verifier) (lam : ℕ) :
    S.acceptProb V lam ≤ 1 := eventProb_le_one S hS V lam _

/-- the success functional of a preprocessor is monotone-additive -/
lemma prob_incl_excl (T : Preprocessor) (p : PreParams) (aν aε : Bits) (W : Verifier)
    (B : Strategy) (hB : B.Valid) (P Q : PreOutput → Prop) (seed : Bits) (f : ℕ)
    (hist : List (Bits × Bits)) :
    T.prob p aν aε W B P seed f hist + T.prob p aν aε W B Q seed f hist ≤
      1 + T.prob p aν aε W B (fun o => P o ∧ Q o) seed f hist := by
  classical
  have base : ∀ o : PreOutput,
      (if P o then (1:ℝ) else 0) + (if Q o then 1 else 0) ≤ 1 + (if P o ∧ Q o then 1 else 0) := by
    intro o
    by_cases hP : P o <;> by_cases hQ : Q o <;> simp [hP, hQ]
  induction f generalizing hist with
  | zero => simp only [Preprocessor.prob]; convert base _
  | succ f ih =>
    simp only [Preprocessor.prob]
    split
    · convert base _
    · rename_i b r heq
      have one : (1:ℝ) = avgCoins B.tape (fun u => ∑ o : B.Outcomes (W.rounds p.lam),
          ‖(B.runAgainst W p.lam r u (B.outcomeList o)).ket‖ ^ 2) := by
        have : ∀ u, ∑ o : B.Outcomes (W.rounds p.lam),
            ‖(B.runAgainst W p.lam r u (B.outcomeList o)).ket‖ ^ 2 = 1 := fun u =>
          sum_run B hB _ u _
        simp only [this, avgCoins_const]
      conv_rhs => arg 1; rw [one]
      rw [← avgCoins_add, ← avgCoins_add]
      refine avgCoins_mono _ (fun u => ?_)
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun o _ => ?_)
      have := mul_le_mul_of_nonneg_left
        (ih (hist ++ [(r, pack (B.runAgainst W p.lam r u (B.outcomeList o)).answers)]))
        (sq_nonneg ‖(B.runAgainst W p.lam r u (B.outcomeList o)).ket‖)
      rw [mul_add, mul_add, mul_one] at this
      exact this

lemma prob_zero (T : Preprocessor) (p : PreParams) (aν aε : Bits) (W : Verifier)
    (B : Strategy) (P : PreOutput → Prop) (hP : ∀ o, ¬ P o) (seed : Bits) (f : ℕ)
    (hist : List (Bits × Bits)) : T.prob p aν aε W B P seed f hist = 0 := by
  induction f generalizing hist with
  | zero => simp [Preprocessor.prob, hP]
  | succ f ih =>
    simp only [Preprocessor.prob]
    split
    · simp [hP]
    · simp only [ih, mul_zero, Finset.sum_const_zero]
      exact avgCoins_const _ _

lemma exists_output (T : Preprocessor) (E : EncScheme) (V : Verifier) (p : PreParams)
    (aν aε : Bits) (B : Strategy) (hB : B.Valid) (P Q : PreOutput → Prop)
    (hP : T.outputProb E V p aν aε B P = 1) (hQ : 0 < T.outputProb E V p aν aε B Q) :
    ∃ o, P o ∧ Q o := by
  by_contra h
  push Not at h
  have h0 : T.outputProb E V p aν aε B (fun o => P o ∧ Q o) = 0 := by
    unfold Preprocessor.outputProb
    have : ∀ seed, T.prob p aν aε (hatPar E V p.k p.t) B (fun o => P o ∧ Q o) seed
        (T.queries p.index) [] = 0 := fun seed =>
      prob_zero T p aν aε _ B _ (fun o ho => h o ho.1 ho.2) seed _ _
    simp only [this]
    exact avgCoins_const _ _
  have key : T.outputProb E V p aν aε B P + T.outputProb E V p aν aε B Q ≤
      1 + T.outputProb E V p aν aε B (fun o => P o ∧ Q o) := by
    unfold Preprocessor.outputProb
    rw [← avgCoins_add]
    conv_rhs => arg 1; rw [← avgCoins_const (T.seed p.index) 1]
    rw [← avgCoins_add]
    exact avgCoins_mono _ (fun seed => prob_incl_excl T p aν aε _ B hB P Q seed _ _)
  rw [hP, h0] at key
  linarith

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-- The values of all gates of a gate list. -/
def vals (x : ℕ → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []

theorem vals_nil (x : ℕ → Bool) : vals x [] = [] := rfl

theorem vals_snoc (x : ℕ → Bool) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem length_vals (x : ℕ → Bool) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vals_snoc, ih]

theorem vals_take_eq (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) :
    ∀ k, k ≤ C.gates.length →
      vals x (C.gates.take k) = List.ofFn (fun i : Fin k => C.valueAt x i) := by
  intro k
  induction k with
  | zero => intro _; simp [vals_nil]
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    rw [List.take_succ_eq_append_getElem hk', vals_snoc, ih hk'.le, List.ofFn_succ_last]
    congr 1
    congr 1
    simp only [Fin.val_last]
    rw [MIPRE.SAT.Circuit.valueAt.eq_def C x k]
    show _ = (C.gates.getD k (Gate.const false)).eval x (List.ofFn fun j : Fin k => C.valueAt x j)
    rw [List.getD_eq_getElem _ _ hk']

theorem getD_vals_eq_valueAt (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) (k : ℕ)
    (hk : k < C.gates.length) : (vals x C.gates).getD k false = C.valueAt x k := by
  have h := vals_take_eq C x C.gates.length le_rfl
  rw [List.take_length] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- Relocate a gate by `off` positions and replace its input gates by `σ`. -/
def reloc (off : ℕ) (σ : ℕ → Gate) : Gate → Gate
  | .input i => σ i
  | .const b => .const b
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)
  | .not u => .not (u + off)

theorem getD_append_add (a b : List Bool) (u : ℕ) :
    (a ++ b).getD (u + a.length) false = b.getD u false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem vals_link (x y : ℕ → Bool) (p gs : List Gate) (σ : ℕ → Gate)
    (hσ : ∀ i ext, (σ i).eval x (vals x p ++ ext) = y i) :
    vals x (p ++ gs.map (reloc p.length σ)) = vals x p ++ vals y gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals_nil]
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, vals_snoc, ih, vals_snoc,
      List.append_assoc]
    congr 3
    have hl : p.length = (vals x p).length := (length_vals x p).symm
    cases g with
    | input i => exact hσ i _
    | const b => rfl
    | and u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | or u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | not u => simp only [reloc, Gate.eval]; rw [hl, getD_append_add]

/-! ## Netlists -/

/-- `F` (from input bits to a list of output bits) is computed by a netlist of at most `s` gates. -/
def Net (F : (ℕ → Bool) → List Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (ps : List ℕ), gs.length ≤ s ∧ (∀ p ∈ ps, p < gs.length) ∧
    ∀ x, F x = ps.map (fun p => (vals x gs).getD p false)

theorem Net.mono {F : (ℕ → Bool) → List Bool} {s t : ℕ} (h : Net F s) (hst : s ≤ t) : Net F t := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := h
  exact ⟨gs, ps, h1.trans hst, h2, h3⟩

theorem Net.congr {F G : (ℕ → Bool) → List Bool} {s : ℕ} (h : Net F s) (e : ∀ x, G x = F x) :
    Net G s := by
  have : G = F := funext e
  rwa [this]

theorem Net.nil : Net (fun _ => []) 0 := ⟨[], [], le_rfl, by simp, by simp⟩

theorem Net.const (b : Bool) : Net (fun _ => [b]) 1 :=
  ⟨[.const b], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.input (i : ℕ) : Net (fun x => [x i]) 1 :=
  ⟨[.input i], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.append {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => F x ++ G x) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  refine ⟨gs ++ hs.map (reloc gs.length .input), ps ++ qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 hp with hp | hp
    · have := h2 p hp; omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := k2 q hq; omega
  · intro x
    have e := vals_link x x gs hs .input (fun i ext => rfl)
    simp only [e, List.map_append, List.map_map, h3 x, k3 x]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      rw [List.getD_append _ _ _ _ (by rw [length_vals]; exact h2 p hp)]
    · refine List.map_congr_left fun p _ => ?_
      have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
      simp only [Function.comp]
      rw [hl, getD_append_add]

/-- Composition: feed the outputs of `F` to the inputs of `G` (missing inputs read `false`). -/
theorem Net.comp {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => G (fun i => (F x).getD i false)) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  let σ : ℕ → Gate := fun i =>
    if h : i < ps.length then .or ps[i] ps[i] else .const false
  refine ⟨gs ++ hs.map (reloc gs.length σ), qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := k2 q hq; omega
  · intro x
    have e := vals_link x (fun i => (F x).getD i false) gs hs σ (fun i ext => by
      simp only [σ]
      by_cases h : i < ps.length
      · rw [dif_pos h]
        have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem h)
        simp only [Gate.eval, Bool.or_self]
        rw [List.getD_append _ _ _ _ hlt, h3 x]
        simp [List.getD_eq_getElem?_getD, h]
      · rw [dif_neg h, h3 x, List.getD_eq_default _ _ (by simpa using h)]
        rfl)
    simp only [e, List.map_map, k3]
    refine List.map_congr_left fun p _ => ?_
    have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
    simp only [Function.comp]
    rw [hl, getD_append_add]

theorem Net.get {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (i : ℕ) :
    Net (fun x => [(F x).getD i false]) (s + 1) :=
  Net.comp hF (Net.input i)

theorem Net.not {a : (ℕ → Bool) → Bool} {s : ℕ} (h : Net (fun x => [a x]) s) :
    Net (fun x => [!(a x)]) (s + 2) := by
  have g : Net (fun x => [!(x 0)]) 2 :=
    ⟨[.input 0, .not 0], [1], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp h g

theorem Net.and {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x && b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 && x 1]) 3 :=
    ⟨[.input 0, .input 1, .and 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.or {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x || b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 || x 1]) 3 :=
    ⟨[.input 0, .input 1, .or 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.flatMap {α : Type} (l : List α) (F : α → (ℕ → Bool) → List Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (F a) s) : Net (fun x => l.flatMap (fun a => F a x)) (l.length * s) := by
  induction l with
  | nil => simpa using Net.nil
  | cons a l ih =>
    have := Net.append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp [Nat.add_mul, Nat.add_comm]

theorem Net.ofFn {k : ℕ} (f : Fin k → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ i, Net (fun x => [f i x]) s) : Net (fun x => List.ofFn (fun i => f i x)) (k * s) := by
  have := Net.flatMap (List.finRange k) (fun i x => [f i x]) s (fun i _ => h i)
  rw [List.length_finRange] at this
  refine this.congr fun x => ?_
  simp [List.ofFn_eq_map, List.map_eq_flatMap]

theorem Net.any {α : Type} (l : List α) (f : α → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (fun x => [f a x]) s) :
    Net (fun x => [l.any (fun a => f a x)]) (l.length * (s + 3) + 1) := by
  induction l with
  | nil => simpa using Net.const false
  | cons a l ih =>
    have := Net.or (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp only [List.length_cons, Nat.add_mul]; omega

theorem Net.all {α : Type} (l : List α) (f : α → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (fun x => [f a x]) s) :
    Net (fun x => [l.all (fun a => f a x)]) (l.length * (s + 3) + 1) := by
  induction l with
  | nil => simpa using Net.const true
  | cons a l ih =>
    have := Net.and (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp only [List.length_cons, Nat.add_mul]; omega

theorem Net.circuit (C : MIPRE.SAT.Circuit) : Net (fun x => [C.eval x]) (C.size + 1) := by
  by_cases h : C.gates = []
  · refine ((Net.const false).congr fun x => ?_).mono (by omega)
    simp [MIPRE.SAT.Circuit.eval, h]
  · have hl : C.gates.length - 1 < C.gates.length := by
      have := List.length_pos_iff.2 h; omega
    refine ⟨C.gates, [C.gates.length - 1], by simp [MIPRE.SAT.Circuit.size],
      by simpa using hl, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, MIPRE.SAT.Circuit.eval, if_neg h,
      getD_vals_eq_valueAt C x _ hl]

/-! ## `Net` and `ComputedBySize` -/

/-- The input assignment of a bit string. -/
def inp (x : Bits) : ℕ → Bool := fun i => x.getD i false

theorem computedBySize_mono {f : Bits → Bits} {n s t : ℕ} (h : ComputedBySize f n s)
    (hst : s ≤ t) : ComputedBySize f n t := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  exact ⟨L, C, h1.trans hst, h2.trans hst, h3⟩

theorem computedBySize_of_net {f : Bits → Bits} {n L t : ℕ} {F : (ℕ → Bool) → List Bool}
    (hF : Net F t)
    (h : ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ L ∧
      ∀ i < L, (packOne (f x)).getD i false = (F (inp x)).getD i false) :
    ComputedBySize f n (L * (t + 2) + L) := by
  have key : ∀ i : Fin L, ∃ C : MIPRE.SAT.Circuit, C.size ≤ t + 2 ∧
      ∀ y, C.eval y = (F y).getD i false := by
    intro i
    obtain ⟨gs, ps, h1, h2, h3⟩ := Net.get hF i
    have hlen := congrArg List.length (h3 (fun _ => false))
    simp only [List.length_singleton, List.length_map] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen.symm
    have hp : p < gs.length := h2 p (by simp)
    refine ⟨⟨n, gs ++ [.or p p]⟩, by simp [MIPRE.SAT.Circuit.size]; omega, fun y => ?_⟩
    have hlt : gs.length < (gs ++ [Gate.or p p]).length := by simp
    have hy := h3 y
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hy
    have hne : gs ++ [Gate.or p p] ≠ [] := by simp
    simp only [MIPRE.SAT.Circuit.eval, if_neg hne]
    have e : (gs ++ [Gate.or p p]).length - 1 = gs.length := by simp
    rw [e, ← getD_vals_eq_valueAt (⟨n, gs ++ [Gate.or p p]⟩ : MIPRE.SAT.Circuit) y gs.length hlt]
    show (vals y (gs ++ [Gate.or p p])).getD gs.length false = _
    rw [vals_snoc, List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals]
    simp only [Nat.sub_self, List.getD_cons_zero, Gate.eval, Bool.or_self]
    exact hy.symm
  choose C hC hCe using key
  refine ⟨L, C, by omega, ?_, fun x hx => ⟨(h x hx).1, fun i => ?_⟩⟩
  · calc ∑ i, (C i).size ≤ ∑ _i : Fin L, (t + 2) := Finset.sum_le_sum fun i _ => hC i
      _ = L * (t + 2) := by simp
      _ ≤ _ := by omega
  · rw [(h x hx).2 i i.2]
    exact (hCe i (inp x)).symm

theorem net_of_computedBySize {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (s * (s + 1)) ∧
      ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ s ∧
        ∀ i, (F (inp x)).getD i false = (packOne (f x)).getD i false := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  have hsize : ∀ i, (C i).size ≤ s := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h2
  refine ⟨fun y => List.ofFn (fun i => (C i).eval y), ?_, fun x hx => ?_⟩
  · refine (Net.ofFn (fun i y => (C i).eval y) (s + 1) fun i => ?_).mono
      (Nat.mul_le_mul_right _ h1)
    exact (Net.circuit (C i)).mono (by have := hsize i; omega)
  · obtain ⟨hl, hb⟩ := h3 x hx
    refine ⟨hl.trans h1, fun i => ?_⟩
    by_cases hi : i < L
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      exact (hb ⟨i, hi⟩).symm
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by omega)]

/-! ## The `packOne` encoding -/

/-- `packOne` without its terminator. -/
def pairs (w : Bits) : Bits := w.flatMap (fun b => [true, b])

theorem packOne_eq (w : Bits) : packOne w = pairs w ++ [false] := rfl

theorem length_pairs (w : Bits) : (pairs w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairs] at ih ⊢; omega

theorem length_packOne (w : Bits) : (packOne w).length = 2 * w.length + 1 := by
  simp [packOne_eq, length_pairs]

theorem getD_packOne (w : Bits) (k : ℕ) : (packOne w).getD k false = (pairs w).getD k false := by
  rw [packOne_eq]
  by_cases h : k < (pairs w).length
  · rw [List.getD_append _ _ _ _ h]
  · have h' : (pairs w).length ≤ k := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default _ _ h']
    cases k - (pairs w).length <;> simp

theorem getD_packOne_even (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i) false = decide (i < w.length) := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

theorem getD_packOne_odd (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i + 1) false = w.getD i false := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

/-! ## Composition -/

/-- A size bound for the composition of two circuit families. -/
def compSize (sg B sf : ℕ) : ℕ :=
  let t := sg * (sg + 1)
  let isLen := B * (t + 4) + 1 + (t + 3) + 3
  let branch := B * (t + 1) + sf * (sf + 1) + 1
  let bit := (B + 1) * (isLen + branch + 6) + 1
  sf * (sf * bit + 2) + sf

theorem computedBySize_comp {f g : Bits → Bits} {n sg B sf : ℕ}
    (hg : ComputedBySize g n sg) (hB : ∀ x : Bits, x.length = n → (g x).length ≤ B)
    (hf : ∀ m ≤ B, ComputedBySize f m sf) :
    ComputedBySize (fun x => f (g x)) n (compSize sg B sf) := by
  obtain ⟨G, hG, hGs⟩ := net_of_computedBySize hg
  have hf' : ∀ m : Fin (B + 1), ∃ F : (ℕ → Bool) → List Bool, Net F (sf * (sf + 1)) ∧
      ∀ x : Bits, x.length = m.val → (packOne (f x)).length ≤ sf ∧
        ∀ i, (F (inp x)).getD i false = (packOne (f x)).getD i false :=
    fun m => net_of_computedBySize (hf m (Nat.le_of_lt_succ m.2))
  choose F hF hFs using hf'
  set t := sg * (sg + 1) with ht
  set isLen := B * (t + 4) + 1 + (t + 3) + 3 with hisLen
  set branch := B * (t + 1) + sf * (sf + 1) + 1 with hbranch
  set bit := (B + 1) * (isLen + branch + 6) + 1 with hbit
  -- the test `|g x| = m`
  let T : ℕ → (ℕ → Bool) → Bool := fun m x =>
    ((List.range m).all fun i => (G x).getD (2 * i) false) && !((G x).getD (2 * m) false)
  let Y : ℕ → (ℕ → Bool) → List Bool := fun m x =>
    List.ofFn (fun i : Fin m => (G x).getD (2 * i.val + 1) false)
  let H : ℕ → (ℕ → Bool) → Bool := fun k x =>
    (List.finRange (B + 1)).any fun m =>
      T m.val x && (F m (fun i => (Y m.val x).getD i false)).getD k false
  have hT : ∀ m ≤ B, Net (fun x => [T m x]) isLen := by
    intro m hm
    have h1 := Net.all (List.range m) (fun i x => (G x).getD (2 * i) false) (t + 1)
      (fun i _ => Net.get hG _)
    have h2 := Net.not (Net.get hG (2 * m))
    refine (Net.and h1 h2).mono ?_
    rw [List.length_range, hisLen]
    have : m * (t + 1 + 3) ≤ B * (t + 4) := Nat.mul_le_mul hm (by omega)
    omega
  have hY : ∀ m ≤ B, Net (Y m) (B * (t + 1)) := by
    intro m hm
    exact (Net.ofFn (fun (i : Fin m) x => (G x).getD (2 * i.val + 1) false) (t + 1)
      (fun i => Net.get hG _)).mono (Nat.mul_le_mul_right _ hm)
  have hH : ∀ k, Net (fun x => [H k x]) bit := by
    intro k
    have := Net.any (List.finRange (B + 1))
      (fun m x => T m.val x && (F m (fun i => (Y m.val x).getD i false)).getD k false)
      (isLen + branch + 3) (fun m _ => by
        have hm : m.val ≤ B := Nat.le_of_lt_succ m.2
        have h2 := Net.get (Net.comp (hY m.val hm) (hF m)) k
        exact (Net.and (hT m.val hm) h2).mono (by omega))
    rw [List.length_finRange] at this
    exact this.mono (by rw [hbit])
  have hOut : Net (fun x => List.ofFn (fun k : Fin sf => H k.val x)) (sf * bit) :=
    Net.ofFn (fun (k : Fin sf) x => H k.val x) bit (fun k => hH _)
  have := computedBySize_of_net (f := fun x => f (g x)) (n := n) (L := sf) hOut (fun x hx => by
    obtain ⟨_, hGb⟩ := hGs x hx
    have hm : (g x).length < B + 1 := Nat.lt_succ_of_le (hB x hx)
    obtain ⟨hl, hFb⟩ := hFs ⟨_, hm⟩ (g x) rfl
    refine ⟨hl, fun i hi => ?_⟩
    rw [List.getD_eq_getElem (List.ofFn _) _ (by simpa using hi), List.getElem_ofFn]
    have hTval : ∀ m, T m (inp x) = decide (m = (g x).length) := by
      intro m
      simp only [T, hGb, getD_packOne_even]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hne
        have : (g x).length < m := by omega
        exact lt_irrefl _ (h1 _ this)
      · rintro rfl
        exact ⟨fun i hi => hi, lt_irrefl _⟩
    have hYval : Y (g x).length (inp x) = g x := by
      refine List.ext_getElem (by simp [Y]) fun j h1 h2 => ?_
      simp only [Y, List.getElem_ofFn, hGb, getD_packOne_odd]
      exact List.getD_eq_getElem _ _ h2
    have hHval : H i (inp x) =
        (F ⟨_, hm⟩ (fun j => (g x).getD j false)).getD i false := by
      simp only [H]
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨m, _, h⟩
        rw [Bool.and_eq_true, hTval, decide_eq_true_eq] at h
        have e : m = ⟨_, hm⟩ := Fin.ext h.1
        subst e
        have h2 := h.2
        simp only [hYval] at h2
        exact h2
      · intro h
        refine ⟨⟨_, hm⟩, List.mem_finRange _, ?_⟩
        rw [Bool.and_eq_true, hTval]
        refine ⟨by simp, ?_⟩
        simp only [hYval]
        exact h
    rw [hHval]
    exact (hFb i).symm)
  exact this

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

/-- One step of a machine that sets output bits (monotonically). -/
def mstep (p : Fin N × (Fin M → Bool)) (b : Bool) : Fin N × (Fin M → Bool) :=
  (δ p.1 b, fun k => p.2 k || E p.1 b k)

/-- The state and the set output bits after reading a string. -/
def mrun (l : Bits) : Fin N × (Fin M → Bool) :=
  l.foldl (mstep δ E) (q0, fun _ => false)

/-- The one-hot state followed by the output bits. -/
def mvec (p : Fin N × (Fin M → Bool)) : List Bool :=
  List.ofFn (fun i => decide (p.1 = i)) ++ List.ofFn p.2

theorem getD_mvec_state (p : Fin N × (Fin M → Bool)) (i : Fin N) :
    (mvec p).getD i.val false = decide (p.1 = i) := by
  unfold mvec
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem getD_mvec_out (p : Fin N × (Fin M → Bool)) (k : Fin M) :
    (mvec p).getD (N + k.val) false = p.2 k := by
  unfold mvec
  rw [List.getD_append_right _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

theorem finRange_any_onehot (q : Fin N) (h : Fin N → Bool) :
    ((List.finRange N).any fun r => decide (q = r) && h r) = h q := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨r, _, hr⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [hr.1]; exact hr.2
  · intro hq
    exact ⟨q, List.mem_finRange _, by simp [hq]⟩

/-- Size of one step of the machine netlist. -/
def stepSize (N M : ℕ) : ℕ := (N + M) * (N * 30 + 10)

theorem net_machine_step :
    ∃ S : (ℕ → Bool) → List Bool, Net S (stepSize N M) ∧
      ∀ (p : Fin N × (Fin M → Bool)) (b : Bool),
        S (fun i => (mvec p ++ [b]).getD i false) = mvec (mstep δ E p b) := by
  -- the predicate "the current state satisfies `h b`, where `b` is the current input"
  let P : (Bool → Fin N → Bool) → (ℕ → Bool) → Bool := fun h z =>
    (List.finRange N).any fun r =>
      z r.val && ((z (N + M) && h true r) || (!(z (N + M)) && h false r))
  have hP : ∀ h, Net (fun z => [P h z]) (N * 24 + 1) := by
    intro h
    have := Net.any (List.finRange N)
      (fun r z => z r.val && ((z (N + M) && h true r) || (!(z (N + M)) && h false r))) 21
      (fun r _ => by
        have a := Net.and (Net.input (N + M)) (Net.const (h true r))
        have b := Net.and (Net.not (Net.input (N + M))) (Net.const (h false r))
        exact (Net.and (Net.input r.val) (Net.or a b)).mono (by omega))
    rwa [List.length_finRange] at this
  let S1 : (ℕ → Bool) → List Bool := fun z =>
    List.ofFn (fun i : Fin N => P (fun b r => decide (δ r b = i)) z)
  let S2 : (ℕ → Bool) → List Bool := fun z =>
    List.ofFn (fun k : Fin M => z (N + k.val) || P (fun b r => E r b k) z)
  have h1 : Net S1 (N * (N * 30 + 10)) :=
    Net.ofFn (fun (i : Fin N) z => P (fun b r => decide (δ r b = i)) z) (N * 30 + 10)
      (fun i => by exact Net.mono (hP (fun b r => decide (δ r b = i))) (by omega))
  have h2 : Net S2 (M * (N * 30 + 10)) :=
    Net.ofFn (fun (k : Fin M) z => z (N + k.val) || P (fun b r => E r b k) z) (N * 30 + 10)
      (fun k => by exact Net.mono (Net.or (Net.input (N + k.val)) (hP (fun b r => E r b k))) (by omega))
  refine ⟨fun z => S1 z ++ S2 z, (Net.append h1 h2).mono (by rw [stepSize, Nat.add_mul]), ?_⟩
  intro p b
  set z : ℕ → Bool := fun i => (mvec p ++ [b]).getD i false with hz
  have hlen : (mvec p).length = N + M := by simp [mvec]
  have zs : ∀ r : Fin N, z r.val = decide (p.1 = r) := by
    intro r
    simp only [hz]
    rw [List.getD_append _ _ _ _ (by rw [hlen]; omega), getD_mvec_state]
  have zo : ∀ k : Fin M, z (N + k.val) = p.2 k := by
    intro k
    simp only [hz]
    rw [List.getD_append _ _ _ _ (by rw [hlen]; omega), getD_mvec_out]
  have zb : z (N + M) = b := by
    simp only [hz]
    rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen]
    simp
  have hPv : ∀ h, P h z = h b p.1 := by
    intro h
    simp only [P, zs, zb]
    rw [finRange_any_onehot p.1 (fun r => (b && h true r) || (!b && h false r))]
    cases b <;> simp
  simp only [S1, S2, mvec, mstep, zo, hPv]
  rfl

/-- Size of the machine netlist on `n` input bits. -/
def machineSize (N M n : ℕ) : ℕ := N + M + n * (1 + stepSize N M)

theorem net_machine (n : ℕ) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (machineSize N M n) ∧
      ∀ x : Bits, x.length = n → F (inp x) = mvec (mrun δ E q0 x) := by
  obtain ⟨S, hS, hSv⟩ := net_machine_step δ E
  have key : ∀ t, ∃ F : (ℕ → Bool) → List Bool, Net F (machineSize N M t) ∧
      ∀ x : Bits, t ≤ x.length → F (inp x) = mvec (mrun δ E q0 (x.take t)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ => mvec (q0, fun _ : Fin M => false), ?_, fun x _ => rfl⟩
      have h1 := Net.ofFn (fun (i : Fin N) (_ : ℕ → Bool) => decide (q0 = i)) 1
        (fun i => Net.const _)
      have h2 := Net.ofFn (fun (_ : Fin M) (_ : ℕ → Bool) => false) 1 (fun i => Net.const _)
      exact (Net.append h1 h2).mono (by simp [machineSize])
    | succ t ih =>
      obtain ⟨F, hF, hFv⟩ := ih
      refine ⟨fun y => S (fun i => (F y ++ [y t]).getD i false),
        (Net.comp (Net.append hF (Net.input t)) hS).mono ?_, fun x hx => ?_⟩
      · simp only [machineSize, Nat.add_mul, one_mul]; omega
      · have ht : t < x.length := hx
        have e : inp x t = x[t] := List.getD_eq_getElem _ _ ht
        simp only [hFv x ht.le, e, hSv]
        have hs : mrun δ E q0 (x.take (t + 1)) = mstep δ E (mrun δ E q0 (x.take t)) x[t] := by
          rw [List.take_succ_eq_append_getElem ht]
          simp only [mrun, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact (congrArg mvec hs).symm
  obtain ⟨F, hF, hFv⟩ := key n
  refine ⟨F, hF, fun x hx => ?_⟩
  rw [hFv x hx.ge, ← hx, List.take_length]

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

/-- The final state. -/
def tstate (q : σ) (l : Bits) : σ := l.foldl δ q

/-- The output written while reading a string. -/
def trun : σ → Bits → Bits
  | _, [] => []
  | q, b :: l => out q b ++ trun (δ q b) l

theorem trun_snoc (q : σ) (l : Bits) (b : Bool) :
    trun δ out q (l ++ [b]) = trun δ out q l ++ out (tstate δ q l) b := by
  induction l generalizing q with
  | nil => simp [trun, tstate]
  | cons a l ih => simp [trun, tstate, ih]

theorem length_trun_le (K : ℕ) (hK : ∀ q b, (out q b).length ≤ K) (q : σ) (l : Bits) :
    (trun δ out q l).length ≤ K * l.length := by
  induction l generalizing q with
  | nil => simp [trun]
  | cons a l ih =>
    simp only [trun, List.length_append, List.length_cons, Nat.mul_add, mul_one]
    have := hK q a
    have := ih (δ q a)
    omega

theorem getD_append_or (a b : Bits) (k : ℕ) :
    (a ++ b).getD k false =
      (a.getD k false || (List.replicate a.length false ++ b).getD k false) := by
  by_cases h : k < a.length
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · have h' : a.length ≤ k := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default _ _ h',
      List.getD_append_right _ _ _ _ (by simpa using h')]
    simp

/-- A finite-state transducer, with an acceptance condition on the final state (the output is `[]`
if it rejects), is computed by circuits of cubic size. -/
theorem transducer_computedBySize [Fintype σ] (acc : σ → Bool) (q0 : σ) (K : ℕ)
    (hK : ∀ q b, (out q b).length ≤ K) :
    ∃ c : ℕ, ∀ n, ComputedBySize
      (fun x => if acc (tstate δ q0 x) then trun δ out q0 x else []) n (c * (n + 1) ^ 7) := by
  classical
  set a := Fintype.card σ with ha
  set e := Fintype.equivFin σ with he
  -- the uniform bound
  let Nf : ℕ → ℕ := fun n => a * (K * n + 1)
  let Mf : ℕ → ℕ := fun n => 2 * (K * n) + 1
  let tf : ℕ → ℕ := fun n =>
    machineSize (Nf n) (Mf n) n + 1 + (Nf n * (machineSize (Nf n) (Mf n) n + 8) + 1) + 3
  let sz : ℕ → ℕ := fun n => Mf n * (Mf n * tf n + 2) + Mf n
  have main : ∀ n, ComputedBySize
      (fun x => if acc (tstate δ q0 x) then trun δ out q0 x else []) n (sz n) := by
    intro n
    let enc : σ × Fin (K * n + 1) ≃ Fin (Nf n) :=
      (Equiv.prodCongr e (Equiv.refl _)).trans finProdFinEquiv
    let clip : ℕ → Fin (K * n + 1) := fun c => ⟨min c (K * n), by omega⟩
    let δ' : Fin (Nf n) → Bool → Fin (Nf n) := fun s b =>
      let p := enc.symm s
      enc (δ p.1 b, clip (p.2.val + (out p.1 b).length))
    let E : Fin (Nf n) → Bool → Fin (Mf n) → Bool := fun s b k =>
      let p := enc.symm s
      (List.replicate (2 * p.2.val) false ++ pairs (out p.1 b)).getD k.val false
    let s0 : Fin (Nf n) := enc (q0, clip 0)
    obtain ⟨F, hF, hFv⟩ := net_machine δ' E s0 n
    have inv : ∀ l : Bits, l.length ≤ n →
        (mrun δ' E s0 l).1 = enc (tstate δ q0 l, clip (trun δ out q0 l).length) ∧
        ∀ k, (mrun δ' E s0 l).2 k = (pairs (trun δ out q0 l)).getD k.val false := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; exact ⟨rfl, fun k => by simp [mrun, trun, pairs]⟩
      | append_singleton l b ih =>
        intro hl
        have hl' : l.length ≤ n := by simp at hl; omega
        obtain ⟨i1, i2⟩ := ih hl'
        have hlen : (trun δ out q0 l).length ≤ K * n :=
          (length_trun_le δ out K hK q0 l).trans (Nat.mul_le_mul_left _ hl')
        have hc : (clip (trun δ out q0 l).length).val = (trun δ out q0 l).length := by
          simp [clip, hlen]
        have hm : mrun δ' E s0 (l ++ [b]) = mstep δ' E (mrun δ' E s0 l) b := by
          simp [mrun, List.foldl_append]
        have ht : tstate δ q0 (l ++ [b]) = δ (tstate δ q0 l) b := by
          simp [tstate, List.foldl_append]
        rw [hm]
        constructor
        · simp only [mstep, i1, δ', Equiv.symm_apply_apply, hc, ht, trun_snoc,
            List.length_append]
        · intro k
          simp only [mstep, i2, i1, E, Equiv.symm_apply_apply, hc, trun_snoc]
          have : pairs (trun δ out q0 l ++ out (tstate δ q0 l) b)
              = pairs (trun δ out q0 l) ++ pairs (out (tstate δ q0 l) b) := by
            simp [pairs]
          rw [this, getD_append_or (pairs (trun δ out q0 l)), length_pairs]
    let A : (ℕ → Bool) → Bool := fun y =>
      (List.finRange (Nf n)).any fun r => (F y).getD r.val false && acc (enc.symm r).1
    let O : (ℕ → Bool) → List Bool := fun y =>
      List.ofFn (fun k : Fin (Mf n) => (F y).getD (Nf n + k.val) false && A y)
    have hA : Net (fun y => [A y]) (Nf n * (machineSize (Nf n) (Mf n) n + 8) + 1) := by
      have := Net.any (List.finRange (Nf n))
        (fun r y => (F y).getD r.val false && acc (enc.symm r).1)
        (machineSize (Nf n) (Mf n) n + 5) (fun r _ =>
          (Net.and (Net.get hF r.val) (Net.const _)).mono (by omega))
      rwa [List.length_finRange] at this
    have hO : Net O (Mf n * tf n) :=
      Net.ofFn (fun (k : Fin (Mf n)) y => (F y).getD (Nf n + k.val) false && A y) (tf n)
        (fun k => Net.and (Net.get hF _) hA)
    refine computedBySize_of_net (L := Mf n) hO (fun x hx => ?_)
    have hlen : (trun δ out q0 x).length ≤ K * n :=
      hx ▸ length_trun_le δ out K hK q0 x
    obtain ⟨i1, i2⟩ := inv x hx.le
    have hAv : A (inp x) = acc (tstate δ q0 x) := by
      simp only [A, hFv x hx, getD_mvec_state]
      rw [finRange_any_onehot _ (fun r => acc (enc.symm r).1), i1, Equiv.symm_apply_apply]
    constructor
    · rw [length_packOne]
      split
      · simp only [Mf]; omega
      · simp [Mf]
    · intro i hi
      rw [List.getD_eq_getElem (O _) _ (show i < (O (inp x)).length by
        simp only [O, List.length_ofFn]; exact hi)]
      simp only [O, List.getElem_ofFn, hAv]
      rw [hFv x hx, getD_mvec_out _ ⟨i, hi⟩, i2]
      cases acc (tstate δ q0 x)
      · simp only [Bool.and_false, Bool.false_eq_true, if_false]
        rw [getD_packOne]
        simp [pairs]
      · simp only [Bool.and_true, if_true]
        exact getD_packOne _ _
  -- polynomial form
  refine ⟨sz 0 + (let A := a * (K + 1); let B := 2 * K + 1
      let S := (A + B) * (A * 30 + 10)
      let T := A + B + (1 + S)
      let U := T + 1 + (A * (T + 8) + 1) + 3
      B * (B * U + 2) + B), fun n => computedBySize_mono (main n) ?_⟩
  set A := a * (K + 1) with hAdef
  set B := 2 * K + 1 with hBdef
  set S := (A + B) * (A * 30 + 10) with hSdef
  set T := A + B + (1 + S) with hTdef
  set U := T + 1 + (A * (T + 8) + 1) + 3 with hUdef
  set m := n + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have p : ∀ i j : ℕ, i ≤ j → m ^ i ≤ m ^ j := fun i j h => Nat.pow_le_pow_right hm1 h
  have hN : Nf n ≤ A * m := by
    simp only [Nf, hAdef, hm, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hM : Mf n ≤ B * m := by
    simp only [Mf, hBdef, hm]; nlinarith
  have hS : stepSize (Nf n) (Mf n) ≤ S * m ^ 2 := by
    have h1 : Nf n + Mf n ≤ (A + B) * m := by rw [Nat.add_mul]; omega
    have h2 : Nf n * 30 + 10 ≤ (A * 30 + 10) * m := by
      rw [Nat.add_mul]
      have e1 : A * 30 * m = A * m * 30 := by ring
      omega
    calc stepSize (Nf n) (Mf n) ≤ ((A + B) * m) * ((A * 30 + 10) * m) := Nat.mul_le_mul h1 h2
      _ = S * m ^ 2 := by rw [hSdef]; ring
  have hT : machineSize (Nf n) (Mf n) n ≤ T * m ^ 3 := by
    have h1 : Nf n ≤ A * m ^ 3 := hN.trans (Nat.mul_le_mul_left _ (by simpa using p 1 3 (by omega)))
    have h2 : Mf n ≤ B * m ^ 3 := hM.trans (Nat.mul_le_mul_left _ (by simpa using p 1 3 (by omega)))
    have h3 : n * (1 + stepSize (Nf n) (Mf n)) ≤ (1 + S) * m ^ 3 := by
      have h4 : 1 + stepSize (Nf n) (Mf n) ≤ (1 + S) * m ^ 2 := by
        rw [Nat.add_mul, one_mul]
        have : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm1
        omega
      calc n * (1 + stepSize (Nf n) (Mf n)) ≤ m * ((1 + S) * m ^ 2) :=
            Nat.mul_le_mul (by omega) h4
        _ = (1 + S) * m ^ 3 := by ring
    simp only [machineSize, hTdef, Nat.add_mul]
    rw [Nat.add_mul] at h3
    omega
  have hU : tf n ≤ U * m ^ 4 := by
    have q1 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm1
    have h1 : machineSize (Nf n) (Mf n) n ≤ T * m ^ 4 :=
      hT.trans (Nat.mul_le_mul_left _ (p 3 4 (by omega)))
    have h2 : Nf n * (machineSize (Nf n) (Mf n) n + 8) ≤ (A * (T + 8)) * m ^ 4 := by
      have h3 : machineSize (Nf n) (Mf n) n + 8 ≤ (T + 8) * m ^ 3 := by
        rw [Nat.add_mul]
        have : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm1
        omega
      calc _ ≤ (A * m) * ((T + 8) * m ^ 3) := Nat.mul_le_mul hN h3
        _ = _ := by ring
    have e1 : U * m ^ 4 = T * m ^ 4 + m ^ 4 + (A * (T + 8) * m ^ 4 + m ^ 4) + 3 * m ^ 4 := by
      rw [hUdef]; ring
    simp only [tf]
    omega
  have hfin : sz n ≤ (B * (B * U + 2) + B) * m ^ 7 := by
    have h1 : Mf n * tf n + 2 ≤ (B * U + 2) * m ^ 5 := by
      have h2 : Mf n * tf n ≤ (B * U) * m ^ 5 := by
        calc _ ≤ (B * m) * (U * m ^ 4) := Nat.mul_le_mul hM hU
          _ = _ := by ring
      have q : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm1
      calc Mf n * tf n + 2 ≤ B * U * m ^ 5 + 2 * m ^ 5 := add_le_add h2 (by omega)
        _ = (B * U + 2) * m ^ 5 := by ring
    have h3 : Mf n * (Mf n * tf n + 2) ≤ (B * (B * U + 2)) * m ^ 7 := by
      calc _ ≤ (B * m) * ((B * U + 2) * m ^ 5) := Nat.mul_le_mul hM h1
        _ = (B * (B * U + 2)) * m ^ 6 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (p 6 7 (by omega))
    have h4 : Mf n ≤ B * m ^ 7 := hM.trans (Nat.mul_le_mul_left _ (by simpa using p 1 7 (by omega)))
    calc sz n = Mf n * (Mf n * tf n + 2) + Mf n := rfl
      _ ≤ (B * (B * U + 2)) * m ^ 7 + B * m ^ 7 := add_le_add h3 h4
      _ = (B * (B * U + 2) + B) * m ^ 7 := by ring
  exact hfin.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end Transducer

/-! ## Polynomial bounds -/

theorem polyBound_eval (P : Polynomial ℕ) : PolyBound (fun n => P.eval n) := ⟨P, fun _ => le_rfl⟩

theorem polyBound_const (c : ℕ) : PolyBound (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩

theorem polyBound_id : PolyBound (fun n => n) := ⟨Polynomial.X, fun _ => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simpa using add_le_add (hP n) (hQ n)⟩

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simpa using Nat.mul_le_mul (hP n) (hQ n)⟩

theorem polyBound_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun n => by simpa using Nat.pow_le_pow_left (hP n) k⟩

theorem polyBound_compSize {f g h : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g)
    (hh : PolyBound h) : PolyBound (fun n => compSize (f n) (g n) (h n)) := by
  unfold compSize
  dsimp only
  repeat' first
    | exact hf
    | exact hg
    | exact hh
    | exact polyBound_const _
    | apply polyBound_add
    | apply polyBound_mul

theorem eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Unwrap

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ### `pack` / `unpack` -/

theorem unpackAux_pairs (x rest cur : Bits) :
    unpackAux (pairs x ++ rest) cur = unpackAux rest (x.reverse ++ cur) := by
  induction x generalizing cur with
  | nil => simp [pairs]
  | cons b x ih =>
    have : pairs (b :: x) ++ rest = true :: b :: (pairs x ++ rest) := by simp [pairs]
    rw [this, unpackAux, ih]
    simp

theorem unpack_pack (l : List Bits) : unpack (pack l) = l := by
  unfold unpack
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : pack (a :: l) = pairs a ++ (false :: pack l) := by
      simp [pack, packOne_eq]
    rw [this, unpackAux_pairs, unpackAux, ih]
    simp

theorem coordMsg_pack_singleton (q : Bits) : coordMsg 0 (pack [q]) = q := by
  simp [coordMsg, unpack_pack]

/-! ### The re-wrapping transducer

State: (the current item is a verifier message, the next bit is data). -/

def wδ (s : Bool × Bool) (b : Bool) : Bool × Bool :=
  if s.2 then (s.1, false) else if b then (s.1, true) else (!s.1, false)

def wout (s : Bool × Bool) (b : Bool) : Bits :=
  if s.1 then [true, b] ++ (if !s.2 && !b then [false] else []) else [b]

def rewrap (v : Bits) : Bits := trun wδ wout (false, false) v

theorem trun_item (p : Bool) (x rest : Bits) :
    trun wδ wout (p, false) (packOne x ++ rest) =
      (if p then packOne (packOne x) else packOne x) ++ trun wδ wout (!p, false) rest := by
  induction x with
  | nil => cases p <;> simp [packOne, trun, wδ, wout]
  | cons b x ih =>
    have e : packOne (b :: x) = true :: b :: packOne x := by simp [packOne]
    have e2 : ∀ y : Bits, packOne (true :: b :: y) = true :: true :: true :: b :: packOne y := by
      intro y; simp [packOne]
    rw [e]
    cases p
    · simp [trun, wδ, wout, ih]
    · simp [trun, wδ, wout, ih, e2]

/-- Wrap every other string, starting with the second if `p = false`. -/
def wrapAlt : Bool → List Bits → List Bits
  | _, [] => []
  | p, a :: l => (if p then packOne a else a) :: wrapAlt (!p) l

theorem trun_pack (p : Bool) (l : List Bits) :
    trun wδ wout (p, false) (pack l) = pack (wrapAlt p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    have e : pack (a :: l) = packOne a ++ pack l := by simp [pack]
    rw [e, trun_item, ih]
    cases p <;> simp [wrapAlt, pack]

def wrapHist (h : List (Bits × Bits)) : List (Bits × Bits) := h.map fun p => (pack [p.1], p.2)

theorem pack_singleton (q : Bits) : pack [q] = packOne q := by simp [pack]

theorem wrapAlt_flatten (h : List (Bits × Bits)) (t : List Bits) :
    wrapAlt true (flattenPairs h ++ t) = flattenPairs (wrapHist h) ++ wrapAlt true t := by
  induction h with
  | nil => simp [flattenPairs, wrapHist]
  | cons a h ih =>
    simp only [flattenPairs, wrapHist] at ih ⊢
    simp [wrapAlt, ih, pack_singleton]

theorem rewrap_view (u : Bits) (h : List (Bits × Bits)) :
    rewrap (pack (controllerView u h)) = pack (controllerView u (wrapHist h)) := by
  rw [rewrap, trun_pack]
  have := wrapAlt_flatten h []
  simp only [List.append_nil, wrapAlt] at this
  simp [controllerView, wrapAlt, this]

theorem rewrap_view_query (u : Bits) (h : List (Bits × Bits)) (q : Bits) :
    rewrap (pack (controllerView u h ++ [q])) =
      pack (controllerView u (wrapHist h) ++ [pack [q]]) := by
  rw [rewrap, trun_pack]
  have := wrapAlt_flatten h [q]
  simp [controllerView, wrapAlt, this, pack_singleton]

theorem wout_length (s : Bool × Bool) (b : Bool) : (wout s b).length ≤ 3 := by
  obtain ⟨a, c⟩ := s
  cases a <;> cases c <;> cases b <;> simp [wout]

theorem rewrap_length (v : Bits) : (rewrap v).length ≤ 3 * v.length :=
  length_trun_le _ _ 3 wout_length _ _

theorem rewrap_computed : ∃ c : ℕ, ∀ n, ComputedBySize rewrap n (c * (n + 1) ^ 7) := by
  have := transducer_computedBySize wδ wout (fun _ => true) (false, false) 3 wout_length
  obtain ⟨c, h⟩ := this
  refine ⟨c, fun n => ?_⟩
  have h' := h n
  simp only [if_true] at h'
  exact h'

/-! ### The first-item transducer -/

/-- `0`: expecting a tag; `1`: expecting data; `2`: the first item is complete. -/
def fδ (s : Fin 3) (b : Bool) : Fin 3 :=
  if s = 0 then (if b then 1 else 2) else if s = 1 then 0 else 2

def fout (s : Fin 3) (b : Bool) : Bits := if s = 1 then [b] else []

theorem trun_done (x : Bits) : trun fδ fout 2 x = [] ∧ tstate fδ 2 x = 2 := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons b x ih =>
    have h1 : fδ 2 b = 2 := by simp [fδ]
    have h2 : fout 2 b = [] := by simp [fout]
    exact ⟨by simp [trun, h1, h2, ih.1], by simpa [tstate, h1] using ih.2⟩

theorem first_item (x cur : Bits) :
    (unpackAux x cur).getD 0 [] =
      if decide (tstate fδ 0 x = 2) then cur.reverse ++ trun fδ fout 0 x else [] := by
  induction x, cur using unpackAux.induct with
  | case1 cur => simp [unpackAux, tstate]
  | case2 rest cur _ =>
    have h1 : fδ 0 false = 2 := by simp [fδ]
    have h2 : fout 0 false = [] := by simp [fout]
    have h3 : tstate fδ 0 (false :: rest) = 2 := by
      show tstate fδ (fδ 0 false) rest = 2
      rw [h1]; exact (trun_done rest).2
    simp [unpackAux, h3, trun, h1, h2, (trun_done rest).1]
  | case3 b rest cur ih =>
    have h1 : fδ 0 true = 1 := by simp [fδ]
    have h2 : fδ 1 b = 0 := by simp [fδ]
    have h3 : fout 0 true = [] := by simp [fout]
    have h4 : fout 1 b = [b] := by simp [fout]
    have h5 : tstate fδ 0 (true :: b :: rest) = tstate fδ 0 rest := by
      show tstate fδ (fδ (fδ 0 true) b) rest = _
      rw [h1, h2]
    rw [unpackAux, ih, h5]
    simp [trun, h1, h2, h3, h4]
  | case4 cur =>
    have h1 : fδ 0 true = 1 := by simp [fδ]
    simp [unpackAux, tstate, h1]

theorem coordMsg_zero_eq (x : Bits) :
    coordMsg 0 x = if decide (tstate fδ 0 x = 2) then trun fδ fout 0 x else [] := by
  have := first_item x []
  simpa [coordMsg, unpack] using this

theorem coordMsg_zero_computed :
    ∃ c : ℕ, ∀ n, ComputedBySize (coordMsg 0) n (c * (n + 1) ^ 7) := by
  have h := transducer_computedBySize fδ fout (fun s => decide (s = 2)) 0 1
    (fun s b => by unfold fout; split <;> simp)
  have e : coordMsg 0 = fun x =>
      if decide (tstate fδ 0 x = 2) then trun fδ fout 0 x else [] := funext coordMsg_zero_eq
  rw [e]
  exact h

theorem coordMsg_zero_length (x : Bits) : (coordMsg 0 x).length ≤ x.length := by
  rw [coordMsg_zero_eq]
  split
  · have key : ∀ (l : Bits) (s : Fin 3), (trun fδ fout s l).length ≤ l.length := by
      intro l s
      have := length_trun_le fδ fout 1 (fun s b => by unfold fout; split <;> simp) s l
      simpa using this
    exact key x 0
  · simp

/-! ### The unwrapped strategy -/

noncomputable def unwrap (S : Strategy) : Strategy where
  n := S.n
  init := S.init
  steps := S.steps
  tape := S.tape
  toCore j v := S.toCore j (rewrap v)
  toVerifier j v := coordMsg 0 (S.toVerifier j (rewrap v))

/-- The state of the wrapped run that corresponds to a state of the unwrapped one. -/
def Rel (S : Strategy) (s : RunState (unwrap S).n) (t : RunState S.n) : Prop :=
  t.ket = s.ket ∧ t.hist = wrapHist s.hist ∧ s.answers = t.answers.map (coordMsg 0)

theorem run_rel (S : Strategy) (q q' : ℕ → List Bits → Bits)
    (hq : ∀ j as, q' j as = pack [q j (as.map (coordMsg 0))]) (u : Bits) (cs : List Bits) :
    Rel S ((unwrap S).run q u cs) (S.run q' u cs) := by
  unfold Strategy.run
  induction cs using List.reverseRecOn with
  | nil =>
    simp only [Rel, List.foldl_nil, wrapHist, List.map_nil, and_true]
    rfl
  | append_singleton cs c ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize cs.foldl ((unwrap S).runStep q u) ⟨(unwrap S).init, [], []⟩ = s at ih ⊢
    generalize cs.foldl (S.runStep q' u) ⟨S.init, [], []⟩ = t at ih ⊢
    obtain ⟨k, h, as⟩ := s
    obtain ⟨k', h', as'⟩ := t
    obtain ⟨e1, e2, e3⟩ := ih
    dsimp only at e1 e2 e3
    subst e1 e2 e3
    have hlen : (wrapHist h).length = h.length := by simp [wrapHist]
    have happ : ∀ a : Bits, wrapHist (h ++ [(a, c)]) = wrapHist h ++ [(pack [a], c)] := by
      intro a; simp [wrapHist]
    have hQ : q' h.length as' = pack [q h.length (as'.map (coordMsg 0))] := hq _ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [Strategy.runStep, hlen, hQ]
      show _ = act (outcomeProj (S.stepAt h.length).outW c *
        (S.stepAt h.length).op (S.toCore h.length (rewrap (pack (controllerView u h ++
          [q h.length (as'.map (coordMsg 0))]))))) k'
      rw [rewrap_view_query]
    · simp only [Strategy.runStep, hlen, hQ, happ]
    · simp only [Strategy.runStep, hlen, hQ, List.map_append, List.map_cons, List.map_nil]
      congr 1
      show [coordMsg 0 (S.toVerifier h.length (rewrap (pack (controllerView u
        (h ++ [(q h.length (as'.map (coordMsg 0)), c)])))))] = _
      rw [rewrap_view, happ]

theorem coordTranscript_wrap (h : List (Bits × Bits)) (a : List Bits) :
    coordTranscript 0 (((wrapHist h).map Prod.fst).zip a) =
      (h.map Prod.fst).zip (a.map (coordMsg 0)) := by
  induction h generalizing a with
  | nil => rfl
  | cons p h ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      have e : coordTranscript 0 (((wrapHist (p :: h)).map Prod.fst).zip (x :: a)) =
          (coordMsg 0 (pack [p.1]), coordMsg 0 x) ::
            coordTranscript 0 (((wrapHist h).map Prod.fst).zip a) := rfl
      rw [e, ih, coordMsg_pack_singleton]
      rfl

theorem accept_eq (W : Verifier) (S : Strategy) (lam : ℕ) :
    (unwrap S).acceptProb W lam = S.acceptProb (W.parallel (fun _ => 1) (fun _ => 1)) lam := by
  classical
  unfold Strategy.acceptProb Strategy.eventProb
  set V := W.parallel (fun _ => 1) (fun _ => 1) with hV
  have hc : V.coins lam = W.coins lam := by simp [hV, Verifier.parallel]
  have hr : V.rounds lam = W.rounds lam := rfl
  rw [hc, hr]
  unfold avgCoins
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  show _ * _ = _ * _
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  have hco : coordCoins (W.coins lam) 0 (toBits r) = toBits r := by
    simp [coordCoins, toBits]
  have hq : ∀ j as, V.query lam (toBits r) j as =
      pack [W.query lam (toBits r) j (as.map (coordMsg 0))] := by
    intro j as
    simp only [hV, Verifier.parallel, coordAnswers, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, hco]
  have R := run_rel S (W.query lam (toBits r)) (V.query lam (toBits r)) hq (toBits u)
    (S.outcomeList f)
  unfold Strategy.runAgainst
  obtain ⟨e1, e2, e3⟩ := R
  have hτ : coordTranscript 0 (transcriptOf (S.run (V.query lam (toBits r)) (toBits u)
        (S.outcomeList f))) =
      transcriptOf ((unwrap S).run (W.query lam (toBits r)) (toBits u) (S.outcomeList f)) := by
    unfold transcriptOf
    rw [e2, e3]
    exact coordTranscript_wrap _ _
  have hv : ∀ τ, V.verdict lam (toBits r) τ =
      W.verdict lam (toBits r) (coordTranscript 0 τ) := by
    intro τ
    have h1 : List.range 1 = [0] := rfl
    simp only [hV, Verifier.parallel, Verifier.acceptCount, h1, Verifier.coordVerdict,
      List.countP_cons, List.countP_nil, hco]
    cases W.verdict lam (toBits r) (coordTranscript 0 τ) <;> simp
  have hiff : W.verdict lam (toBits r) (transcriptOf ((unwrap S).run (W.query lam (toBits r))
        (toBits u) (S.outcomeList f))) =
      V.verdict lam (toBits r) (transcriptOf (S.run (V.query lam (toBits r)) (toBits u)
        (S.outcomeList f))) := by
    rw [hv, hτ]
  have hket : ‖((unwrap S).run (W.query lam (toBits r)) (toBits u) (S.outcomeList f)).ket‖ ^ 2 =
      ‖(S.run (V.query lam (toBits r)) (toBits u) (S.outcomeList f)).ket‖ ^ 2 := by
    rw [e1]
    rfl
  by_cases h : W.verdict lam (toBits r) (transcriptOf ((unwrap S).run (W.query lam (toBits r))
      (toBits u) (S.outcomeList f))) = true
  · exact (if_pos h).trans (hket.trans (if_pos (hiff.symm.trans h)).symm)
  · exact (if_neg h).trans (if_neg (fun h' => h (hiff.trans h'))).symm

theorem isQPT_unwrap (A : ℕ → Strategy) (hA : IsQPT A) : IsQPT (fun lam => unwrap (A lam)) := by
  obtain ⟨hvalid, hsize, ⟨s1, ⟨P1, hP1⟩, hc1⟩, ⟨s2, ⟨P2, hP2⟩, hc2⟩, L, ⟨PL, hPL⟩, hL⟩ := hA
  obtain ⟨cw, hw⟩ := rewrap_computed
  obtain ⟨cf, hf⟩ := coordMsg_zero_computed
  -- the size of `rewrap` and of a controller function composed with it, in `N = lam + j + n`
  let sw : ℕ → ℕ := fun N => cw * (N + 1) ^ 7
  let sc : Polynomial ℕ → ℕ → ℕ := fun P N => compSize (sw N) (3 * N) (P.eval (4 * N))
  have hsw : PolyBound sw :=
    polyBound_mul (polyBound_const _) (polyBound_pow (polyBound_add polyBound_id
      (polyBound_const _)) _)
  have hsc : ∀ P : Polynomial ℕ, PolyBound (sc P) := by
    intro P
    refine polyBound_compSize hsw (polyBound_mul (polyBound_const _) polyBound_id) ?_
    exact ⟨P.comp (Polynomial.C 4 * Polynomial.X), fun n => by simp⟩
  have comp1 : ∀ (g : ℕ → ℕ → Bits → Bits) (s : ℕ → ℕ) (P : Polynomial ℕ),
      (∀ n, s n ≤ P.eval n) → (∀ lam j n, ComputedBySize (g lam j) n (s (lam + j + n))) →
      ∀ lam j n, ComputedBySize (fun x => g lam j (rewrap x)) n (sc P (lam + j + n)) := by
    intro g s P hP hg lam j n
    set N := lam + j + n with hN
    have hn : n ≤ N := by omega
    refine computedBySize_comp (sg := sw N) (B := 3 * N) (sf := P.eval (4 * N)) ?_ ?_ ?_
    · refine computedBySize_mono (hw n) ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · intro x hx
      exact (rewrap_length x).trans (by omega)
    · intro m hm
      refine computedBySize_mono (hg lam j m) ((hP _).trans (eval_mono P (by omega)))
  refine ⟨fun lam => hvalid lam, hsize, ⟨sc P1, hsc P1, ?_⟩, ?_, L, ⟨PL, hPL⟩, ?_⟩
  · exact comp1 (fun lam j => (A lam).toCore j) s1 P1 hP1 hc1
  · let sB : ℕ → ℕ := fun N => PL.eval N
    let s3 : ℕ → ℕ := fun N => compSize (sc P2 N) (sB N) (cf * (sB N + 1) ^ 7)
    have hsB : PolyBound sB := polyBound_eval PL
    refine ⟨s3, polyBound_compSize (hsc P2) hsB (polyBound_mul (polyBound_const _)
      (polyBound_pow (polyBound_add hsB (polyBound_const _)) _)), fun lam j n => ?_⟩
    refine computedBySize_comp (f := coordMsg 0)
      (g := fun x => (A lam).toVerifier j (rewrap x))
      (comp1 (fun lam j => (A lam).toVerifier j) s2 P2 hP2 hc2 lam j n) ?_ ?_
    · intro x _
      exact ((hL lam j _).2.trans (hPL lam)).trans (eval_mono PL (by omega))
    · intro m hm
      exact computedBySize_mono (hf m)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · intro lam j v
    exact ⟨(hL lam j _).1, (coordMsg_zero_length _).trans (hL lam j _).2⟩

theorem unwrap_one (W : Verifier) (A : ℕ → Strategy) (hA : IsQPT A) :
    ∃ A' : ℕ → Strategy, IsQPT A' ∧ ∀ lam,
      (A' lam).acceptProb W lam =
        (A lam).acceptProb (W.parallel (fun _ => 1) (fun _ => 1)) lam :=
  ⟨fun lam => unwrap (A lam), isQPT_unwrap A hA, fun lam => accept_eq W (A lam) lam⟩

end TightPQRepetition.Main.Dev.Unwrap
end

section
set_option autoImplicit false

instance : Nonempty TightPQRepetition.Main.PreOutput := ⟨⟨[], 0, fun _ => []⟩⟩

namespace TightPQRepetition.Main.Dev.Cor53

open QAlgorithms TightPQRepetition.Main Polynomial

lemma polyBound_mono {p : ℕ → ℕ} (hp : PolyBound p) :
    ∃ P : Polynomial ℕ, (∀ n, p n ≤ P.eval n) ∧ Monotone (fun n => P.eval n) := by
  obtain ⟨P, hP⟩ := hp
  refine ⟨P, hP, fun a b hab => ?_⟩
  simp only [Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum (fun n _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _))

lemma polyBound_of_le {p q : ℕ → ℕ} (hq : PolyBound q) (h : ∀ n, p n ≤ q n) : PolyBound p := by
  obtain ⟨Q, hQ⟩ := hq
  exact ⟨Q, fun n => (h n).trans (hQ n)⟩

lemma polyBound_add {p q : ℕ → ℕ} (hp : PolyBound p) (hq : PolyBound q) :
    PolyBound (fun n => p n + q n) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  exact ⟨P + Q, fun n => by rw [eval_add]; exact add_le_add (hP n) (hQ n)⟩

lemma polyBound_mul {p q : ℕ → ℕ} (hp : PolyBound p) (hq : PolyBound q) :
    PolyBound (fun n => p n * q n) := by
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  exact ⟨P * Q, fun n => by rw [eval_mul]; exact Nat.mul_le_mul (hP n) (hQ n)⟩

lemma polyBound_eventually {p : ℕ → ℕ} (hp : PolyBound p) :
    ∃ d : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → p n ≤ (n + 1) ^ d := by
  obtain ⟨P, hP⟩ := hp
  refine ⟨P.natDegree + 1, P.eval 1, fun n hn => ?_⟩
  refine (hP n).trans ?_
  have h1 : P.eval n ≤ P.eval 1 * (n + 1) ^ P.natDegree := by
    rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [one_pow, mul_one]
    refine Nat.mul_le_mul_left _ ?_
    have : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) this)
  refine h1.trans ?_
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

lemma negl_contra (μa μb : ℕ → ℝ) (ha : Negligible μa) (hb : Negligible μb)
    (k : ℕ → ℕ) (hk : PolyBound k) (c : ℕ) (Λ : Set ℕ) (hΛ : Λ.Infinite)
    (hk1 : ∀ n ∈ Λ, 1 ≤ k n)
    (h : ∀ n ∈ Λ, (1 / ((n : ℝ) + 1) ^ c) / (2 * (k n : ℝ)) ≤ μa n + μb n) : False := by
  obtain ⟨d, N, hd⟩ := polyBound_eventually hk
  obtain ⟨Na, hNa⟩ := ha.2 (d + c + 2)
  obtain ⟨Nb, hNb⟩ := hb.2 (d + c + 2)
  obtain ⟨n, hn, hgt⟩ := hΛ.exists_gt (N + Na + Nb + 3)
  have h1 := h n hn
  have h2 := hNa n (by omega)
  have h3 := hNb n (by omega)
  have hkn : (k n : ℝ) ≤ ((n : ℝ) + 1) ^ d := by exact_mod_cast hd n (by omega)
  have hk0 : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk1 n hn
  have hn4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by
    have : 3 ≤ n := by omega
    have : (3 : ℝ) ≤ n := by exact_mod_cast this
    linarith
  set x : ℝ := (n : ℝ) + 1 with hx
  have hx0 : 0 < x := by linarith
  have hlow : 1 / (x ^ c * (2 * x ^ d)) ≤ 1 / x ^ c / (2 * (k n : ℝ)) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hhigh : 2 * (1 / x ^ (d + c + 2)) ≤ 1 / (x ^ c * (2 * x ^ d)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have e : x ^ (d + c + 2) = x ^ c * x ^ d * x ^ 2 := by ring
    rw [e]
    have : (4 : ℝ) ≤ x ^ 2 := by nlinarith
    have hp : (0:ℝ) ≤ x ^ c * x ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hp]
  linarith

lemma bitsVal_testBit (len m : ℕ) :
    bitsVal (List.ofFn fun i : Fin len => m.testBit i) = m % 2 ^ len := by
  induction len generalizing m with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ len ih =>
    rw [List.ofFn_succ]
    have : (fun i : Fin len => m.testBit (i.succ : ℕ)) = fun i : Fin len => (m / 2).testBit i := by
      funext i; simp [Nat.testBit_succ]
    rw [this]
    show 2 * bitsVal (List.ofFn fun i : Fin len => (m / 2).testBit i) + (m.testBit 0).toNat = _
    rw [ih, pow_succ', Nat.mod_mul]
    have : (m.testBit 0).toNat = m % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [this]; ring

lemma exists_approx (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (P : ℕ) : ∃ a, IsApprox x P a := by
  set m := ⌊x * 2 ^ P⌋₊ with hm
  have hmle : m ≤ 2 ^ P := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (by positivity) h1
  have hlt : m < 2 ^ (P + 2) := by
    have : 0 < 2 ^ P := Nat.two_pow_pos P
    rw [pow_add]; omega
  refine ⟨List.ofFn fun i : Fin (P + 2) => m.testBit i, by simp, ?_⟩
  rw [bitsVal_testBit, Nat.mod_eq_of_lt hlt]
  have hp : (0:ℝ) < 2 ^ P := by positivity
  have a1 : (m:ℝ) ≤ x * 2 ^ P := Nat.floor_le (by positivity)
  have a2 : x * 2 ^ P < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have e : x - (m:ℝ) / 2 ^ P = (x * 2 ^ P - m) / 2 ^ P := by field_simp
  rw [e, abs_div, abs_of_pos hp]
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma unpackAux_length (x cur : Bits) : ∀ y ∈ unpackAux x cur, y.length ≤ x.length + cur.length := by
  fun_induction unpackAux x cur with
  | case1 => simp
  | case2 rest cur ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | h
    · simp
    · have := ih y h; simp at this ⊢; omega
  | case3 b rest cur ih =>
    intro y hy
    have := ih y hy; simp at this ⊢; omega
  | case4 => simp

lemma coordMsg_length (i : ℕ) (x : Bits) : (coordMsg i x).length ≤ x.length := by
  unfold coordMsg
  rw [List.getD_eq_getElem?_getD]
  rcases h : (unpack x)[i]? with _ | y
  · simp
  · have := unpackAux_length x [] y (List.mem_of_getElem? h)
    simpa using this

lemma pack_length_le (l : List Bits) (M : ℕ) (h : ∀ y ∈ l, y.length ≤ M) :
    (pack l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have ha : (packOne a).length = 2 * a.length + 1 := by
      unfold packOne
      simp [List.length_flatMap]; omega
    have : pack (a :: l) = packOne a ++ pack l := by simp [pack]
    rw [this, List.length_append, ha, List.length_cons, Nat.add_mul, one_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

lemma cbs_mono {f : Bits → Bits} {n s s' : ℕ} (h : ComputedBySize f n s) (hs : s ≤ s') :
    ComputedBySize f n s' := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  exact ⟨L, C, h1.trans hs, h2.trans hs, h3⟩

lemma simReplay_answers (E : EncScheme) (V : Verifier) (lam k : ℕ) (B : Strategy) (o : PreOutput)
    (u : Bits) (pairs : List (Bits × Bits)) (M : ℕ) (hB : ∀ j v, (B.toVerifier j v).length ≤ M) :
    ∀ y ∈ (simReplay E V lam k B o u pairs).2, y.length ≤ M := by
  unfold simReplay
  suffices H : ∀ (st : List (Bits × Bits) × List Bits), (∀ y ∈ st.2, y.length ≤ M) →
      ∀ y ∈ (pairs.foldl (fun st p =>
        (st.1 ++ [(simJoint E V lam k B o u st.1.length p.1 st.2, p.2)],
          st.2 ++ [B.toVerifier st.1.length (pack (controllerView (u.take B.tape)
            (st.1 ++ [(simJoint E V lam k B o u st.1.length p.1 st.2, p.2)])))])) st).2,
        y.length ≤ M from H ([], []) (by simp)
  induction pairs with
  | nil => intro st h; simpa using h
  | cons p l ih =>
    intro st h
    rw [List.foldl_cons]
    apply ih
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h y hy
    · rw [List.mem_singleton] at hy; subst hy; exact hB _ _

lemma getLastD_length_le (l : List Bits) (M : ℕ) (h : ∀ y ∈ l, y.length ≤ M) :
    (l.getLastD []).length ≤ M := by
  rw [List.getLastD_eq_getLast?]
  rcases e : l.getLast? with _ | y
  · simp
  · exact h y (List.mem_of_getLast? e)

lemma acceptProb_zero_of_gt (S : Strategy) (E : EncScheme) (V : Verifier) (lam k t : ℕ)
    (h : k < t) : S.acceptProb (hatPar E V k t) lam = 0 := by
  have hv : ∀ r τ, ¬ (hatPar E V k t).verdict lam r τ = true := by
    intro r τ hc
    have hc' : t ≤ (hatV E V).acceptCount lam (List.range k) r τ := by
      simpa [hatPar, Verifier.parallel] using hc
    have : (hatV E V).acceptCount lam (List.range k) r τ ≤ k := by
      unfold Verifier.acceptCount
      exact List.countP_le_length.trans (by simp)
    omega
  unfold Strategy.acceptProb Strategy.eventProb
  simp [hv, TightPQRepetition.Main.Dev.Prob.avgCoins_const]

lemma binomTail_zero (k : ℕ) (ε : ℝ) : binomTail k 0 ε = 1 := by
  unfold binomTail
  simp only [Nat.cast_nonneg, if_true]
  have h : (ε + (1 - ε)) ^ k = 1 := by rw [show ε + (1 - ε) = 1 by ring, one_pow]
  rw [add_pow] at h
  refine Eq.trans (Finset.sum_congr rfl (fun s _ => by ring)) h

end TightPQRepetition.Main.Dev.Cor53

namespace TightPQRepetition.Main

open QAlgorithms Polynomial TightPQRepetition.Main.Dev.Cor53 in
theorem chk_corollary_5_3 (E : EncScheme) (hE : E.IsEfficient) (hsec : E.IsSemanticallySecure)
    (V : Verifier) (hV : V.IsEfficient) (ε : ℕ → ℝ) (hεc : EfficientlyComputable ε)
    (hε0 : ∀ lam, 0 ≤ ε lam) (hε1 : ∀ lam, ε lam ≤ 1) (hsound : V.IsSound ε)
    (k t : ℕ → ℕ) (hk : PolyBound k) (ht : PolyBound t) (htk : ∀ lam, t lam ≤ k lam) :
    ∀ B : ℕ → Strategy, IsQPT B → ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      (B lam).acceptProb (hatPar E V (k lam) (t lam)) lam ≤
        binomTail (k lam) (t lam) (ε lam) + μ lam := by
  intro B hB
  classical
  set a : ℕ → ℝ := fun lam => (B lam).acceptProb (hatPar E V (k lam) (t lam)) lam with ha
  set b : ℕ → ℝ := fun lam => binomTail (k lam) (t lam) (ε lam) with hb
  refine ⟨fun lam => max 0 (a lam - b lam), ?_, fun lam => ?_⟩
  swap
  · have := le_max_right 0 (a lam - b lam)
    show a lam ≤ b lam + max 0 (a lam - b lam)
    linarith
  refine ⟨fun n => le_max_left _ _, fun c => ?_⟩
  by_contra hcon
  push Not at hcon
  set ν : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ c with hν
  have hνpos : ∀ n, 0 < ν n := fun n => by simp only [hν]; positivity
  have hν1 : ∀ n, ν n ≤ 1 := fun n => by
    simp only [hν]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  set Λ : Set ℕ := {n | 1 ≤ n ∧ b n + ν n ≤ a n} with hΛ
  have hΛinf : Λ.Infinite := by
    refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨n, hn, h⟩ := hcon (N + 1)
    refine ⟨n, ⟨by omega, ?_⟩, by omega⟩
    have hp := hνpos n
    have h' : ν n ≤ max 0 (a n - b n) := h
    rcases le_total (a n - b n) 0 with h0 | h0
    · rw [max_eq_left h0] at h'; linarith
    · rw [max_eq_right h0] at h'; linarith
  have ha1 : ∀ n, a n ≤ 1 := fun n => Dev.Prob.acceptProb_le_one _ (hB.1 n) _ _
  have ht1 : ∀ n ∈ Λ, 1 ≤ t n := by
    intro n hn
    by_contra h
    have h0 : t n = 0 := by omega
    have hb1 : b n = 1 := by simp only [hb, h0, Nat.cast_zero]; exact binomTail_zero _ _
    have := hn.2; have := ha1 n; have := hνpos n; linarith
  have hk1 : ∀ n ∈ Λ, 1 ≤ k n := fun n hn => (ht1 n hn).trans (htk n)
  obtain ⟨T, hTeff, ⟨q, hq, hcost⟩, hT⟩ := lemma_3_7 E hE V hV
  have hex : ∀ n ∈ Λ, ∃ o : PreOutput,
      o.IsWellFormed V ⟨n, t n, k n, ν n, ε n⟩ ∧
        o.IsGood E V (B n) ⟨n, t n, k n, ν n, ε n⟩ := by
    intro n hn
    set p : PreParams := ⟨n, t n, k n, ν n, ε n⟩ with hp
    obtain ⟨aν, haν⟩ := exists_approx (ν n) (hνpos n).le (hν1 n) (T.prec p.index)
    obtain ⟨aε, haε⟩ := exists_approx (ε n) (hε0 n) (hε1 n) (T.prec p.index)
    obtain ⟨h1, h2⟩ := hT p (B n) (hB.1 n) (hk1 n hn) (htk n) (hνpos n) (hν1 n) (hε0 n) (hε1 n)
      aν aε haν haε
    have h3 := h2 hn.2
    have hpos : (0:ℝ) < 1 - (1 / 2) ^ p.lam := by
      have : (1 / 2 : ℝ) ^ p.lam < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by have := hn.1; simp only [hp]; omega)
      linarith
    exact Dev.Prob.exists_output T E V p aν aε (B n) (hB.1 n) _ _ h1 (hpos.trans_le h3)
  choose! o hoW hoG using hex
  set A' : ℕ → Strategy := fun n => if n ∈ Λ then simAdversary E V n (k n) (B n) (o n) else B n
    with hA'
  have hA'in : ∀ n ∈ Λ, A' n = simAdversary E V n (k n) (B n) (o n) := fun n hn => if_pos hn
  have hA'out : ∀ n ∉ Λ, A' n = B n := fun n hn => if_neg hn
  have hQ : IsQPT A' := by
    obtain ⟨hBv, hBsize, ⟨sc, hsc, hBc⟩, ⟨sv, hsv, hBv'⟩, L, hL, hLb⟩ := hB
    obtain ⟨Pq, hPq, mq⟩ := polyBound_mono hq
    obtain ⟨Pk, hPk, mk⟩ := polyBound_mono hk
    obtain ⟨Pc, hPc, mc⟩ := polyBound_mono hsc
    obtain ⟨Pv, hPv, mv⟩ := polyBound_mono hsv
    let S : Polynomial ℕ := Pc + Pv
    have mS : Monotone (fun n => S.eval n) := fun a b h => by
      simp only [S, eval_add]; exact add_le_add (mc h) (mv h)
    let inner : Polynomial ℕ := Pq.comp (X + Pk)
    let total : Polynomial ℕ := Pq.comp (X + Pk + S.comp (X + inner))
    have hcc : ∀ n ∈ Λ, ∀ j m,
        ComputedBySize ((A' n).toCore j) m (total.eval (n + j + m)) ∧
        ComputedBySize ((A' n).toVerifier j) m (total.eval (n + j + m)) := by
      intro n hn j m
      let s : ℕ → ℕ := fun x => S.eval (n + x)
      have ms : Monotone s := fun a b h => mS (by omega)
      have hCC : (B n).ControllerCost s := by
        intro j' m'
        have e : n + j' + m' = n + (j' + m') := by omega
        refine ⟨cbs_mono (hBc n j' m') ?_, cbs_mono (hBv' n j' m') ?_⟩
        · rw [e]; simp only [s, S, eval_add]; exact (hPc _).trans (Nat.le_add_right _ _)
        · rw [e]; simp only [s, S, eval_add]; exact (hPv _).trans (Nat.le_add_left _ _)
      have h := (hcost ⟨n, t n, k n, ν n, ε n⟩ (o n) (B n) s (hoW n hn) ms hCC).2 j m
      rw [hA'in n hn]
      have hle : q (n + k n + (j + m) + s (q (n + k n + (j + m)))) ≤ total.eval (n + j + m) := by
        set x := n + j + m with hx
        have e1 : n + k n + (j + m) = x + k n := by omega
        rw [e1]
        have hkx : k n ≤ Pk.eval x := (hPk n).trans (mk (by omega))
        have hin : q (x + k n) ≤ inner.eval x := by
          simp only [inner, eval_comp, eval_add, eval_X]
          exact (hPq _).trans (mq (by omega))
        simp only [total, eval_comp, eval_add, eval_X]
        refine (hPq _).trans (mq ?_)
        have : s (q (x + k n)) ≤ S.eval (x + inner.eval x) := mS (by omega)
        omega
      exact ⟨cbs_mono h.1 hle, cbs_mono h.2 hle⟩
    unfold IsQPT Efficient₂
    refine ⟨fun n => ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hn : n ∈ Λ
      · rw [hA'in n hn]
        exact ⟨(hBv n).1, (hBv n).2⟩
      · rw [hA'out n hn]; exact hBv n
    · refine polyBound_of_le (polyBound_add hBsize
        (q := fun n => Pq.eval (n + Pk.eval n)) ⟨Pq.comp (X + Pk), fun n => by simp [eval_comp]⟩)
        (fun n => ?_)
      by_cases hn : n ∈ Λ
      · rw [hA'in n hn]
        have hCC : (B n).ControllerCost (fun x => S.eval (n + x)) := by
          intro j' m'
          have e : n + j' + m' = n + (j' + m') := by omega
          refine ⟨cbs_mono (hBc n j' m') ?_, cbs_mono (hBv' n j' m') ?_⟩
          · rw [e]; simp only [S, eval_add]; exact (hPc _).trans (Nat.le_add_right _ _)
          · rw [e]; simp only [S, eval_add]; exact (hPv _).trans (Nat.le_add_left _ _)
        have h := (hcost ⟨n, t n, k n, ν n, ε n⟩ (o n) (B n) _ (hoW n hn)
          (fun a b h => mS (by omega)) hCC).1
        refine h.trans (Nat.add_le_add_left ?_ _)
        exact (hPq _).trans (mq (Nat.add_le_add_left (hPk n) _))
      · rw [hA'out n hn]; exact Nat.le_add_right _ _
    · refine ⟨fun x => total.eval x + Pc.eval x, ⟨total + Pc, fun x => by simp⟩, fun n j m => ?_⟩
      show ComputedBySize ((A' n).toCore j) m _
      by_cases hn : n ∈ Λ
      · exact cbs_mono (hcc n hn j m).1 (Nat.le_add_right _ _)
      · rw [hA'out n hn]
        exact cbs_mono (hBc n j m) ((hPc _).trans (Nat.le_add_left _ _))
    · refine ⟨fun x => total.eval x + Pv.eval x, ⟨total + Pv, fun x => by simp⟩, fun n j m => ?_⟩
      show ComputedBySize ((A' n).toVerifier j) m _
      by_cases hn : n ∈ Λ
      · exact cbs_mono (hcc n hn j m).2 (Nat.le_add_right _ _)
      · rw [hA'out n hn]
        exact cbs_mono (hBv' n j m) ((hPv _).trans (Nat.le_add_left _ _))
    · refine ⟨fun n => L n + k n * (2 * L n + 1), ?_, fun n j v => ?_⟩
      · exact polyBound_add hL (polyBound_mul hk (polyBound_add
          (polyBound_mul ⟨C 2, fun _ => by simp⟩ hL) ⟨1, fun _ => by simp⟩))
      by_cases hn : n ∈ Λ
      swap
      · rw [hA'out n hn]
        exact ⟨(hLb n j v).1.trans (Nat.le_add_right _ _), (hLb n j v).2.trans (Nat.le_add_right _ _)⟩
      rw [hA'in n hn]
      refine ⟨(hLb n j _).1.trans (Nat.le_add_right _ _), ?_⟩
      refine le_trans ?_ (Nat.le_add_left _ _)
      simp only [simAdversary]
      refine (pack_length_le _ (L n) (fun y hy => ?_)).trans ?_
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
        refine (coordMsg_length _ _).trans (getLastD_length_le _ _ ?_)
        exact simReplay_answers _ _ _ _ _ _ _ _ _ (fun j v => (hLb n j v).2)
      · rw [List.length_map]
        exact Nat.mul_le_mul_right _ (hoW n hn).2.1
  have hlen : ∀ n ∈ Λ, 1 ≤ (o n).S.length ∧ (o n).S.length ≤ k n ∧ (o n).t' ≤ t n ∧
      1 ≤ (o n).t' := by
    intro n hn
    have h := hoW n hn
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1 (ht1 n hn)⟩
  have hgood : ∀ n ∈ Λ,
      binomTail (o n).S.length (o n).t' (ε n) +
          (10 * ((o n).S.length : ℝ) - 1) / (10 * (k n : ℝ)) * ν n ≤
        (A' n).acceptProb (hatPar E V (o n).S.length (o n).t') n := by
    intro n hn
    rw [hA'in n hn]
    exact (hoG n hn).1
  have hpos : ∀ n ∈ Λ, 0 < (10 * ((o n).S.length : ℝ) - 1) / (10 * (k n : ℝ)) * ν n := by
    intro n hn
    have h1 : (1:ℝ) ≤ ((o n).S.length : ℝ) := by exact_mod_cast (hlen n hn).1
    have h2 : (1:ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1 n hn
    exact mul_pos (div_pos (by linarith) (by linarith)) (hνpos n)
  have htk' : ∀ n ∈ Λ, (o n).t' ≤ (o n).S.length := by
    intro n hn
    by_contra h
    push Not at h
    have h1 := hgood n hn
    rw [acceptProb_zero_of_gt _ _ _ _ _ _ h] at h1
    have h2 : binomTail (o n).S.length (o n).t' (ε n) = 0 := by
      unfold binomTail
      refine Finset.sum_eq_zero (fun s hs => if_neg ?_)
      have := Finset.mem_range.1 hs
      omega
    rw [h2] at h1
    have := hpos n hn
    linarith
  set Λ1 : Set ℕ := {n | n ∈ Λ ∧ (o n).S.length = 1} with hΛ1
  set Λ2 : Set ℕ := {n | n ∈ Λ ∧ 1 < (o n).S.length} with hΛ2
  have hsplit : Λ1.Infinite ∨ Λ2.Infinite := by
    rw [← Set.infinite_union]
    refine hΛinf.mono (fun n hn => ?_)
    rcases (hlen n hn).1.eq_or_lt with h | h
    · exact Or.inl ⟨hn, h.symm⟩
    · exact Or.inr ⟨hn, h⟩
  rcases hsplit with hinf | hinf
  · obtain ⟨Ahat, hAhat, hAeq⟩ := Dev.Unwrap.unwrap_one (hatV E V) A' hQ
    obtain ⟨A, hAq, μ3, hμ3, hsame⟩ := (lemma_3_5 V hV).1 E hE Ahat hAhat
    obtain ⟨μ4, hμ4, hs⟩ := hsound A hAq
    refine negl_contra μ3 μ4 hμ3 hμ4 k hk c Λ1 hinf (fun n hn => hk1 n hn.1) (fun n hn => ?_)
    have hn1 := hn.2
    have ht' : (o n).t' = 1 := by
      have := htk' n hn.1
      have := (hlen n hn.1).2.2.2
      omega
    have h1 := hgood n hn.1
    rw [hn1, ht'] at h1
    have hbt : binomTail 1 ((1:ℕ):ℤ) (ε n) = ε n := by
      unfold binomTail
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hbt] at h1
    have h2 : (A' n).acceptProb (hatPar E V 1 1) n = (Ahat n).acceptProb (hatV E V) n :=
      (hAeq n).symm
    rw [h2] at h1
    have h3 := (abs_le.1 (hsame n)).2
    have h4 := hs n
    have hkpos : (0:ℝ) < (k n : ℝ) := by exact_mod_cast hk1 n hn.1
    have h5 : ν n / (2 * (k n : ℝ)) ≤ (10 * ((1:ℕ):ℝ) - 1) / (10 * (k n : ℝ)) * ν n := by
      have e : (10 * ((1:ℕ):ℝ) - 1) / (10 * (k n : ℝ)) * ν n = 9 / 5 * (ν n / (2 * (k n:ℝ))) := by
        push_cast; field_simp; ring
      rw [e]
      have : 0 ≤ ν n / (2 * (k n : ℝ)) := div_nonneg (hνpos n).le (by positivity)
      linarith
    show ν n / (2 * (k n : ℝ)) ≤ μ3 n + μ4 n
    linarith
  · set k' : ℕ → ℕ := fun n => if n ∈ Λ then (o n).S.length else 0 with hk'def
    set t' : ℕ → ℕ := fun n => if n ∈ Λ then (o n).t' else 0 with ht'def
    have hk'e : ∀ n ∈ Λ, k' n = (o n).S.length := fun n hn => if_pos hn
    have ht'e : ∀ n ∈ Λ, t' n = (o n).t' := fun n hn => if_pos hn
    have hk' : PolyBound k' := polyBound_of_le hk (fun n => by
      by_cases hn : n ∈ Λ
      · rw [hk'e n hn]; exact (hlen n hn).2.1
      · simp [hk'def, hn])
    have ht' : PolyBound t' := polyBound_of_le ht (fun n => by
      by_cases hn : n ∈ Λ
      · rw [ht'e n hn]; exact (hlen n hn).2.2.1
      · simp [ht'def, hn])
    have hνinv : InversePoly ν := by
      refine ⟨hνpos, fun n => (n + 1) ^ c, ⟨(X + 1) ^ c, fun n => by simp⟩,
        fun n => by positivity, fun n => ?_⟩
      simp [hν]
    obtain ⟨A, hAq, μ1, hμ1, hA⟩ := theorem_5_1 E hE hsec V hV A' hQ k k' t' hk hk' ht' ν ε hνinv
      hεc hε0 hε1 Λ2
      (fun n hn => by
        rw [hk'e n hn.1, ht'e n hn.1]
        exact ⟨hn.2, (hlen n hn.1).2.1, htk' n hn.1⟩)
      (fun n hn => by
        rw [hk'e n hn.1, ht'e n hn.1]
        exact hgood n hn.1)
      (fun n hn => by
        rw [hk'e n hn.1, ht'e n hn.1, hA'in n hn.1]
        rcases (hoG n hn.1).2 with h | h
        · have := hn.2; omega
        · exact h)
    obtain ⟨μ2, hμ2, hs⟩ := hsound A hAq
    refine negl_contra μ1 μ2 hμ1 hμ2 k hk c Λ2 hinf (fun n hn => hk1 n hn.1) (fun n hn => ?_)
    have h1 := hA n hn
    have h2 := hs n
    show ν n / (2 * (k n : ℝ)) ≤ μ1 n + μ2 n
    linarith

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_corollary_5_3 := @TightPQRepetition.Main.chk_corollary_5_3
