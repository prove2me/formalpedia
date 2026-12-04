-- Prove2me | solution 1 for TightPQRepetition.Main.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:40:22.708156+00:00
-- url     : https://prove2.me/submissions/fc75380b-cff2-4704-b5c0-3bcd4849de92

import Mathlib
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction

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

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.L58

open QAlgorithms TightPQRepetition.Main

/-! ### Binomial tails -/

lemma binom_rec (n : ℕ) (t : ℤ) (ε : ℝ) :
    binomTail (n + 1) t ε = (1 - ε) * binomTail n t ε + ε * binomTail n (t - 1) ε := by
  have h1 : (1 - ε) * binomTail n t ε = ∑ s ∈ Finset.range (n + 2),
      if t ≤ (s : ℤ) then (n.choose s : ℝ) * ε ^ s * (1 - ε) ^ (n + 1 - s) else 0 := by
    rw [Finset.sum_range_succ _ (n + 1)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, ite_self, add_zero]
    unfold binomTail
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs' : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    rw [Nat.succ_sub hs', pow_succ]
    split_ifs <;> ring
  have h2 : ε * binomTail n (t - 1) ε = ∑ s ∈ Finset.range (n + 1),
      if t ≤ ((s + 1 : ℕ) : ℤ) then (n.choose s : ℝ) * ε ^ (s + 1) * (1 - ε) ^ (n - s) else 0 := by
    unfold binomTail
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have : (t - 1 ≤ (s : ℤ)) ↔ t ≤ ((s + 1 : ℕ) : ℤ) := by push_cast; omega
    simp only [this]
    split_ifs <;> ring
  rw [h1, h2]
  unfold binomTail
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1), add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Nat.choose_succ_succ', Nat.succ_sub_succ]
    split_ifs
    · push_cast; ring
    · simp
  · simp

lemma binom_bounds (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    ∀ t : ℤ, 0 ≤ binomTail n t ε ∧ binomTail n t ε ≤ 1 ∧
      binomTail n t ε ≤ binomTail n (t - 1) ε := by
  have h1' : 0 ≤ 1 - ε := by linarith
  induction n with
  | zero =>
    intro t
    have e : ∀ t : ℤ, binomTail 0 t ε = if t ≤ 0 then 1 else 0 := fun t => by
      simp [binomTail]
    rw [e, e]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> first | (exfalso; omega) | norm_num
  | succ n ih =>
    intro t
    obtain ⟨a0, a1, am⟩ := ih t
    obtain ⟨b0, b1, bm⟩ := ih (t - 1)
    rw [binom_rec, binom_rec]
    refine ⟨?_, ?_, ?_⟩
    · have := mul_nonneg h1' a0
      have := mul_nonneg h0 b0
      linarith
    · have := mul_le_mul_of_nonneg_left a1 h1'
      have := mul_le_mul_of_nonneg_left b1 h0
      linarith
    · have := mul_le_mul_of_nonneg_left am h1'
      have := mul_le_mul_of_nonneg_left bm h0
      linarith

/-! ### Event probabilities -/

open Classical in
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

lemma ev_eq (S : Strategy) (V : Verifier) (lam : ℕ) (E : Bits → List (Bits × Bits) → Prop) :
    S.eventProb V lam E = ((2 : ℝ) ^ V.coins lam)⁻¹ * ∑ r : Qubits (V.coins lam),
      ((2 : ℝ) ^ S.tape)⁻¹ * ∑ u : Qubits S.tape, ∑ f : S.Outcomes (V.rounds lam),
        ind (E (toBits r)
          (transcriptOf (S.runAgainst V lam (toBits r) (toBits u) (S.outcomeList f)))) *
        ‖(S.runAgainst V lam (toBits r) (toBits u) (S.outcomeList f)).ket‖ ^ 2 := by
  unfold Strategy.eventProb avgCoins ind
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  dsimp only
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  refine Finset.sum_congr rfl (fun f _ => ?_)
  split_ifs <;> simp

lemma ev_sum_le {ι : Type} [Fintype ι] (S : Strategy) (V : Verifier) (lam : ℕ)
    (E : ι → Bits → List (Bits × Bits) → Prop) (F : Bits → List (Bits × Bits) → Prop)
    (H : ∀ (r : Qubits (V.coins lam)) τ, ∑ i, ind (E i (toBits r) τ) = ind (F (toBits r) τ)) :
    ∑ i, S.eventProb V lam (E i) = S.eventProb V lam F := by
  simp only [ev_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, H]

lemma ev_add (S : Strategy) (V : Verifier) (lam : ℕ) (E F G : Bits → List (Bits × Bits) → Prop)
    (H : ∀ (r : Qubits (V.coins lam)) τ,
      ind (E (toBits r) τ) = ind (F (toBits r) τ) + ind (G (toBits r) τ)) :
    S.eventProb V lam E = S.eventProb V lam F + S.eventProb V lam G := by
  have := ev_sum_le (ι := Bool) S V lam (fun b => cond b F G) E (fun r τ => by
    rw [Fintype.sum_bool]; exact (H r τ).symm)
  rw [Fintype.sum_bool] at this
  exact this.symm

lemma ev_nonneg (S : Strategy) (V : Verifier) (lam : ℕ) (E : Bits → List (Bits × Bits) → Prop) :
    0 ≤ S.eventProb V lam E := by
  rw [ev_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => ?_))
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ => ?_))
  exact Finset.sum_nonneg (fun f _ => mul_nonneg (ind_nonneg _) (by positivity))

lemma ev_mono (S : Strategy) (V : Verifier) (lam : ℕ) (E F : Bits → List (Bits × Bits) → Prop)
    (H : ∀ r τ, E r τ → F r τ) : S.eventProb V lam E ≤ S.eventProb V lam F := by
  simp only [ev_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (by positivity)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by positivity)
  refine Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold ind
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (H _ _ h1) h2
  · norm_num
  · exact le_rfl

lemma ev_coins (S : Strategy) (hS : S.Valid) (V : Verifier) (lam : ℕ) (P : Bits → Prop) :
    S.eventProb V lam (fun r _ => P r) = avgCoins (V.coins lam) (fun r => ind (P r)) := by
  rw [ev_eq]
  unfold avgCoins
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h : ∀ u : Qubits S.tape, ∑ f : S.Outcomes (V.rounds lam),
      ind (P (toBits r)) *
        ‖(S.runAgainst V lam (toBits r) (toBits u) (S.outcomeList f)).ket‖ ^ 2
      = ind (P (toBits r)) := fun u => by
    rw [← Finset.mul_sum]
    unfold Strategy.runAgainst
    rw [TightPQRepetition.Main.Dev.Prob.sum_run S hS, mul_one]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ]
  simp

lemma toBits_inj {n : ℕ} (a b : Qubits n) : toBits a = toBits b ↔ a = b :=
  List.ofFn_inj

lemma avg_prefix (c n : ℕ) (h : c ≤ n) (q : Qubits c) :
    avgCoins n (fun r => ind (r.take c = toBits q)) = ((2 : ℝ) ^ c)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold avgCoins
  rw [← Equiv.sum_comp (Fin.appendEquiv c d), Fintype.sum_prod_type]
  have e : ∀ (a : Qubits c) (b : Qubits d),
      (toBits ((Fin.appendEquiv c d) (a, b))).take c = toBits a := by
    intro a b
    have : toBits ((Fin.appendEquiv c d) (a, b)) = toBits a ++ toBits b := by
      unfold toBits
      exact List.ofFn_fin_append a b
    rw [this, List.take_left' (by simp [toBits])]
  simp only [e, toBits_inj, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum]
  have : ∑ a : Qubits c, ind (a = q) = 1 := by
    rw [Finset.sum_eq_single q]
    · simp [ind]
    · intro b _ hb; simp [ind, hb]
    · simp
  rw [this]
  have hc : Fintype.card (Qubits d) = 2 ^ d := by simp [Qubits]
  rw [hc, pow_add]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma sum_prefix (c : ℕ) (r : Bits) (h : c ≤ r.length) (P : Prop) :
    ∑ q : Qubits c, ind (r.take c = toBits q ∧ P) = ind P := by
  have hl : (r.take c).length = c := by simp [h]
  let q0 : Qubits c := fun i => (r.take c)[i.val]'(by omega)
  have e : r.take c = toBits q0 := by
    unfold toBits
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp [q0]
  have : ∀ q : Qubits c, ind (r.take c = toBits q ∧ P) = if q0 = q then ind P else 0 := by
    intro q
    rw [e, toBits_inj]
    unfold ind
    split_ifs <;> simp_all
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp

/-! ### The hit-and-miss sampler -/

lemma hm_geom (x : RedCtx) (rq : Bits) (s : ℕ) :
    x.hmSuccess rq s = x.winProb rq * ∑ i ∈ Finset.range s, (1 - x.hitProb rq) ^ i := by
  induction s with
  | zero => simp [RedCtx.hmSuccess]
  | succ s ih =>
    rw [RedCtx.hmSuccess, ih, geom_sum_succ]
    ring

lemma hm_facts (w h γ : ℝ) (N : ℕ) (hw : 0 ≤ w) (hwh : w ≤ h) (hh : h ≤ 1) (hγ : 0 < γ)
    (hN : (1 - γ) ^ N < γ) :
    0 ≤ w * ∑ i ∈ Finset.range N, (1 - h) ^ i ∧
      w * ∑ i ∈ Finset.range N, (1 - h) ^ i ≤ 1 ∧
      w ≤ (w * ∑ i ∈ Finset.range N, (1 - h) ^ i) * h + γ := by
  have h1 : 0 ≤ 1 - h := by linarith
  have hs : 0 ≤ ∑ i ∈ Finset.range N, (1 - h) ^ i :=
    Finset.sum_nonneg (fun i _ => pow_nonneg h1 _)
  have hg : (∑ i ∈ Finset.range N, (1 - h) ^ i) * h = 1 - (1 - h) ^ N := by
    have := geom_sum_mul (1 - h) N
    linear_combination -this
  have hp : 0 ≤ (1 - h) ^ N := pow_nonneg h1 _
  have hp1 : (1 - h) ^ N ≤ 1 := pow_le_one₀ h1 (by linarith)
  refine ⟨mul_nonneg hw hs, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hwh hs
    rw [mul_comm h] at this
    linarith
  · have e : (w * ∑ i ∈ Finset.range N, (1 - h) ^ i) * h = w - w * (1 - h) ^ N := by
      rw [mul_assoc, hg]; ring
    rw [e]
    have key : w * (1 - h) ^ N ≤ γ := by
      by_cases hc : γ ≤ w
      · have : (1 - h) ^ N ≤ (1 - γ) ^ N := pow_le_pow_left₀ h1 (by linarith) _
        have : w * (1 - h) ^ N ≤ 1 * (1 - h) ^ N :=
          mul_le_mul_of_nonneg_right (le_trans hwh hh) hp
        linarith
      · have := mul_le_mul_of_nonneg_left hp1 hw
        linarith [not_le.1 hc]
    linarith

lemma pow_N_lt (γ : ℝ) (lam N : ℕ) (hγ1 : γ ≤ 1) (hlam : (1 / 2 : ℝ) ^ lam < γ)
    (hN : 2 * (lam : ℝ) ≤ γ * N) : (1 - γ) ^ N < γ := by
  have h1 : (1 - γ) ^ N ≤ Real.exp (-γ) ^ N :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg γ) _
  rw [← Real.exp_nat_mul] at h1
  have h2 : Real.exp ((N : ℝ) * -γ) ≤ Real.exp ((lam : ℝ) * -1) := by
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
    nlinarith
  rw [Real.exp_nat_mul (-1) lam] at h2
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h4 := pow_le_pow_left₀ (Real.exp_pos _).le h3 lam
  linarith

end TightPQRepetition.Main.Dev.L58

namespace TightPQRepetition.Main

open TightPQRepetition.Main.Dev.L58 QAlgorithms

theorem chk_lemma_5_8 (x : RedCtx) (hE : x.E.IsEfficient) (hV : x.V.IsEfficient) (hB : x.B.Valid)
    (hk' : 1 < x.k') (hk : x.k' ≤ x.k) (ht : x.t' ≤ x.k') (hν : 0 < x.ν)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlam : (1 / 2 : ℝ) ^ x.lam < x.ν / (10 * x.k))
    (hacc : binomTail x.k' x.t' ε + (10 * (x.k' : ℝ) - 1) / (10 * x.k) * x.ν ≤
      x.B.acceptProb x.par x.lam)
    (htail : TailBounds x.E x.V x.B x.lam x.k x.k' x.t' x.ν ε) :
    ε + 3 * x.ν / (5 * x.k) ≤ x.hmAccept := by
  classical
  have hkpos : (0 : ℝ) < x.k := by
    have : 0 < x.k := by omega
    exact_mod_cast this
  have hk'2 : (2 : ℝ) ≤ x.k' := by exact_mod_cast hk'
  set γ : ℝ := x.ν / (10 * x.k) with hγdef
  have hγ : 0 < γ := div_pos hν (by positivity)
  have e1 : (10 * (x.k' : ℝ) - 1) / (10 * x.k) * x.ν = (10 * (x.k' : ℝ) - 1) * γ := by
    rw [hγdef]; ring
  have e2 : (10 * ((x.k' : ℝ) - 1) + 1) / (10 * x.k) * x.ν = (10 * (x.k' : ℝ) - 9) * γ := by
    rw [hγdef]; ring
  have e3 : 3 * x.ν / (5 * x.k) = 6 * γ := by
    rw [hγdef]; field_simp; ring
  rw [e1] at hacc
  rw [e3]
  unfold TailBounds at htail
  rw [e2, ← hγdef] at htail
  -- binomial facts
  obtain ⟨n, hn⟩ : ∃ n, x.k' = n + 1 := ⟨x.k' - 1, by omega⟩
  have hn1 : x.k' - 1 = n := by omega
  have hrec : binomTail x.k' x.t' ε =
      (1 - ε) * binomTail n x.t' ε + ε * binomTail n ((x.t' : ℤ) - 1) ε := by
    rw [hn]; exact binom_rec _ _ _
  rw [hrec] at hacc
  rw [hn1] at htail
  set B1 := binomTail n (x.t' : ℤ) ε with hB1
  set B0 := binomTail n ((x.t' : ℤ) - 1) ε with hB0
  have hB1n : 0 ≤ B1 := (binom_bounds ε hε0 hε1 n x.t').1
  have hB10 : B1 ≤ B0 := (binom_bounds ε hε0 hε1 n x.t').2.2
  have hB01 : B0 ≤ 1 := (binom_bounds ε hε0 hε1 n _).2.1
  -- size of γ
  have hacc1 : x.B.acceptProb x.par x.lam ≤ 1 :=
    TightPQRepetition.Main.Dev.Prob.acceptProb_le_one _ hB _ _
  have hγ1 : γ ≤ 1 := by
    have h19 : 1 * γ ≤ (10 * (x.k' : ℝ) - 1) * γ :=
      mul_le_mul_of_nonneg_right (by linarith) hγ.le
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ε) hB1n
    have := mul_nonneg hε0 (le_trans hB1n hB10)
    linarith
  have hNγ : 2 * (x.lam : ℝ) ≤ γ * (x.N : ℝ) := by
    have h := Nat.le_ceil (20 * (x.k : ℝ) * x.lam / x.ν)
    have h' := mul_le_mul_of_nonneg_left h hγ.le
    have e : γ * (20 * (x.k : ℝ) * x.lam / x.ν) = 2 * x.lam := by
      rw [hγdef]; field_simp; ring
    rw [e] at h'
    exact h'
  have hpow : (1 - γ) ^ x.N < γ := pow_N_lt γ x.lam x.N hγ1 hlam hNγ
  -- coins
  set c := x.V.coins x.lam with hc
  have hcn : c ≤ x.par.coins x.lam := by
    have h : x.par.coins x.lam = x.k' * x.hat.coins x.lam := rfl
    have h' : c ≤ x.hat.coins x.lam := Nat.le_add_right _ _
    rw [h]
    exact le_trans h' (Nat.le_mul_of_pos_left _ (by omega))
  have h2c : (0 : ℝ) < 2 ^ c := by positivity
  have hQ : ∀ (q : Qubits c) (E : Bits → List (Bits × Bits) → Prop),
      (∀ r τ, E r τ → hatQueryCoins x.V x.lam r = toBits q) →
      (2 : ℝ) ^ c * x.B.eventProb x.par x.lam E ≤ 1 := by
    intro q E hEq
    have h1 := ev_mono x.B x.par x.lam E (fun r _ => r.take c = toBits q) hEq
    rw [ev_coins x.B hB x.par x.lam (fun r => r.take c = toBits q),
      avg_prefix c _ hcn] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h2c.le
    rwa [mul_inv_cancel₀ h2c.ne'] at h2
  -- the conditional probabilities
  let Y : Bits → List (Bits × Bits) → ℤ := fun r τ =>
    (x.hat.acceptCount x.lam (List.range x.k').tail r τ : ℤ)
  let Acc : Bits → List (Bits × Bits) → Prop := fun r τ => x.par.verdict x.lam r τ = true
  let p : Qubits c → ℝ := fun q => (2 : ℝ) ^ c * x.B.eventProb x.par x.lam
    (fun r τ => hatQueryCoins x.V x.lam r = toBits q ∧ Acc r τ)
  let a : Qubits c → ℝ := fun q => tailGiven x.E x.V x.B x.lam x.k' x.t' (toBits q) x.t'
  let b : Qubits c → ℝ := fun q =>
    tailGiven x.E x.V x.B x.lam x.k' x.t' (toBits q) ((x.t' : ℤ) - 1)
  let η : Qubits c → ℝ := fun q => x.hmSuccess (toBits q) x.N
  have haDef : ∀ q, a q = (2 : ℝ) ^ c * x.B.eventProb x.par x.lam
      (fun r τ => hatQueryCoins x.V x.lam r = toBits q ∧ (x.t' : ℤ) ≤ Y r τ) := fun _ => rfl
  have hbDef : ∀ q, b q = (2 : ℝ) ^ c * x.B.eventProb x.par x.lam
      (fun r τ => hatQueryCoins x.V x.lam r = toBits q ∧ (x.t' : ℤ) - 1 ≤ Y r τ) :=
    fun _ => rfl
  have hhit : ∀ q : Qubits c, x.hitProb (toBits q) = (2 : ℝ) ^ c * x.B.eventProb x.par x.lam
      (fun r τ => hatQueryCoins x.V x.lam r = toBits q ∧ Y r τ = (x.t' : ℤ) - 1) :=
    fun _ => rfl
  have hwin : ∀ q : Qubits c, x.winProb (toBits q) = (2 : ℝ) ^ c * x.B.eventProb x.par x.lam
      (fun r τ => hatQueryCoins x.V x.lam r = toBits q ∧ Y r τ = (x.t' : ℤ) - 1 ∧
        x.hat.coordVerdict x.lam 0 r τ = true) := fun _ => rfl
  have hAcc : ∀ r τ, Acc r τ ↔
      (x.t' : ℤ) ≤ Y r τ + (if x.hat.coordVerdict x.lam 0 r τ = true then 1 else 0) := by
    intro r τ
    have h1 : Acc r τ ↔ x.t' ≤ x.hat.acceptCount x.lam (List.range x.k') r τ := by
      show decide (x.t' ≤ x.hat.acceptCount x.lam (List.range x.k') r τ) = true ↔ _
      exact decide_eq_true_iff
    have h2 : List.range x.k' = 0 :: (List.range x.k').tail := by
      rw [hn, List.range_succ_eq_map]; rfl
    have h3 : x.hat.acceptCount x.lam (List.range x.k') r τ =
        x.hat.acceptCount x.lam (List.range x.k').tail r τ +
          (if x.hat.coordVerdict x.lam 0 r τ = true then 1 else 0) := by
      unfold Verifier.acceptCount
      conv_lhs => rw [h2]
      rw [List.countP_cons]
    rw [h1, h3]
    simp only [Y]
    split_ifs <;> omega
  have hp : ∀ q, p q = a q + x.winProb (toBits q) := by
    intro q
    rw [haDef, hwin, ← mul_add]
    show (2 : ℝ) ^ c * _ = _
    congr 1
    refine ev_add _ _ _ _ _ _ (fun r τ => ?_)
    unfold ind
    rw [hAcc]
    by_cases hq : hatQueryCoins x.V x.lam (toBits r) = toBits q
    · by_cases hv : x.hat.coordVerdict x.lam 0 (toBits r) τ = true
      · simp only [hq, hv, true_and, and_true, if_true]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · simp only [hq, hv, true_and, and_false, if_false, add_zero]
        simp
    · simp [hq]
  have hb : ∀ q, b q = a q + x.hitProb (toBits q) := by
    intro q
    rw [haDef, hbDef, hhit, ← mul_add]
    congr 1
    refine ev_add _ _ _ _ _ _ (fun r τ => ?_)
    unfold ind
    by_cases hq : hatQueryCoins x.V x.lam (toBits r) = toBits q
    · simp only [hq, true_and]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · simp [hq]
  have hw0 : ∀ q : Qubits c, 0 ≤ x.winProb (toBits q) := fun q => by
    rw [hwin]; exact mul_nonneg h2c.le (ev_nonneg _ _ _ _)
  have hwh : ∀ q : Qubits c, x.winProb (toBits q) ≤ x.hitProb (toBits q) := fun q => by
    rw [hwin, hhit]
    exact mul_le_mul_of_nonneg_left
      (ev_mono _ _ _ _ _ (fun r τ h => ⟨h.1, h.2.1⟩)) h2c.le
  have hh1 : ∀ q : Qubits c, x.hitProb (toBits q) ≤ 1 := fun q => by
    rw [hhit]; exact hQ q _ (fun r τ h => h.1)
  have hp1 : ∀ q, p q ≤ 1 := fun q => hQ q _ (fun r τ h => h.1)
  have hη : ∀ q, 0 ≤ η q ∧ η q ≤ 1 ∧
      x.winProb (toBits q) ≤ η q * x.hitProb (toBits q) + γ := by
    intro q
    simp only [η, hm_geom]
    exact hm_facts _ _ γ x.N (hw0 q) (hwh q) (hh1 q) hγ hpow
  let G : Qubits c → Prop := fun q =>
    a q ≤ B1 + (10 * (x.k' : ℝ) - 9) * γ ∧ b q ≤ B0 + (10 * (x.k' : ℝ) - 9) * γ
  have hpt : ∀ q, p q ≤ B1 + (B0 - B1) * η q + (10 * (x.k' : ℝ) - 8) * γ + (1 - ind (G q)) := by
    intro q
    obtain ⟨η0, η1, ηw⟩ := hη q
    by_cases hg : G q
    · have hi : ind (G q) = 1 := by unfold ind; rw [if_pos hg]
      have hh : x.hitProb (toBits q) = b q - a q := by rw [hb]; ring
      rw [hh] at ηw
      have m1 := mul_le_mul_of_nonneg_left hg.1 (by linarith : 0 ≤ 1 - η q)
      have m2 := mul_le_mul_of_nonneg_left hg.2 η0
      rw [hi, hp]
      linarith
    · have hi : ind (G q) = 0 := by unfold ind; rw [if_neg hg]
      have m1 := mul_nonneg (by linarith : 0 ≤ B0 - B1) η0
      have m2 := mul_nonneg (by linarith : 0 ≤ 10 * (x.k' : ℝ) - 8) hγ.le
      have := hp1 q
      rw [hi]
      linarith
  -- averaging
  have hsum : ∑ q : Qubits c, x.B.eventProb x.par x.lam
      (fun r τ => hatQueryCoins x.V x.lam r = toBits q ∧ Acc r τ) =
      x.B.acceptProb x.par x.lam := by
    refine ev_sum_le _ _ _ _ _ (fun r τ => ?_)
    exact sum_prefix c (toBits r) (by simpa [toBits] using hcn) _
  have hpsum : ((2 : ℝ) ^ c)⁻¹ * ∑ q, p q = x.B.acceptProb x.par x.lam := by
    simp only [p]
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ h2c.ne', one_mul, hsum]
  have hG : 1 - γ ≤ ((2 : ℝ) ^ c)⁻¹ * ∑ q : Qubits c, ind (G q) := by
    refine le_trans htail (le_of_eq ?_)
    unfold avgCoins ind
    congr 1
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [G, a, b]
    split_ifs <;> rfl
  have hhm : x.hmAccept = ((2 : ℝ) ^ c)⁻¹ * ∑ q, η q := rfl
  have hcard : ((2 : ℝ) ^ c)⁻¹ * ∑ _q : Qubits c, (1 : ℝ) = 1 := by
    simp [Qubits]
  have havg : ∀ K : ℝ, ((2 : ℝ) ^ c)⁻¹ * ∑ q : Qubits c,
      (B1 + (B0 - B1) * η q + K + (1 - ind (G q))) =
      B1 + (B0 - B1) * x.hmAccept + K + (1 - ((2 : ℝ) ^ c)⁻¹ * ∑ q : Qubits c, ind (G q)) := by
    intro K
    have hconst : ∀ z : ℝ, ((2 : ℝ) ^ c)⁻¹ * ∑ _q : Qubits c, z = z := fun z => by
      simp [Qubits]
    rw [hhm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, hconst]
    rw [← Finset.mul_sum, mul_left_comm]
  have hle : x.B.acceptProb x.par x.lam ≤
      B1 + (B0 - B1) * x.hmAccept + (10 * (x.k' : ℝ) - 8) * γ + γ := by
    rw [← hpsum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ => hpt q))
      (by positivity)) ?_
    rw [havg]
    linarith
  have key : 6 * γ ≤ (B0 - B1) * (x.hmAccept - ε) := by linarith
  have hpos : 0 ≤ x.hmAccept - ε := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ B0 - B1)
      (le_of_lt (not_le.1 hneg))
    linarith
  have := mul_le_mul_of_nonneg_right (by linarith : B0 - B1 ≤ 1) hpos
  linarith

end TightPQRepetition.Main

end

theorem solution : type_of% @TightPQRepetition.Main.chk_lemma_5_8 := @TightPQRepetition.Main.chk_lemma_5_8
