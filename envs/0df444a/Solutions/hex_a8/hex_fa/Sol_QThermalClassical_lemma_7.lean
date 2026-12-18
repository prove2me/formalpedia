-- Prove2me | solution 1 for QThermalClassical.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:50:07.792609+00:00
-- url     : https://prove2.me/submissions/dd6594e8-9def-44b6-93a0-d6400a5e28e9

import Mathlib
import Definitions.hex_ab.hex_1c.Def_QThermalClassical_PauliProductCone

set_option autoImplicit false

open QThermalClassical

namespace A19L7

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'; exact h (funext fun q => h' q (Finset.mem_univ q))

theorem tensorOp_sum_bool (N : Q → Bool → Matrix Bool Bool ℂ) :
    tensorOp (fun q => ∑ j, N q j) = ∑ x : Q → Bool, tensorOp (fun q => N q (x q)) := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.sum_apply]
  rw [Fintype.prod_sum]

theorem trace_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, tensorOp, Matrix.diag, Matrix.of_apply]
  rw [Fintype.prod_sum]

theorem trace_stabProj (a : Fin 3) (s : Bool) : (stabProj a s).trace = 1 := by
  fin_cases a <;> cases s <;>
    simp [stabProj, pauli1, Matrix.trace, QAlgorithms.pauliX,
      QAlgorithms.pauliY, QAlgorithms.pauliZ] <;> norm_num

theorem tensorOp_update_apply (M : Q → Matrix Bool Bool ℂ) (q : Q) (X : Matrix Bool Bool ℂ)
    (a b : Q → Bool) :
    tensorOp (Function.update M q X) a b =
      X (a q) (b q) * ∏ r ∈ Finset.univ.erase q, M r (a r) (b r) := by
  simp only [tensorOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

theorem tensorOp_update_add (M : Q → Matrix Bool Bool ℂ) (q : Q) (A B : Matrix Bool Bool ℂ) :
    tensorOp (Function.update M q (A + B)) =
      tensorOp (Function.update M q A) + tensorOp (Function.update M q B) := by
  ext a b
  simp only [Matrix.add_apply, tensorOp_update_apply]
  ring

theorem tensorOp_update_smul (M : Q → Matrix Bool Bool ℂ) (q : Q) (s : ℂ)
    (A : Matrix Bool Bool ℂ) :
    tensorOp (Function.update M q (s • A)) = s • tensorOp (Function.update M q A) := by
  ext a b
  simp only [Matrix.smul_apply, tensorOp_update_apply, smul_eq_mul]
  ring

theorem tensorOp_update_one (q : Q) :
    tensorOp (Function.update (fun _ : Q => (1 : Matrix Bool Bool ℂ)) q 1) = 1 := by
  rw [show Function.update (fun _ : Q => (1 : Matrix Bool Bool ℂ)) q 1 = fun _ => 1 from
    Function.update_eq_self q _]
  exact tensorOp_one

/-- `1 + s σ_q = tensorOp (… , 1 + s σ, …)` -/
theorem one_add_update (q : Q) (s : ℂ) (A : Matrix Bool Bool ℂ) :
    (1 : Op Q) + s • tensorOp (Function.update (fun _ => 1) q A) =
      tensorOp (Function.update (fun _ => 1) q (1 + s • A)) := by
  rw [tensorOp_update_add, tensorOp_update_smul, tensorOp_update_one]


/-! ### The cone of nonnegative combinations of product stabilizer states -/

/-- generator indexed by axes and signs -/
noncomputable def gen (g : (Q → Fin 3) × (Q → Bool)) : Op Q :=
  tensorOp (fun q => stabProj (g.1 q) (g.2 q))

def InCone (X : Op Q) : Prop :=
  ∃ w : (Q → Fin 3) × (Q → Bool) → ℝ, (∀ g, 0 ≤ w g) ∧ X = ∑ g, ((w g : ℝ) : ℂ) • gen g

theorem InCone.zero : InCone (0 : Op Q) := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem InCone.add {X Y : Op Q} (hX : InCone X) (hY : InCone Y) : InCone (X + Y) := by
  obtain ⟨w, hw, rfl⟩ := hX
  obtain ⟨v, hv, rfl⟩ := hY
  refine ⟨fun g => w g + v g, fun g => add_nonneg (hw g) (hv g), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  push_cast; rw [add_smul]

theorem InCone.smul {X : Op Q} (hX : InCone X) {t : ℝ} (ht : 0 ≤ t) : InCone ((t : ℂ) • X) := by
  obtain ⟨w, hw, rfl⟩ := hX
  refine ⟨fun g => t * w g, fun g => mul_nonneg ht (hw g), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  push_cast; rw [smul_smul]

theorem InCone.sum {ι : Type} (s : Finset ι) (X : ι → Op Q) (h : ∀ i ∈ s, InCone (X i)) :
    InCone (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InCone.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem InCone.gen (g : (Q → Fin 3) × (Q → Bool)) : InCone (gen g) := by
  classical
  refine ⟨fun g' => if g' = g then 1 else 0, fun g' => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

theorem InCone.toCone {X : Op Q} (h : InCone X) : PauliProductCone X := by
  obtain ⟨w, hw, rfl⟩ := h
  let e := Fintype.equivFin ((Q → Fin 3) × (Q → Bool))
  refine ⟨Fintype.card ((Q → Fin 3) × (Q → Bool)), fun i => w (e.symm i),
    fun i => (e.symm i).1, fun i => (e.symm i).2, fun i => hw _, ?_⟩
  rw [← e.symm.sum_comp]
  rfl

theorem trace_gen (g : (Q → Fin 3) × (Q → Bool)) : (A19L7.gen g).trace = 1 := by
  simp [A19L7.gen, trace_tensorOp, trace_stabProj]

/-! ### Products of single-qubit factors `1` and `1 ± σ` -/

def Good (M : Q → Matrix Bool Bool ℂ) : Prop :=
  ∀ q, M q = 1 ∨ ∃ a s, M q = (2 : ℂ) • stabProj a s

theorem one_eq_stab : (1 : Matrix Bool Bool ℂ) = stabProj 2 false + stabProj 2 true := by
  ext i j
  simp [stabProj, pauli1, QAlgorithms.pauliZ, Matrix.one_apply]
  cases i <;> cases j <;> simp <;> norm_num

theorem Good.inCone {M : Q → Matrix Bool Bool ℂ} (h : Good M) : InCone (tensorOp M) := by
  have h' : ∀ q, ∃ A : Bool → Fin 3, ∃ S : Bool → Bool, M q = ∑ j, stabProj (A j) (S j) := by
    intro q
    rcases h q with h1 | ⟨a, s, h2⟩
    · exact ⟨fun _ => 2, fun j => j, by rw [h1, one_eq_stab, Fintype.sum_bool]; abel⟩
    · exact ⟨fun _ => a, fun _ => s, by rw [h2, Fintype.sum_bool, two_smul]⟩
  choose A S hAS using h'
  rw [show M = fun q => ∑ j, stabProj (A q j) (S q j) from funext hAS, tensorOp_sum_bool]
  exact InCone.sum _ _ fun x _ => InCone.gen (fun q => A q (x q), fun q => S q (x q))


/-! ### Nonnegative combinations of good products, identity outside `U` -/

def InvU (U : Finset Q) (X : Op Q) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (M : ι → Q → Matrix Bool Bool ℂ),
    (∀ k, 0 ≤ w k) ∧ (∀ k, Good (M k)) ∧ (∀ k q, q ∉ U → M k q = 1) ∧
    X = ∑ k, ((w k : ℝ) : ℂ) • tensorOp (M k)

theorem InvU.inCone {U : Finset Q} {X : Op Q} (h : InvU U X) : InCone X := by
  obtain ⟨ι, _, w, M, hw, hM, -, rfl⟩ := h
  exact InCone.sum _ _ fun k _ => (hM k).inCone.smul (hw k)

theorem InvU.mono {U V : Finset Q} {X : Op Q} (hUV : U ⊆ V) (h : InvU U X) : InvU V X := by
  obtain ⟨ι, _, w, M, hw, hM, hU, rfl⟩ := h
  exact ⟨ι, inferInstance, w, M, hw, hM, fun k q hq => hU k q (fun h => hq (hUV h)), rfl⟩

theorem InvU.add {U : Finset Q} {X Y : Op Q} (hX : InvU U X) (hY : InvU U Y) :
    InvU U (X + Y) := by
  obtain ⟨ι, _, w, M, hw, hM, hU, rfl⟩ := hX
  obtain ⟨κ, _, v, N, hv, hN, hV, rfl⟩ := hY
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim w v, Sum.elim M N, ?_, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hw k
    · exact hv k
  · rintro (k | k)
    · exact hM k
    · exact hN k
  · rintro (k | k) q hq
    · exact hU k q hq
    · exact hV k q hq
  · rw [Fintype.sum_sum_type]; rfl

theorem InvU.smul {U : Finset Q} {X : Op Q} (hX : InvU U X) {t : ℝ} (ht : 0 ≤ t) :
    InvU U ((t : ℂ) • X) := by
  obtain ⟨ι, _, w, M, hw, hM, hU, rfl⟩ := hX
  refine ⟨ι, inferInstance, fun k => t * w k, M, fun k => mul_nonneg ht (hw k), hM, hU, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; rw [smul_smul]

theorem InvU.mul {U V : Finset Q} {X Y : Op Q} (hUV : Disjoint U V) (hX : InvU U X)
    (hY : InvU V Y) : InvU (U ∪ V) (X * Y) := by
  obtain ⟨ι, _, w, M, hw, hM, hU, rfl⟩ := hX
  obtain ⟨κ, _, v, N, hv, hN, hV, rfl⟩ := hY
  refine ⟨ι × κ, inferInstance, fun kl => w kl.1 * v kl.2, fun kl q => M kl.1 q * N kl.2 q,
    fun kl => mul_nonneg (hw _) (hv _), ?_, ?_, ?_⟩
  · intro kl q
    by_cases hq : q ∈ U
    · have : N kl.2 q = 1 := hV _ q (Finset.disjoint_left.mp hUV hq)
      simp only [this, mul_one]; exact hM _ q
    · have : M kl.1 q = 1 := hU _ q hq
      simp only [this, one_mul]; exact hN _ q
  · intro kl q hq
    rw [Finset.mem_union, not_or] at hq
    simp [hU _ q hq.1, hV _ q hq.2]
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, tensorOp_mul]; push_cast; rfl

theorem InvU.one : InvU (∅ : Finset Q) (1 : Op Q) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 1, fun _ => zero_le_one, ?_, ?_, ?_⟩
  · intro _ q; exact Or.inl rfl
  · intro _ _ _; rfl
  · simp [tensorOp_one]

theorem two_stab_eq (a : Fin 3) (neg : Bool) :
    (2 : ℂ) • stabProj a neg = 1 + (if neg then (-1 : ℂ) else 1) • pauli1 ⟨a.val + 1, by omega⟩ := by
  unfold stabProj; rw [smul_smul]; norm_num

theorem InvU.single (q : Q) (b : Fin 4) (hb : b ≠ 0) (neg : Bool) :
    InvU {q} (tensorOp (Function.update (fun _ => 1) q
      (1 + (if neg then (-1 : ℂ) else 1) • pauli1 b))) := by
  have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
  have e : (1 : Matrix Bool Bool ℂ) + (if neg then (-1 : ℂ) else 1) • pauli1 b =
      (2 : ℂ) • stabProj ⟨b.val - 1, by omega⟩ neg := by
    rw [two_stab_eq]
    congr 3
    ext; simp; omega
  rw [e]
  refine ⟨Unit, inferInstance, fun _ => 1,
    fun _ => Function.update (fun _ => 1) q ((2 : ℂ) • stabProj ⟨b.val - 1, by omega⟩ neg),
    fun _ => zero_le_one, ?_, ?_, ?_⟩
  · intro _ r
    by_cases hr : r = q
    · subst hr; right; exact ⟨_, _, Function.update_self _ _ _⟩
    · left; exact Function.update_of_ne hr _ _
  · intro _ r hr
    exact Function.update_of_ne (by simpa using hr) _ _
  · simp

theorem pauliOp_split (P : PauliWord Q) (q : Q) :
    pauliOp P = tensorOp (Function.update (fun _ => 1) q (pauli1 (P q))) *
      pauliOp (Function.update P q 0) := by
  unfold pauliOp
  rw [tensorOp_mul]
  congr 1
  funext r
  by_cases hr : r = q
  · subst hr; simp [pauli1]
  · simp [Function.update_of_ne hr]

theorem support_update (P : PauliWord Q) (q : Q) :
    pauliSupport (Function.update P q 0) = (pauliSupport P).erase q := by
  ext r
  by_cases hr : r = q
  · subst hr; simp [pauliSupport]
  · simp [pauliSupport, hr]

theorem ring_id (T X : Op Q) (c : ℂ) :
    (1 : Op Q) + c • (T * X) =
      ((1 / 2 : ℝ) : ℂ) • ((1 + T) * (1 + c • X) + (1 + (-1 : ℂ) • T) * (1 + (-c) • X)) := by
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  push_cast
  module

theorem one_add_pauli : ∀ (n : ℕ) (P : PauliWord Q), (pauliSupport P).card = n →
    ∀ c : ℝ, |c| ≤ 1 → InvU (pauliSupport P) (1 + ((c : ℝ) : ℂ) • pauliOp P) := by
  intro n
  induction n with
  | zero =>
    intro P hP c hc
    have hP0 : ∀ q, P q = 0 := by
      intro q; by_contra h
      have : q ∈ pauliSupport P := by simp [pauliSupport, h]
      rw [Finset.card_eq_zero.mp hP] at this; simp at this
    have h1 : pauliOp P = 1 := by
      unfold pauliOp
      rw [show (fun q => pauli1 (P q)) = fun _ => (1 : Matrix Bool Bool ℂ) from
        funext fun q => by simp [hP0 q, pauli1]]
      exact tensorOp_one
    rw [h1]
    have hc' : 0 ≤ 1 + c := by linarith [neg_abs_le c]
    have := (InvU.one (Q := Q)).smul hc'
    rw [show (1 : Op Q) + ((c : ℝ) : ℂ) • 1 = ((1 + c : ℝ) : ℂ) • 1 by push_cast; rw [add_smul, one_smul]]
    exact this.mono (Finset.empty_subset _)
  | succ n ih =>
    intro P hP c hc
    obtain ⟨q, hq⟩ : (pauliSupport P).Nonempty := by
      rw [← Finset.card_pos, hP]; exact Nat.succ_pos n
    have hPq : P q ≠ 0 := by simpa [pauliSupport] using hq
    set P' := Function.update P q 0 with hP'
    have hsupp : pauliSupport P' = (pauliSupport P).erase q := support_update P q
    have hcard : (pauliSupport P').card = n := by
      rw [hsupp, Finset.card_erase_of_mem hq, hP]; rfl
    have hdisj : Disjoint ({q} : Finset Q) (pauliSupport P') := by
      rw [hsupp]; simp
    set T := tensorOp (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) q (pauli1 (P q)))
    have hplus : InvU {q} (1 + T) := by
      have := InvU.single q (P q) hPq false
      rw [← one_add_update] at this
      simpa [T] using this
    have hminus : InvU {q} (1 + (-1 : ℂ) • T) := by
      have := InvU.single q (P q) hPq true
      rw [← one_add_update] at this
      simpa [T] using this
    have h1 := ih P' hcard c hc
    have h2 := ih P' hcard (-c) (by rwa [abs_neg])
    have hsub : {q} ∪ pauliSupport P' ⊆ pauliSupport P := by
      rw [hsupp]; intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · rw [Finset.mem_singleton.mp h]; exact hq
      · exact Finset.mem_of_mem_erase h
    rw [pauliOp_split P q, ring_id]
    refine InvU.mono hsub (InvU.smul (InvU.add (InvU.mul hdisj hplus h1) ?_) (by norm_num))
    have := InvU.mul hdisj hminus h2
    simpa using this

theorem mem_foldr (l : List (ℝ × PauliWord Q)) (q : Q) :
    q ∈ l.foldr (fun f U => pauliSupport f.2 ∪ U) ∅ ↔ ∃ g ∈ l, q ∈ pauliSupport g.2 := by
  induction l with
  | nil => simp
  | cons f l ih => simp [List.foldr_cons, ih]

theorem prod_inv (l : List (ℝ × PauliWord Q)) (hc : ∀ f ∈ l, |f.1| ≤ 1)
    (hd : l.Pairwise fun f g => Disjoint (pauliSupport f.2) (pauliSupport g.2)) :
    InvU (l.foldr (fun f U => pauliSupport f.2 ∪ U) ∅)
      ((l.map fun f => (1 : Op Q) + ((f.1 : ℝ) : ℂ) • pauliOp f.2).prod) := by
  induction l with
  | nil => simpa using InvU.one
  | cons f l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.map_cons, List.prod_cons, List.foldr_cons]
    have hdisj : Disjoint (pauliSupport f.2) (l.foldr (fun f U => pauliSupport f.2 ∪ U) ∅) := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨g, hg, hqg⟩ := (mem_foldr l q).mp hq'
      exact Finset.disjoint_left.mp (hd.1 g hg) hq hqg
    exact InvU.mul hdisj
      (one_add_pauli _ f.2 rfl f.1 (hc f (List.mem_cons_self)))
      (ih (fun g hg => hc g (List.mem_cons_of_mem f hg)) hd.2)

end A19L7

open A19L7 in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {ι : Type} (p : ι → ℝ)
    (fac : ι → List (ℝ × PauliWord Q)) (ρ : Op Q)
    (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ i, ∀ f ∈ fac i, |f.1| ≤ 1)
    (hdisj : ∀ i, (fac i).Pairwise fun f g => Disjoint (pauliSupport f.2) (pauliSupport g.2))
    (hρ : HasSum (fun i => ((p i : ℝ) : ℂ) •
      ((fac i).map fun f => (1 : Op Q) + ((f.1 : ℝ) : ℂ) • pauliOp f.2).prod) ρ) :
    PauliProductCone ρ := by
  set T : ι → Op Q := fun i => ((p i : ℝ) : ℂ) •
      ((fac i).map fun f => (1 : Op Q) + ((f.1 : ℝ) : ℂ) • pauliOp f.2).prod with hTdef
  have hT : ∀ i, InCone (T i) := fun i =>
    ((prod_inv (fac i) (hc i) (hdisj i)).smul (hp i)).inCone
  choose W hW hWe using hT
  let τ : Op Q →+ ℝ := Complex.reAddGroupHom.comp (Matrix.traceAddMonoidHom (Q → Bool) ℂ)
  have hτc : Continuous τ :=
    Complex.continuous_re.comp (continuous_id.matrix_trace)
  have hτT : ∀ i, τ (T i) = ∑ g, W i g := by
    intro i
    rw [hWe i, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    show ((Matrix.trace (((W i g : ℝ) : ℂ) • A19L7.gen g))).re = W i g
    rw [Matrix.trace_smul, trace_gen]; simp
  have hsumτ : Summable (fun i => τ (T i)) := (hρ.map τ hτc).summable
  have hle : ∀ i g, W i g ≤ τ (T i) := by
    intro i g
    rw [hτT]
    exact Finset.single_le_sum (fun g _ => hW i g) (Finset.mem_univ g)
  have hsumW : ∀ g, Summable (fun i => W i g) := fun g =>
    Summable.of_nonneg_of_le (fun i => hW i g) (fun i => hle i g) hsumτ
  have hHas : HasSum (fun i => ∑ g, ((W i g : ℝ) : ℂ) • A19L7.gen g)
      (∑ g, ((∑' i, W i g : ℝ) : ℂ) • A19L7.gen g) := by
    apply hasSum_sum
    intro g _
    have h1 : HasSum (fun i => ((W i g : ℝ) : ℂ)) ((∑' i, W i g : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.mpr (hsumW g).hasSum
    exact h1.smul_const (A19L7.gen g)
  have heq : ρ = ∑ g, ((∑' i, W i g : ℝ) : ℂ) • A19L7.gen g := by
    have h2 : HasSum (fun i => ∑ g, ((W i g : ℝ) : ℂ) • A19L7.gen g) ρ := by
      convert hρ using 1
      funext i
      exact (hWe i).symm
    exact h2.unique hHas
  exact InCone.toCone ⟨fun g => ∑' i, W i g, fun g => tsum_nonneg (fun i => hW i g), heq⟩
