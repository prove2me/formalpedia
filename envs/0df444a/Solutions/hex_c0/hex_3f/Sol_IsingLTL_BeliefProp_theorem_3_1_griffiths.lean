-- Prove2me | solution 1 for IsingLTL.BeliefProp.theorem_3_1_griffiths
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:20:07.158926+00:00
-- url     : https://prove2.me/submissions/7d951408-1062-4411-9698-fc6c08fd7cbc

import Definitions.hex_16.hex_86.Def_IsingLTL_BeliefProp_IsingModel

open scoped BigOperators
open Filter IsingLTL.BeliefProp

-- The two-replica argument is adapted from Sol_IsingLTL_FreeEntropy_theorem_3_1_griffiths.
namespace BeliefPropGriffiths

variable {V : Type*}

private abbrev Replica (V : Type*) := V → Bool × Bool

private def plusSpin (p : Bool × Bool) : ℝ := spin p.1 + spin p.2
private def minusSpin (p : Bool × Bool) : ℝ := spin p.1 - spin p.2

private def moment [Fintype V] (a b : V → ℕ) (z : Replica V) : ℝ :=
  ∏ i, plusSpin (z i) ^ a i * minusSpin (z i) ^ b i

private theorem two_pow_add_neg_pow_nonneg (n : ℕ) : 0 ≤ (2 : ℝ) ^ n + (-2 : ℝ) ^ n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_pow]
    positivity
  · rw [ho.neg_pow, add_neg_cancel]

private theorem local_moment_nonneg (a b : ℕ) :
    0 ≤ ∑ p : Bool × Bool, plusSpin p ^ a * minusSpin p ^ b := by
  have hexpand : (∑ p : Bool × Bool, plusSpin p ^ a * minusSpin p ^ b) =
      ((2 : ℝ) ^ a + (-2 : ℝ) ^ a) * 0 ^ b + 0 ^ a * ((2 : ℝ) ^ b + (-2 : ℝ) ^ b) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    change (((1 : ℝ) + 1) ^ a * (1 - 1) ^ b + (1 + -1) ^ a * (1 - -1) ^ b) +
      (((-1 : ℝ) + 1) ^ a * (-1 - 1) ^ b + (-1 + -1) ^ a * (-1 - -1) ^ b) = _
    norm_num
    ring
  rw [hexpand]
  exact add_nonneg (mul_nonneg (two_pow_add_neg_pow_nonneg a) (by positivity))
    (mul_nonneg (by positivity) (two_pow_add_neg_pow_nonneg b))

section Cone

variable [Fintype V] [DecidableEq V]

private def NonnegMoments (f : Replica V → ℝ) : Prop :=
  ∀ a b : V → ℕ, 0 ≤ ∑ z, f z * moment a b z

/-- A multiplier preserves nonnegativity of all mixed moments of the doubled spins. -/
private def Multiplier (f : Replica V → ℝ) : Prop :=
  ∀ g : Replica V → ℝ, NonnegMoments g → NonnegMoments (fun z => f z * g z)

private theorem moments_one : NonnegMoments (fun _ : Replica V => 1) := by
  classical
  intro a b
  simp only [one_mul, moment]
  rw [← Fintype.prod_sum (fun i (p : Bool × Bool) => plusSpin p ^ a i * minusSpin p ^ b i)]
  exact Finset.prod_nonneg fun i _ => local_moment_nonneg (a i) (b i)

private theorem multiplier_const (c : ℝ) (hc : 0 ≤ c) :
    Multiplier (fun _ : Replica V => c) := by
  intro g hg a b
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg hc (hg a b)

private theorem multiplier_add {f g : Replica V → ℝ} (hf : Multiplier f) (hg : Multiplier g) :
    Multiplier (fun z => f z + g z) := by
  intro h hh a b
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hf h hh a b) (hg h hh a b)

private theorem multiplier_mul {f g : Replica V → ℝ} (hf : Multiplier f) (hg : Multiplier g) :
    Multiplier (fun z => f z * g z) := by
  intro h hh a b
  simpa only [mul_assoc] using hf (fun z => g z * h z) (hg h hh) a b

private theorem multiplier_scale {f : Replica V → ℝ} (hf : Multiplier f) {c : ℝ}
    (hc : 0 ≤ c) : Multiplier (fun z => c * f z) :=
  multiplier_mul (multiplier_const c hc) hf

private theorem multiplier_sum {I : Type*} {s : Finset I} {f : I → Replica V → ℝ}
    (hf : ∀ i ∈ s, Multiplier (f i)) : Multiplier (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using multiplier_const (V := V) 0 le_rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact multiplier_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem multiplier_pow {f : Replica V → ℝ} (hf : Multiplier f) (n : ℕ) :
    Multiplier (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using multiplier_const (V := V) 1 zero_le_one
  | succ n ih => simpa only [pow_succ] using multiplier_mul ih hf

private theorem multiplier_exp {f : Replica V → ℝ} (hf : Multiplier f) :
    Multiplier (fun z => Real.exp (f z)) := by
  intro g hg a b
  have hterm (z : Replica V) :
      Tendsto (fun n => (∑ k ∈ Finset.range n, f z ^ k / (k.factorial : ℝ)) * g z * moment a b z)
        atTop (nhds (Real.exp (f z) * g z * moment a b z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (f z)).tendsto_sum_nat.mul_const _ |>.mul_const _
  refine ge_of_tendsto (tendsto_finsetSum Finset.univ fun z _ => hterm z) ?_
  exact Eventually.of_forall fun n =>
    multiplier_sum (s := Finset.range n) (f := fun k z => f z ^ k / (k.factorial : ℝ))
      (fun k _ => by
        simpa only [div_eq_mul_inv, mul_comm] using
          multiplier_scale (multiplier_pow hf k) (c := (k.factorial : ℝ)⁻¹) (by positivity))
      g hg a b

private theorem multiplier_trace {f : Replica V → ℝ} (hf : Multiplier f) : 0 ≤ ∑ z, f z := by
  simpa [moment] using hf (fun _ => 1) moments_one (fun _ => 0) (fun _ => 0)

private theorem moment_update_plus (a b : V → ℕ) (i : V) (z : Replica V) :
    moment (Function.update a i (a i + 1)) b z = plusSpin (z i) * moment a b z := by
  let f : V → ℝ := fun j => plusSpin (z j) ^ a j * minusSpin (z j) ^ b j
  calc
    _ = ∏ j, Function.update f i (plusSpin (z i) * f i) j := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, f, pow_succ]
        ring
      · simp [h, f]
    _ = _ := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ i), mul_assoc,
        Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ f (Finset.mem_univ i)]
      rfl

private theorem moment_update_minus (a b : V → ℕ) (i : V) (z : Replica V) :
    moment a (Function.update b i (b i + 1)) z = minusSpin (z i) * moment a b z := by
  let f : V → ℝ := fun j => plusSpin (z j) ^ a j * minusSpin (z j) ^ b j
  calc
    _ = ∏ j, Function.update f i (minusSpin (z i) * f i) j := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [Function.update_self, f, pow_succ]
        ring
      · simp [h, f]
    _ = _ := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ i), mul_assoc,
        Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ f (Finset.mem_univ i)]
      rfl

private theorem multiplier_plusSpin (i : V) : Multiplier (fun z : Replica V => plusSpin (z i)) := by
  classical
  intro g hg a b
  refine (hg (Function.update a i (a i + 1)) b).trans_eq ?_
  apply Finset.sum_congr rfl
  intro z _
  rw [moment_update_plus]
  change g z * (plusSpin (z i) * moment a b z) = (plusSpin (z i) * g z) * moment a b z
  ac_rfl

private theorem multiplier_minusSpin (i : V) : Multiplier (fun z : Replica V => minusSpin (z i)) := by
  classical
  intro g hg a b
  refine (hg a (Function.update b i (b i + 1))).trans_eq ?_
  apply Finset.sum_congr rfl
  intro z _
  rw [moment_update_minus]
  change g z * (minusSpin (z i) * moment a b z) = (minusSpin (z i) * g z) * moment a b z
  ac_rfl

end Cone

private def spinProduct (U : Finset V) (x : V → Bool) : ℝ := ∏ i ∈ U, spin (x i)

private abbrev first (z : Replica V) : V → Bool := fun i => (z i).1
private abbrev second (z : Replica V) : V → Bool := fun i => (z i).2

private theorem spinProduct_insert [DecidableEq V] {U : Finset V} {i : V} (hi : i ∉ U)
    (x : V → Bool) : spinProduct (insert i U) x = spin (x i) * spinProduct U x :=
  Finset.prod_insert hi

section Comparison

variable [Fintype V] [DecidableEq V]

/-- The sum and difference of the two replicas of a spin product are both multipliers. -/
private theorem multiplier_spinProduct (U : Finset V) :
    Multiplier (fun z => spinProduct U (first z) + spinProduct U (second z)) ∧
    Multiplier (fun z => spinProduct U (first z) - spinProduct U (second z)) := by
  induction U using Finset.induction_on with
  | empty =>
    simpa [spinProduct, one_add_one_eq_two] using
      And.intro (multiplier_const (V := V) 2 (by norm_num)) (multiplier_const (V := V) 0 le_rfl)
  | insert i U hi ih =>
    have hp := multiplier_plusSpin i
    have hm := multiplier_minusSpin i
    have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
    constructor
    · convert multiplier_scale
        (multiplier_add (multiplier_mul hp ih.1) (multiplier_mul hm ih.2)) hhalf using 1
      funext z
      simp only [spinProduct_insert hi, plusSpin, minusSpin]
      ring
    · convert multiplier_scale
        (multiplier_add (multiplier_mul hp ih.2) (multiplier_mul hm ih.1)) hhalf using 1
      funext z
      simp only [spinProduct_insert hi, plusSpin, minusSpin]
      ring

variable {I : Type*} [Fintype I]

private def energy (T : I → Finset V) (a : I → ℝ) (x : V → Bool) : ℝ :=
  ∑ i, a i * spinProduct (T i) x

/-- In the doubled energy, the coefficients of the replica sums and differences are
respectively half the sum and half the difference of the two coupling vectors. -/
private theorem multiplier_energy (T : I → Finset V) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    Multiplier (fun z => energy T b (first z) + energy T a (second z)) := by
  have hlocal (i : I) : Multiplier (fun z =>
      b i * spinProduct (T i) (first z) + a i * spinProduct (T i) (second z)) := by
    have h := multiplier_spinProduct (T i)
    have hsum : 0 ≤ (b i + a i) / 2 := by linarith [ha i, hab i]
    have hdiff : 0 ≤ (b i - a i) / 2 := by linarith [hab i]
    convert multiplier_add (multiplier_scale h.1 hsum) (multiplier_scale h.2 hdiff) using 1
    funext z
    ring
  simpa only [energy, Finset.sum_add_distrib] using
    multiplier_sum (s := Finset.univ) (fun i _ => hlocal i)

private theorem sum_replica_product (f g : (V → Bool) → ℝ) :
    (∑ z : Replica V, f (first z) * g (second z)) = (∑ x, f x) * (∑ y, g y) := by
  calc
    _ = ∑ p : (V → Bool) × (V → Bool), f p.1 * g p.2 :=
      Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => Bool) (fun _ => Bool))
        (fun z => f (first z) * g (second z)) (fun p => f p.1 * g p.2) (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]

private theorem weight_sum_pos (E : (V → Bool) → ℝ) : 0 < ∑ x, Real.exp (E x) :=
  Finset.sum_pos (fun x _ => Real.exp_pos (E x)) ⟨fun _ => true, Finset.mem_univ _⟩

private noncomputable def mean (E : (V → Bool) → ℝ) (U : Finset V) : ℝ :=
  (∑ x, spinProduct U x * Real.exp (E x)) / (∑ x, Real.exp (E x))

private theorem mean_le (T : I → Finset V) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (U : Finset V) :
    mean (energy T a) U ≤ mean (energy T b) U := by
  let w := fun x => Real.exp (energy T a x)
  let w' := fun x => Real.exp (energy T b x)
  have h := multiplier_trace (multiplier_mul (multiplier_spinProduct U).2
    (multiplier_exp (multiplier_energy T a b ha hab)))
  have hsum : 0 ≤ ∑ z : Replica V,
      ((spinProduct U (first z) * w' (first z)) * w (second z) -
        w' (first z) * (spinProduct U (second z) * w (second z))) := by
    refine h.trans_eq ?_
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [w, w']
    rw [Real.exp_add]
    ring
  rw [Finset.sum_sub_distrib,
    sum_replica_product (fun x => spinProduct U x * w' x) w,
    sum_replica_product w' (fun x => spinProduct U x * w x)] at hsum
  refine (div_le_div_iff₀ (weight_sum_pos (energy T a)) (weight_sum_pos (energy T b))).2 ?_
  exact (mul_comm _ _).le.trans (sub_nonneg.mp hsum)

private theorem mean_zero_nonneg (U : Finset V) : 0 ≤ mean (fun _ : V → Bool => 0) U := by
  apply div_nonneg _ (weight_sum_pos _).le
  simp only [Real.exp_zero, mul_one]
  have hrepr (x : V → Bool) : spinProduct U x = ∏ i, if i ∈ U then spin (x i) else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  simp only [hrepr]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ U then spin b else 1)]
  apply Finset.prod_nonneg
  intro i _
  by_cases h : i ∈ U <;> simp [h, spin]

end Comparison

section Graph

variable [Fintype V] [DecidableEq V]

private abbrev Vertex (V : Type*) [Fintype V] := {v : V // v ∈ (Finset.univ : Finset V)}

private def vertexEmbedding : V ↪ Vertex V :=
  ⟨fun v => ⟨v, Finset.mem_univ v⟩, fun _ _ h => congrArg Subtype.val h⟩

private def interaction : Vertex V ⊕ (Vertex V × Vertex V) → Finset (Vertex V)
  | .inl u => {u}
  | .inr (u, v) => {u, v}

private noncomputable def coupling (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (B : V → ℝ) :
    Vertex V ⊕ (Vertex V × Vertex V) → ℝ
  | .inl u => B u.1
  | .inr (u, v) => if G.Adj u.1 v.1 then β / 2 else 0

omit [DecidableEq V] in
private theorem coupling_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (B : V → ℝ)
    (hβ : 0 ≤ β) (hB : ∀ i, 0 ≤ B i) (k : Vertex V ⊕ (Vertex V × Vertex V)) :
    0 ≤ coupling G β B k := by
  rcases k with u | ⟨u, v⟩
  · exact hB u.1
  · dsimp only [coupling]
    split_ifs <;> positivity

omit [DecidableEq V] in
private theorem coupling_le (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (β β' : ℝ) (B B' : V → ℝ) (hβ : 0 ≤ β) (hGG' : G ≤ G') (hββ' : β ≤ β')
    (hBB' : ∀ i, B i ≤ B' i) (k : Vertex V ⊕ (Vertex V × Vertex V)) :
    coupling G β B k ≤ coupling G' β' B' k := by
  rcases k with u | ⟨u, v⟩
  · exact hBB' u.1
  · dsimp only [coupling]
    by_cases h : G.Adj u.1 v.1
    · rw [if_pos h, if_pos (hGG' h)]
      linarith
    · rw [if_neg h]
      have hβ' : 0 ≤ β' := hβ.trans hββ'
      split_ifs <;> positivity

private theorem weight_eq (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (B : V → ℝ)
    (x : Vertex V → Bool) :
    isingWeight G β B ∅ Finset.univ x = Real.exp (energy interaction (coupling G β B) x) := by
  have hedge (u v : Vertex V) :
      coupling G β B (.inr (u, v)) * spinProduct (interaction (.inr (u, v))) x =
        (β / 2) * (if G.Adj u.1 v.1 then spin (x u) * spin (x v) else 0) := by
    by_cases huv : G.Adj u.1 v.1
    · have hne : u ≠ v := fun h => huv.ne (congrArg Subtype.val h)
      simp [coupling, interaction, spinProduct, huv, hne]
    · simp [coupling, huv]
  simp only [isingWeight, Finset.notMem_empty, false_implies, implies_true, if_true]
  congr 1
  rw [energy, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hedge, ← Finset.mul_sum]
  simp only [coupling, interaction, spinProduct, Finset.prod_singleton]
  ring

private theorem pairing_eq_mean (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (B : V → ℝ)
    (U : Finset V) :
    IsingLTL.FreeEntropy.pairing (isingOn G β B ∅ Finset.univ) (fun x => ∏ i ∈ U, spinOf Finset.univ x i) =
      mean (energy interaction (coupling G β B)) (U.map vertexEmbedding) := by
  have hspin (x : Vertex V → Bool) :
      (∏ i ∈ U, spinOf Finset.univ x i) = spinProduct (U.map vertexEmbedding) x := by
    simp only [spinProduct, Finset.prod_map, spinOf, dif_pos (Finset.mem_univ _)]
    rfl
  simp only [IsingLTL.FreeEntropy.pairing, isingOn, hspin, weight_eq, mean, ← mul_div_assoc,
    Finset.sum_div]

end Graph

end BeliefPropGriffiths

open BeliefPropGriffiths in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (β β' : ℝ) (B B' : V → ℝ) (hβ : 0 ≤ β) (hGG' : G ≤ G') (hββ' : β ≤ β')
    (hB : ∀ i, 0 ≤ B i) (hBB' : ∀ i, B i ≤ B' i) (U : Finset V) :
    0 ≤ IsingLTL.FreeEntropy.pairing (isingOn G β B ∅ Finset.univ) (fun x => ∏ i ∈ U, spinOf Finset.univ x i) ∧
      IsingLTL.FreeEntropy.pairing (isingOn G β B ∅ Finset.univ) (fun x => ∏ i ∈ U, spinOf Finset.univ x i) ≤
        IsingLTL.FreeEntropy.pairing (isingOn G' β' B' ∅ Finset.univ) (fun x => ∏ i ∈ U, spinOf Finset.univ x i) := by
  simp only [pairing_eq_mean]
  have ha := coupling_nonneg G β B hβ hB
  constructor
  · have h := mean_le interaction (fun _ => 0) (coupling G β B) (fun _ => le_rfl) ha
        (U.map vertexEmbedding)
    have hzero : energy (V := Vertex V) interaction (fun _ => 0) = fun _ => 0 := by
      funext x
      simp [energy]
    rw [hzero] at h
    exact (mean_zero_nonneg _).trans h
  · exact mean_le interaction (coupling G β B) (coupling G' β' B') ha
      (coupling_le G G' β β' B B' hβ hGG' hββ' hBB') _
