-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.Zspec_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:36:55.230818+00:00
-- url     : https://prove2.me/submissions/a1f1f779-52aa-49e9-b805-066c8ad005f5

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}

def sig (hD : InRange k n D) (r : Fin (D 0)) : Fin n :=
  ⟨D (1 + r), site_lt hD r (lt_of_lt_of_le r.2 (s_le hD))⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma sig_inj (hD : InRange k n D) (hv : validD k D) : Function.Injective (sig hD) := by
  intro r r' h
  have := congrArg Fin.val h
  exact Fin.ext (site_inj hv (s_le hD) r.2 r'.2 this)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
def sigE (hD : InRange k n D) (hv : validD k D) : Fin (D 0) ↪ Fin n := ⟨sig hD, sig_inj hD hv⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma supp_eq (hD : InRange k n D) (hv : validD k D) :
    pairSupport (pairOf n k D) = Finset.univ.map (sigE hD hv) := by
  have hs := s_le hD
  ext i
  rw [mem_pairSupport]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  by_cases hex : ∃ r < D 0, D (1 + r) = i
  · obtain ⟨r, hr, he⟩ := hex
    have h := pairOf_site hD hv r hr i he.symm
    rw [h.1, h.2]
    refine ⟨fun _ => ⟨⟨r, hr⟩, Fin.ext he⟩, fun _ => ?_⟩
    have hnz := ((hv r (by omega)).2 hr).1
    by_contra hc
    push Not at hc
    apply hnz
    have a := congrArg Fin.val hc.1
    have b := congrArg Fin.val hc.2
    rw [L1_val hD r (by omega)] at a
    rw [L2_val hD r (by omega)] at b
    exact ⟨a, b⟩
  · push Not at hex
    have h := pairOf_off (k := k) i hex
    rw [h.1, h.2]
    simp only [ne_eq, not_true_eq_false, or_self, false_iff, not_exists]
    intro r hr
    exact hex r r.2 (congrArg Fin.val hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem card_pairOf (hD : InRange k n D) (hv : validD k D) :
    (pairSupport (pairOf n k D)).card = D 0 := by
  rw [supp_eq hD hv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_unfold (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty) :
    urs E S = E S - ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [urs, dif_pos hS]
  congr 1
  exact Finset.sum_attach _ (fun V => urs E V * E (S \ V))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
lemma digit_sum (b : ℕ) (hb : 0 < b) : ∀ (m c : ℕ), c < b ^ m →
    ∑ r ∈ Finset.range m, (c / b ^ r % b) * b ^ r = c
  | 0, c, h => by simp at h; simp [h]
  | m + 1, c, h => by
    rw [Finset.sum_range_succ']
    have hc : c / b < b ^ m := by
      rw [Nat.div_lt_iff_lt_mul hb]; rw [pow_succ] at h; exact h
    have ih := digit_sum b hb m (c / b) hc
    have e : ∀ r ∈ Finset.range m, (c / b ^ (r + 1) % b) * b ^ (r + 1) = b * ((c / b / b ^ r % b) * b ^ r) := by
      intro r _
      rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ']; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih]
    simp only [pow_zero, Nat.div_one, mul_one]
    exact Nat.div_add_mod c b
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
lemma digit_lt (b : ℕ) (hb : 0 < b) (d : ℕ → ℕ) (hd : ∀ r, d r < b) :
    ∀ m : ℕ, ∑ r ∈ Finset.range m, d r * b ^ r < b ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ', pow_succ']
    have ih := digit_lt b hb (fun r => d (r + 1)) (fun r => hd _) m
    have e : ∑ r ∈ Finset.range m, d (r + 1) * b ^ (r + 1) = b * ∑ r ∈ Finset.range m, d (r + 1) * b ^ r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; rw [pow_succ']; ring
    rw [e]
    have h0 := hd 0
    simp only [pow_zero, mul_one]
    nlinarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
lemma digit_get (b : ℕ) (hb : 0 < b) : ∀ (m : ℕ) (d : ℕ → ℕ), (∀ r, d r < b) → ∀ j : ℕ,
    (∑ r ∈ Finset.range m, d r * b ^ r) / b ^ j % b = if j < m then d j else 0
  | 0, d, _, j => by simp
  | m + 1, d, hd, j => by
    rw [Finset.sum_range_succ']
    have e : ∑ r ∈ Finset.range m, d (r + 1) * b ^ (r + 1) = b * ∑ r ∈ Finset.range m, d (r + 1) * b ^ r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; rw [pow_succ']; ring
    rw [e]
    simp only [pow_zero, mul_one]
    have h0 := hd 0
    rcases j with _ | j
    · simp only [pow_zero, Nat.div_one, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, if_true]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · have hdiv : (b * ∑ r ∈ Finset.range m, d (r + 1) * b ^ r + d 0) / b =
          ∑ r ∈ Finset.range m, d (r + 1) * b ^ r := by
        rw [add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv,
        digit_get b hb m (fun r => d (r + 1)) (fun r => hd _) j]
      simp only [Nat.add_lt_add_iff_right]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_mem {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} : r ∈ keepL D keep ↔ r < D 0 ∧ keep r = true := by
  simp [keepL]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL
  exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_pw (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get_lt (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (h : r < (keepL D keep).length) :
    (keepL D keep)[r] < D 0 :=
  (keepL_mem.1 (List.getElem_mem h)).1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get_keep (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (h : r < (keepL D keep).length) :
    keep ((keepL D keep)[r]) = true :=
  (keepL_mem.1 (List.getElem_mem h)).2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get_mono (D : ℕ → ℕ) (keep : ℕ → Bool) {r r' : ℕ} (hr : r < r')
    (h : r' < (keepL D keep).length) : (keepL D keep)[r] < (keepL D keep)[r'] :=
  List.pairwise_iff_getElem.1 (keepL_pw D keep) r r' (by omega) h hr
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if h : r < (keepL D keep).length then D (1 + (keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega)]
  have e : 1 + r - 1 = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if h : r < (keepL D keep).length then f1 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + k + r - 1 - k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if h : r < (keepL D keep).length then f2 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + 2 * k + r - 1 - 2 * k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_zero' : rad k n 0 = k + 1 := by simp [rad]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_site' (r : ℕ) (hr : r < k) : rad k n (1 + r) = n := by
  unfold rad; rw [if_neg (by omega), if_pos (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_l1' (r : ℕ) (hr : r < k) : rad k n (1 + k + r) = 4 := by
  unfold rad; rw [if_neg (by omega), if_neg (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_l2' (r : ℕ) (hr : r < k) : rad k n (1 + 2 * k + r) = 4 := by
  unfold rad; rw [if_neg (by omega), if_neg (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem compD_ok (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) (keep : ℕ → Bool)
    (f1 f2 : ℕ → ℕ) (hf1 : ∀ r < D 0, f1 r < 4) (hf2 : ∀ r < D 0, f2 r < 4)
    (hnz : ∀ r < D 0, keep r = true → ¬ (f1 r = 0 ∧ f2 r = 0)) :
    InRange k n (compD k D keep f1 f2) ∧ validD k (compD k D keep f1 f2) := by
  have hs := s_le hD
  have hlen := keepL_len_le D keep
  constructor
  · intro i hi
    rcases pos_cases (k := k) i hi with h | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · subst h; rw [compD_zero, rad_zero']; omega
    · rw [compD_site D keep f1 f2 r hr, rad_site' r hr]
      split_ifs with h
      · exact site_lt hD _ (by have := keepL_get_lt D keep r h; omega)
      · omega
    · rw [compD_l1 D keep f1 f2 r hr, rad_l1' r hr]
      split_ifs with h
      · exact hf1 _ (keepL_get_lt D keep r h)
      · omega
    · rw [compD_l2 D keep f1 f2 r hr, rad_l2' r hr]
      split_ifs with h
      · exact hf2 _ (keepL_get_lt D keep r h)
      · omega
  · intro r hr
    rw [compD_zero]
    refine ⟨fun h => ?_, fun h => ⟨?_, fun h1 => ?_⟩⟩
    · rw [compD_site D keep f1 f2 r hr, compD_l1 D keep f1 f2 r hr, compD_l2 D keep f1 f2 r hr]
      simp only [dif_neg (show ¬ r < (keepL D keep).length by omega), and_self]
    · rw [compD_l1 D keep f1 f2 r hr, compD_l2 D keep f1 f2 r hr, dif_pos h, dif_pos h]
      exact hnz _ (keepL_get_lt D keep r h) (keepL_get_keep D keep r h)
    · rw [compD_site D keep f1 f2 r hr, compD_site D keep f1 f2 (r + 1) (by omega),
        dif_pos h, dif_pos h1]
      exact site_strict hv hs (keepL_get_mono D keep (Nat.lt_succ_self r) h1) (keepL_get_lt D keep _ h1)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem compD_pair_kept (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) (keep : ℕ → Bool)
    (f1 f2 : ℕ → ℕ) (hf1 : ∀ r < D 0, f1 r < 4) (hf2 : ∀ r < D 0, f2 r < 4)
    (hnz : ∀ r < D 0, keep r = true → ¬ (f1 r = 0 ∧ f2 r = 0)) (r : ℕ) (hr : r < D 0) (hk : keep r = true)
    (i : Fin n) (hi : (i : ℕ) = D (1 + r)) :
    (pairOf n k (compD k D keep f1 f2)).1 i = ⟨f1 r % 4, Nat.mod_lt _ (by norm_num)⟩ ∧
    (pairOf n k (compD k D keep f1 f2)).2 i = ⟨f2 r % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  have hs := s_le hD
  obtain ⟨hD', hv'⟩ := compD_ok hn hD hv keep f1 f2 hf1 hf2 hnz
  have hmem : r ∈ keepL D keep := keepL_mem.2 ⟨hr, hk⟩
  obtain ⟨r', hr', he⟩ := List.mem_iff_getElem.1 hmem
  have hr'k : r' < k := by have := keepL_len_le D keep; omega
  have hsite : (i : ℕ) = compD k D keep f1 f2 (1 + r') := by
    rw [compD_site D keep f1 f2 r' hr'k, dif_pos hr', he]; exact hi
  have h := pairOf_site hD' hv' r' (by rw [compD_zero]; exact hr') i hsite
  rw [h.1, h.2]
  constructor
  · apply Fin.ext; simp only [L1]; rw [compD_l1 D keep f1 f2 r' hr'k, dif_pos hr', he]
  · apply Fin.ext; simp only [L2]; rw [compD_l2 D keep f1 f2 r' hr'k, dif_pos hr', he]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem compD_pair_off {D : ℕ → ℕ} (hD : InRange k n D) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (i : Fin n)
    (hi : ∀ r < D 0, keep r = true → D (1 + r) ≠ i) :
    (pairOf n k (compD k D keep f1 f2)).1 i = 0 ∧ (pairOf n k (compD k D keep f1 f2)).2 i = 0 := by
  have hs := s_le hD
  apply pairOf_off
  intro r' hr'
  rw [compD_zero] at hr'
  have hr'k : r' < k := by have := keepL_len_le D keep; omega
  rw [compD_site D keep f1 f2 r' hr'k, dif_pos hr']
  exact hi _ (keepL_get_lt D keep r' hr') (keepL_get_keep D keep r' hr')
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma mem_posSet {D : ℕ → ℕ} {u : ℕ} {i : Fin n} :
    i ∈ posSet k n D u ↔ ∃ r < D 0, bit u r = 1 ∧ D (1 + r) = (i : ℕ) := by
  simp [posSet]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma restrD_ok (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) (u : ℕ) :
    InRange k n (restrD k D u) ∧ validD k (restrD k D u) := by
  have hs := s_le hD
  exact compD_ok hn hD hv _ _ _ (fun r hr => l1_lt hD r (by omega)) (fun r hr => l2_lt hD r (by omega))
    (fun r hr _ => ((hv r (by omega)).2 hr).1)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem restrD_pair (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) (u : ℕ) :
    pairOf n k (restrD k D u) = Urs.rpair (posSet k n D u) (pairOf n k D) := by
  have hs := s_le hD
  have hf1 : ∀ r < D 0, D (1 + k + r) < 4 := fun r hr => l1_lt hD r (by omega)
  have hf2 : ∀ r < D 0, D (1 + 2 * k + r) < 4 := fun r hr => l2_lt hD r (by omega)
  have hnz : ∀ r < D 0, (bit u r == 1) = true → ¬ (D (1 + k + r) = 0 ∧ D (1 + 2 * k + r) = 0) :=
    fun r hr _ => ((hv r (by omega)).2 hr).1
  have key : ∀ i : Fin n, (pairOf n k (restrD k D u)).1 i = (Urs.rpair (posSet k n D u) (pairOf n k D)).1 i ∧
      (pairOf n k (restrD k D u)).2 i = (Urs.rpair (posSet k n D u) (pairOf n k D)).2 i := by
    intro i
    simp only [Urs.rpair, restrict]
    by_cases hsite : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hsite
      by_cases hb : bit u r = 1
      · have hmem : i ∈ posSet k n D u := mem_posSet.2 ⟨r, hr, hb, he⟩
        rw [if_pos hmem, if_pos hmem]
        have h1 := compD_pair_kept hn hD hv (fun r => bit u r == 1) _ _ hf1 hf2 hnz r hr (by simp [hb]) i he.symm
        have h2 := pairOf_site hD hv r hr i he.symm
        unfold restrD
        rw [h1.1, h1.2, h2.1, h2.2]
        exact ⟨rfl, rfl⟩
      · have hmem : i ∉ posSet k n D u := by
          rw [mem_posSet]; rintro ⟨r', hr', hb', he'⟩
          have := site_inj hv hs hr' hr (he'.trans he.symm); subst this; exact hb hb'
        rw [if_neg hmem, if_neg hmem]
        unfold restrD
        refine compD_pair_off hD _ _ _ i (fun r' hr' hk he' => ?_)
        have := site_inj hv hs hr' hr (he'.trans he.symm); subst this
        simp [hb] at hk
    · have hmem : i ∉ posSet k n D u := by
        rw [mem_posSet]; rintro ⟨r', hr', _, he'⟩; exact hsite ⟨r', hr', he'⟩
      rw [if_neg hmem, if_neg hmem]
      unfold restrD
      exact compD_pair_off hD _ _ _ i (fun r' hr' _ he' => hsite ⟨r', hr', he'⟩)
  exact Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma l1Z_iff {R : ℕ → ℕ} (hR : InRange k n R) (hv : validD k R) :
    l1Z k R = true ↔ (pairOf n k R).1 = 0 := by
  have hs := s_le hR
  unfold l1Z
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    by_cases hsite : ∃ r < R 0, R (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hsite
      rw [(pairOf_site hR hv r hr i he.symm).1]
      have := h r (List.mem_range.2 hr)
      simp only [beq_iff_eq] at this
      apply Fin.ext; simp [L1, this]
    · exact (pairOf_off (k := k) i (fun r hr he => hsite ⟨r, hr, he⟩)).1
  · intro h r hr
    rw [List.mem_range] at hr
    have hlt := site_lt hR r (by omega)
    have := (pairOf_site hR hv r hr ⟨R (1 + r), hlt⟩ rfl).1
    rw [h] at this
    have h2 := congrArg Fin.val this
    simp only [L1, Pi.zero_apply, Fin.val_zero] at h2
    rw [Nat.mod_eq_of_lt (l1_lt hR r (by omega))] at h2
    simp [← h2]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma bit_lt_two (u r : ℕ) : bit u r < 2 := Nat.mod_lt _ (by norm_num)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma mask_sum (s u : ℕ) (hu : u < 2 ^ s) : ∑ r ∈ Finset.range s, bit u r * 2 ^ r = u :=
  digit_sum 2 (by norm_num) s u hu
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma exists_bit (s u : ℕ) (hu : u < 2 ^ s) (h0 : u ≠ 0) : ∃ r < s, bit u r = 1 := by
  by_contra hc
  push Not at hc
  apply h0
  rw [← mask_sum s u hu]
  apply Finset.sum_eq_zero
  intro r hr
  have := bit_lt_two u r
  have := hc r (Finset.mem_range.1 hr)
  have : bit u r = 0 := by omega
  rw [this, zero_mul]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma posSet_zero (D : ℕ → ℕ) : posSet k n D 0 = ∅ := by
  ext i; simp [mem_posSet, bit]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma restrD_pos {D : ℕ → ℕ} (u : ℕ) (hu : u < 2 ^ D 0) (h0 : u ≠ 0) : 1 ≤ restrD k D u 0 := by
  obtain ⟨r, hr, hb⟩ := exists_bit (D 0) u hu h0
  unfold restrD
  rw [compD_zero]
  have : r ∈ keepL D (fun r => bit u r == 1) := keepL_mem.2 ⟨hr, by simp [hb]⟩
  exact List.length_pos_of_mem this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma restr_P2_ne (hn : 1 ≤ n) {R : ℕ → ℕ} (hR : InRange k n R) (hv : validD k R) (h1 : 1 ≤ R 0)
    (hz : (pairOf n k R).1 = 0) : (pairOf n k R).2 ≠ 0 := by
  have hs := s_le hR
  intro h2
  have hlt := site_lt hR 0 (by omega)
  have hp := pairOf_site hR hv 0 (by omega) ⟨R (1 + 0), hlt⟩ rfl
  rw [hz] at hp; rw [h2] at hp
  have a := congrArg Fin.val hp.1
  have b := congrArg Fin.val hp.2
  simp only [L1, L2, Pi.zero_apply, Fin.val_zero] at a b
  rw [Nat.mod_eq_of_lt (l1_lt hR 0 (by omega))] at a
  rw [Nat.mod_eq_of_lt (l2_lt hR 0 (by omega))] at b
  exact ((hv 0 (by omega)).2 (by omega)).1 ⟨a.symm, b.symm⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_true (R : ℕ → ℕ) : keepL R (fun _ => true) = List.range (R 0) := by simp [keepL]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma letterMul_zero_l (x : Fin 4) : letterMul 0 x = x := by fin_cases x <;> rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lmN_zero_l (b : ℕ) : lmN 0 b = b % 4 := by
  unfold lmN
  have : f4 0 = 0 := rfl
  rw [this, letterMul_zero_l]; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma tpD_eq {R : ℕ → ℕ} (hR : InRange k n R) (hv : validD k R) (c : ℕ) :
    tpD k R c = compD k R (fun _ => true) (fun r => c / 4 ^ r % 4)
      (fun r => lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r))) := by
  have hs := s_le hR
  funext i
  by_cases h0 : i = 0
  · subst h0; rw [compD_zero, keepL_true]; simp [tpD]
  by_cases h1 : i ≤ k
  · obtain ⟨r, hr, rfl⟩ : ∃ r < k, i = 1 + r := ⟨i - 1, by omega, by omega⟩
    rw [compD_site _ _ _ _ r hr]
    simp only [keepL_true, List.length_range, List.getElem_range]
    simp only [tpD]; rw [if_neg (by omega), if_pos (by omega)]
    split_ifs with h
    · rfl
    · exact ((hv r hr).1 (by omega)).1
  by_cases h2 : i ≤ 2 * k
  · obtain ⟨r, hr, rfl⟩ : ∃ r < k, i = 1 + k + r := ⟨i - 1 - k, by omega, by omega⟩
    rw [compD_l1 _ _ _ _ r hr]
    simp only [keepL_true, List.length_range, List.getElem_range]
    simp only [tpD]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e : 1 + k + r - 1 - k = r := by omega
    simp only [e]
    split_ifs <;> rfl
  by_cases h3 : i ≤ 3 * k
  · obtain ⟨r, hr, rfl⟩ : ∃ r < k, i = 1 + 2 * k + r := ⟨i - 1 - 2 * k, by omega, by omega⟩
    rw [compD_l2 _ _ _ _ r hr]
    simp only [keepL_true, List.length_range, List.getElem_range]
    simp only [tpD]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e : 1 + 2 * k + r - 1 - 2 * k = r := by omega
    simp only [e]
    split_ifs <;> rfl
  · simp only [tpD, compD]
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tp_hyps :
    (∀ c, ∀ r < R 0, c / 4 ^ r % 4 < 4) ∧ (∀ c, ∀ r < R 0, lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r)) < 4) ∧
    (∀ c, ∀ r < R 0, (fun _ => true) r = true →
      ¬ (c / 4 ^ r % 4 = 0 ∧ lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r)) = 0)) := by
  have hs := s_le hR
  refine ⟨fun c r _ => Nat.mod_lt _ (by norm_num), fun c r _ => lmN_lt _ _, ?_⟩
  intro c r hr _ ⟨h1, h2⟩
  rw [h1, lmN_zero_l, Nat.mod_eq_of_lt (l2_lt hR r (by omega))] at h2
  have hl1 : R (1 + k + r) = 0 := by
    have hlt := site_lt hR r (by omega)
    have := (pairOf_site hR hv r hr ⟨R (1 + r), hlt⟩ rfl).1
    rw [hz] at this
    have h := congrArg Fin.val this
    simp only [L1, Pi.zero_apply, Fin.val_zero] at h
    rw [Nat.mod_eq_of_lt (l1_lt hR r (by omega))] at h
    exact h.symm
  exact ((hv r (by omega)).2 hr).1 ⟨hl1, h2⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpD_ok (c : ℕ) : InRange k n (tpD k R c) ∧ validD k (tpD k R c) := by
  obtain ⟨a, b, d⟩ := tp_hyps hn hR hv hz
  rw [tpD_eq hR hv]
  exact compD_ok hn hR hv _ _ _ (a c) (b c) (d c)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpD_site (c r : ℕ) (hr : r < R 0) (i : Fin n) (hi : (i : ℕ) = R (1 + r)) :
    (pairOf n k (tpD k R c)).1 i = f4 (c / 4 ^ r % 4) ∧
    (pairOf n k (tpD k R c)).2 i = f4 (lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r))) := by
  obtain ⟨a, b, d⟩ := tp_hyps hn hR hv hz
  rw [tpD_eq hR hv]
  exact compD_pair_kept hn hR hv _ _ _ (a c) (b c) (d c) r hr rfl i hi
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpD_off (c : ℕ) (i : Fin n) (hi : ∀ r < R 0, R (1 + r) ≠ i) :
    (pairOf n k (tpD k R c)).1 i = 0 ∧ (pairOf n k (tpD k R c)).2 i = 0 := by
  rw [tpD_eq hR hv]
  exact compD_pair_off hR _ _ _ i (fun r hr _ => hi r hr)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma P2_site (r : ℕ) (hr : r < R 0) (i : Fin n) (hi : (i : ℕ) = R (1 + r)) :
    (pairOf n k R).2 i = f4 (R (1 + 2 * k + r)) :=
  (pairOf_site hR hv r hr i hi).2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma mem_supp2 (i : Fin n) : i ∈ support (pairOf n k R).2 ↔ ∃ r < R 0, R (1 + r) = (i : ℕ) := by
  have hs := s_le hR
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hc
    exact h (pairOf_off (k := k) i (fun r hr he => hc ⟨r, hr, he⟩)).2
  · rintro ⟨r, hr, he⟩ h0
    obtain ⟨-, -, hd⟩ := tp_hyps hn hR hv hz
    apply hd 0 r hr rfl
    refine ⟨by simp, ?_⟩
    rw [P2_site hn hR hv hz r hr i he.symm] at h0
    have := congrArg Fin.val h0
    simp only [f4, Fin.val_zero] at this
    simp only [Nat.zero_div, Nat.zero_mod, lmN_zero_l]
    exact this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
omit hn hR hv hz in
lemma tpd_lt (A : Pauli n) (r : ℕ) : tpd n R A r < 4 := by
  unfold tpd; split_ifs <;> simp [Fin.isLt]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpA_val (c r : ℕ) (hr : r < R 0) (i : Fin n) (hi : (i : ℕ) = R (1 + r)) :
    ((tpA k n R c i : Fin 4) : ℕ) = c / 4 ^ r % 4 := by
  unfold tpA; rw [(tpD_site hn hR hv hz c r hr i hi).1]
  simp [f4, Nat.mod_mod]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpG_tpA (c : ℕ) (hc : c < 4 ^ R 0) : tpG n R (tpA k n R c) = c := by
  have hs := s_le hR
  unfold tpG
  refine Eq.trans ?_ (digit_sum 4 (by norm_num) (R 0) c hc)
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  unfold tpd
  rw [dif_pos (site_lt hR r (by omega)), tpA_val hn hR hv hz c r hr _ rfl]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpA_tpG (A : Pauli n) (hA : support A ⊆ support (pairOf n k R).2) : tpA k n R (tpG n R A) = A := by
  funext i
  by_cases hsite : ∃ r < R 0, R (1 + r) = (i : ℕ)
  · obtain ⟨r, hr, he⟩ := hsite
    apply Fin.ext
    rw [tpA_val hn hR hv hz _ r hr i he.symm]
    unfold tpG
    rw [digit_get 4 (by norm_num) (R 0) (tpd n R A) (tpd_lt A) r, if_pos hr]
    unfold tpd
    rw [dif_pos (he ▸ i.isLt)]
    congr 2
    exact Fin.ext he
  · have h1 := (tpD_off hn hR hv hz (tpG n R A) i (fun r hr h => hsite ⟨r, hr, h⟩)).1
    unfold tpA; rw [h1]
    by_contra hc
    have : i ∈ support A := by simp [support]; exact Ne.symm hc
    exact hsite ((mem_supp2 hn hR hv hz i).1 (hA this))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpA_zero : tpA k n R 0 = 0 := by
  funext i
  by_cases hsite : ∃ r < R 0, R (1 + r) = (i : ℕ)
  · obtain ⟨r, hr, he⟩ := hsite
    apply Fin.ext; rw [tpA_val hn hR hv hz 0 r hr i he.symm]; simp
  · unfold tpA; exact (tpD_off hn hR hv hz 0 i (fun r hr h => hsite ⟨r, hr, h⟩)).1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpA_mem (c : ℕ) : tpA k n R c ∈ paulisOn (support (pairOf n k R).2) := by
  simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hi
  rw [mem_supp2 hn hR hv hz]
  by_contra hc
  have := (tpD_off hn hR hv hz c i (fun r hr h => hc ⟨r, hr, h⟩)).1
  exact (Finset.mem_filter.1 hi).2 this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
omit hn hR hv hz in
lemma tpG_zero : tpG n R (0 : Pauli n) = 0 := by
  unfold tpG tpd; apply Finset.sum_eq_zero; intro r _; split_ifs <;> simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpA_pair (c : ℕ) :
    pairOf n k (tpD k R c) = (tpA k n R c, pauliProd (tpA k n R c) (pairOf n k R).2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  show (pairOf n k (tpD k R c)).2 i = letterMul (tpA k n R c i) ((pairOf n k R).2 i)
  by_cases hsite : ∃ r < R 0, R (1 + r) = (i : ℕ)
  · obtain ⟨r, hr, he⟩ := hsite
    unfold tpA
    rw [(tpD_site hn hR hv hz c r hr i he.symm).1, (tpD_site hn hR hv hz c r hr i he.symm).2,
      P2_site hn hR hv hz r hr i he.symm]
    apply Fin.ext
    simp only [f4]
    rw [Nat.mod_eq_of_lt (lmN_lt _ _)]
    rfl
  · have h := tpD_off hn hR hv hz c i (fun r hr h => hsite ⟨r, hr, h⟩)
    have h2 : (pairOf n k R).2 i = 0 := (pairOf_off (k := k) i (fun r hr h => hsite ⟨r, hr, h⟩)).2
    unfold tpA; rw [h.1, h.2, h2]; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpA_phase (c : ℕ) : pauliPhase (tpA k n R c) (pairOf n k R).2 = Complex.I ^ tpE k R c := by
  have hs := s_le hR
  unfold pauliPhase
  have hsub : Finset.univ.map (sigE hR hv) ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_map]
    have e : ∀ r : Fin (R 0), letterPhase (tpA k n R c (sigE hR hv r)) ((pairOf n k R).2 (sigE hR hv r)) =
        Complex.I ^ phN (c / 4 ^ (r : ℕ) % 4) (R (1 + 2 * k + r)) := by
      intro r
      have hi : ((sigE hR hv r : Fin n) : ℕ) = R (1 + r) := rfl
      unfold tpA
      rw [(tpD_site hn hR hv hz c r r.2 _ hi).1, P2_site hn hR hv hz r r.2 _ hi, A1.letterPhase_eq]
      rfl
    rw [Finset.prod_congr rfl (fun r _ => e r), Finset.prod_pow_eq_pow_sum]
    unfold tpE
    rw [Fin.sum_univ_eq_sum_range (fun r => phN (c / 4 ^ r % 4) (R (1 + 2 * k + r)))]
  · intro i _ hi
    have hns : ∀ r < R 0, R (1 + r) ≠ (i : ℕ) := by
      intro r hr he
      apply hi
      exact Finset.mem_map.2 ⟨⟨r, hr⟩, Finset.mem_univ _, Fin.ext he⟩
    have h1 := (tpD_off hn hR hv hz c i hns).1
    have h2 : (pairOf n k R).2 i = 0 := (pairOf_off (k := k) i hns).2
    unfold tpA; rw [h1, h2]; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
theorem tp_sum (e : ℕ → ℂ) (e' : Idx n k → ℂ)
    (he : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, e (oN k n D) = e' ⟨pairOf n k D, h⟩) :
    ∑ c ∈ Finset.Ico 1 (4 ^ R 0), Complex.I ^ tpE k R c * e (oN k n (tpD k R c)) =
      ∑ A ∈ (paulisOn (support (pairOf n k R).2)).erase 0,
        pauliPhase A (pairOf n k R).2 * ext e' (A, pauliProd A (pairOf n k R).2) := by
  have hs := s_le hR
  have hne : ∀ c ∈ Finset.Ico 1 (4 ^ R 0), tpA k n R c ≠ 0 := by
    intro c hc h
    rw [Finset.mem_Ico] at hc
    have := tpG_tpA hn hR hv hz c hc.2
    rw [h, tpG_zero] at this; omega
  refine Finset.sum_nbij' (tpA k n R) (tpG n R) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_erase.2 ⟨hne c hc, tpA_mem hn hR hv hz c⟩
  · intro A hA
    obtain ⟨hA0, hAm⟩ := Finset.mem_erase.1 hA
    have hsupp : support A ⊆ support (pairOf n k R).2 := by
      simpa [paulisOn] using hAm
    rw [Finset.mem_Ico]
    refine ⟨?_, digit_lt 4 (by norm_num) (tpd n R A) (tpd_lt A) (R 0)⟩
    by_contra h0
    have h0' : tpG n R A = 0 := by omega
    apply hA0
    rw [← tpA_tpG hn hR hv hz A hsupp, h0', tpA_zero hn hR hv hz]
  · intro c hc
    exact tpG_tpA hn hR hv hz c (Finset.mem_Ico.1 hc).2
  · intro A hA
    have hsupp : support A ⊆ support (pairOf n k R).2 := by
      simpa [paulisOn] using (Finset.mem_erase.1 hA).2
    exact tpA_tpG hn hR hv hz A hsupp
  · intro c hc
    obtain ⟨hin, hval⟩ := tpD_ok hn hR hv hz c
    have hp := tpA_pair hn hR hv hz c
    have hcard : (pairSupport (pairOf n k (tpD k R c))).card ≤ k := by
      rw [card_pairOf hin hval]; exact s_le hin
    have h1 : (pairOf n k (tpD k R c)).1 ≠ 0 := by rw [hp]; exact hne c hc
    rw [tpA_phase hn hR hv hz c, he _ hin hval ⟨h1, hcard⟩]
    congr 1
    unfold ext
    rw [hp] at h1 hcard
    rw [dif_pos ⟨h1, hcard⟩]
    exact congrArg e' (Subtype.ext hp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rpair_empty (Q : Pauli n × Pauli n) : Urs.rpair (∅ : Finset (Fin n)) Q = (0, 0) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [Urs.rpair, restrict]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem EPm_eq (hn : 1 ≤ n) (e : ℕ → ℂ) (e' : Idx n k → ℂ)
    (he : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, e (oN k n D) = e' ⟨pairOf n k D, h⟩)
    (D : ℕ → ℕ) (hD : InRange k n D) (hv : validD k D) (u : ℕ) (hu : u < 2 ^ D 0) :
    EPm k n e D u = Urs.Eext n k e' (Urs.rpair (posSet k n D u) (pairOf n k D)) := by
  unfold EPm
  by_cases h0 : u = 0
  · subst h0
    rw [if_pos rfl, posSet_zero, rpair_empty]
    simp [Urs.Eext]
  rw [if_neg h0, ← restrD_pair hn hD hv u]
  obtain ⟨hR, hvR⟩ := restrD_ok hn hD hv u
  unfold Urs.Eext
  by_cases hz : l1Z k (restrD k D u) = true
  · have hz' := (l1Z_iff hR hvR).1 hz
    rw [if_pos hz, if_pos hz', if_neg (restr_P2_ne hn hR hvR (restrD_pos u hu h0) hz'),
      tp_sum hn hR hvR hz' e e' he]
  · have hz' : ¬ (pairOf n k (restrD k D u)).1 = 0 := fun h => hz ((l1Z_iff hR hvR).2 h)
    have hc : (pairSupport (pairOf n k (restrD k D u))).card ≤ k := by
      rw [card_pairOf hR hvR]; exact s_le hR
    rw [if_neg hz, if_neg hz']
    unfold ext
    rw [dif_pos ⟨hz', hc⟩]
    exact he _ hR hvR _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma posSet_site (w r : ℕ) (hr : r < D 0) (i : Fin n) (hi : (i : ℕ) = D (1 + r)) :
    i ∈ posSet k n D w ↔ bit w r = 1 := by
  rw [mem_posSet]
  constructor
  · rintro ⟨r', hr', hb, he⟩
    have := site_inj hv (s_le hD) hr' hr (he.trans hi)
    subst this; exact hb
  · intro hb; exact ⟨r, hr, hb, hi.symm⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
omit hD hv in
lemma posSet_nonsite (w : ℕ) (i : Fin n) (hi : ∀ r < D 0, D (1 + r) ≠ i) : i ∉ posSet k n D w := by
  rw [mem_posSet]; rintro ⟨r, hr, -, he⟩; exact hi r hr he
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
omit hD hv in
lemma dV_lt (V : Finset (Fin n)) (r : ℕ) : dV n D V r < 2 := by
  unfold dV; split_ifs <;> norm_num
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
omit hD hv in
lemma bit_maskOf (V : Finset (Fin n)) (r : ℕ) :
    bit (maskOf n D V) r = if r < D 0 then dV n D V r else 0 :=
  digit_get 2 (by norm_num) (D 0) (dV n D V) (dV_lt V) r
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
omit hD hv in
lemma maskOf_lt (V : Finset (Fin n)) : maskOf n D V < 2 ^ D 0 :=
  digit_lt 2 (by norm_num) (dV n D V) (dV_lt V) (D 0)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma dV_site (V : Finset (Fin n)) (r : ℕ) (hr : r < D 0) (i : Fin n) (hi : (i : ℕ) = D (1 + r)) :
    dV n D V r = if i ∈ V then 1 else 0 := by
  have hlt : D (1 + r) < n := hi ▸ i.isLt
  unfold dV; rw [dif_pos hlt]
  have : (⟨D (1 + r), hlt⟩ : Fin n) = i := Fin.ext hi.symm
  rw [this]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma posSet_maskOf (u : ℕ) (V : Finset (Fin n)) (hV : V ⊆ posSet k n D u) :
    posSet k n D (maskOf n D V) = V := by
  ext i
  by_cases hs : ∃ r < D 0, D (1 + r) = (i : ℕ)
  · obtain ⟨r, hr, he⟩ := hs
    rw [posSet_site hD hv _ r hr i he.symm, bit_maskOf, if_pos hr, dV_site hD hv V r hr i he.symm]
    split_ifs with h <;> simp [h]
  · push Not at hs
    refine iff_of_false (posSet_nonsite _ i hs) (fun hi => ?_)
    have := hV hi
    exact posSet_nonsite u i hs this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma maskOf_posSet (v : ℕ) (hv2 : v < 2 ^ D 0) : maskOf n D (posSet k n D v) = v := by
  have hs := s_le hD
  conv_rhs => rw [← mask_sum (D 0) v hv2]
  unfold maskOf
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  have hlt := site_lt hD r (by omega)
  rw [dV_site hD hv _ r hr ⟨D (1 + r), hlt⟩ rfl]
  have hiff := posSet_site hD hv v r hr ⟨D (1 + r), hlt⟩ rfl
  have := bit_lt_two v r
  by_cases h : bit v r = 1
  · rw [if_pos (hiff.2 h), h]
  · rw [if_neg (fun h' => h (hiff.1 h'))]
    have : bit v r = 0 := by omega
    rw [this]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma sub_bits (u v : ℕ) (hu : u < 2 ^ D 0) (hv2 : v < 2 ^ D 0) (hsub : ∀ r < D 0, bit v r ≤ bit u r) (r : ℕ)
    (hr : r < D 0) : bit (u - v) r = bit u r - bit v r := by
  have hsum : ∑ r ∈ Finset.range (D 0), (bit u r - bit v r) * 2 ^ r +
      ∑ r ∈ Finset.range (D 0), bit v r * 2 ^ r = ∑ r ∈ Finset.range (D 0), bit u r * 2 ^ r := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r' hr'
    rw [Finset.mem_range] at hr'
    rw [← add_mul, Nat.sub_add_cancel (hsub r' hr')]
  have hv' := mask_sum (D 0) v hv2
  have hu' := mask_sum (D 0) u hu
  have he : u - v = ∑ r ∈ Finset.range (D 0), (bit u r - bit v r) * 2 ^ r := by omega
  rw [he]
  exact (digit_get 2 (by norm_num) (D 0) (fun r => bit u r - bit v r)
    (fun r => by have := bit_lt_two u r; omega) r).trans (if_pos hr)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma posSet_sub (u v : ℕ) (hu : u < 2 ^ D 0) (hv2 : v < 2 ^ D 0) (hsub : ∀ r < D 0, bit v r ≤ bit u r) :
    posSet k n D (u - v) = posSet k n D u \ posSet k n D v := by
  ext i
  rw [Finset.mem_sdiff]
  by_cases hs : ∃ r < D 0, D (1 + r) = (i : ℕ)
  · obtain ⟨r, hr, he⟩ := hs
    rw [posSet_site hD hv _ r hr i he.symm, posSet_site hD hv _ r hr i he.symm,
      posSet_site hD hv _ r hr i he.symm, sub_bits hD hv u v hu hv2 hsub r hr]
    have := bit_lt_two u r; have := bit_lt_two v r; have := hsub r hr
    omega
  · push Not at hs
    exact iff_of_false (posSet_nonsite _ i hs) (fun h => posSet_nonsite u i hs h.1)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma mem_site0 (w : ℕ) (h0 : 0 < D 0) (hb : bit w 0 = 1) :
    (⟨D 1, by have := site_lt hD 0 (by have := s_le hD; omega); simpa using this⟩ : Fin n) ∈ posSet k n D w :=
  (posSet_site hD hv w 0 h0 _ (by simp)).2 hb
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma min_posSet (w : ℕ) (h0 : 0 < D 0) (hb : bit w 0 = 1) (hne : (posSet k n D w).Nonempty) :
    (posSet k n D w).min' hne =
      (⟨D 1, by have := site_lt hD 0 (by have := s_le hD; omega); simpa using this⟩ : Fin n) := by
  apply le_antisymm (Finset.min'_le _ _ (mem_site0 hD hv w h0 hb))
  apply Finset.le_min'
  intro y hy
  obtain ⟨r, hr, -, he⟩ := mem_posSet.1 hy
  rw [Fin.le_iff_val_le_val, ← he]
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp
  · have := site_strict hv (s_le hD) h hr
    simpa using this.le
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
omit hD hv in
lemma sum_attach_filter (u : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℂ) :
    ∑ v ∈ (Finset.range u).attach.filter (fun v => p v.1), f v.1 = ∑ v ∈ (Finset.range u).filter p, f v := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach (Finset.range u) (fun v => if p v then f v else 0)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
theorem KUm_urs (E : ℕ → ℂ) (E' : Finset (Fin n) → ℂ) (hE : ∀ w < 2 ^ D 0, E w = E' (posSet k n D w)) :
    ∀ u < 2 ^ D 0, bit u 0 = 1 → KUm (D 0) E u = Urs.urs E' (posSet k n D u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro hu hb
  have h0 : 0 < D 0 := by
    rcases Nat.eq_zero_or_pos (D 0) with h | h
    · rw [h] at hu; have : u = 0 := by omega
      subst this; simp [bit] at hb
    · exact h
  have hne : (posSet k n D u).Nonempty := ⟨_, mem_site0 hD hv u h0 hb⟩
  rw [KUm, if_pos hb, Urs.urs_unfold E' _ hne, hE u hu]
  congr 1
  rw [sum_attach_filter u (fun v => bit v 0 = 1 ∧ ∀ r < D 0, bit v r ≤ bit u r)
    (fun v => KUm (D 0) E v * E (u - v))]
  rw [min_posSet hD hv u h0 hb hne]
  refine Finset.sum_nbij' (fun v => posSet k n D v) (maskOf n D) ?_ ?_ ?_ ?_ ?_
  · intro v hvm
    simp only [Finset.mem_filter, Finset.mem_range] at hvm
    obtain ⟨hvu, hv0, hsub⟩ := hvm
    have hv2 : v < 2 ^ D 0 := by omega
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, mem_site0 hD hv v h0 hv0⟩
    · intro i hi
      by_cases hs : ∃ r < D 0, D (1 + r) = (i : ℕ)
      · obtain ⟨r, hr, he⟩ := hs
        rw [posSet_site hD hv _ r hr i he.symm] at hi ⊢
        have := hsub r hr; have := bit_lt_two u r; omega
      · push Not at hs; exact absurd hi (posSet_nonsite v i hs)
    · intro heq
      have := maskOf_posSet hD hv v hv2
      rw [heq, maskOf_posSet hD hv u hu] at this
      omega
  · intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    obtain ⟨hVs, hVne, hm⟩ := hV
    have hpm := posSet_maskOf hD hv u V hVs
    have hsub : ∀ r < D 0, bit (maskOf n D V) r ≤ bit u r := by
      intro r hr
      rw [bit_maskOf, if_pos hr]
      have hlt := site_lt hD r (by have := s_le hD; omega)
      rw [dV_site hD hv V r hr ⟨D (1 + r), hlt⟩ rfl]
      split_ifs with h
      · have := hVs h
        rw [posSet_site hD hv u r hr _ rfl] at this
        omega
      · omega
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, hsub⟩
    · have hle : maskOf n D V ≤ u := by
        conv_rhs => rw [← mask_sum (D 0) u hu]
        conv_lhs => rw [← mask_sum (D 0) (maskOf n D V) (maskOf_lt V)]
        exact Finset.sum_le_sum fun r hr => Nat.mul_le_mul_right _ (hsub r (Finset.mem_range.1 hr))
      rcases Nat.lt_or_ge (maskOf n D V) u with h | h
      · exact h
      · exfalso; apply hVne
        have : maskOf n D V = u := le_antisymm hle h
        rw [← hpm, this]
    · have hlt1 : D 1 < n := by simpa using site_lt hD 0 (by have := s_le hD; omega)
      rw [bit_maskOf, if_pos h0, dV_site hD hv V 0 h0 ⟨D 1, hlt1⟩ (by simp), if_pos hm]
  · intro v hvm
    simp only [Finset.mem_filter, Finset.mem_range] at hvm
    exact maskOf_posSet hD hv v (by omega)
  · intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    exact posSet_maskOf hD hv u V hV.1
  · intro v hvm
    simp only [Finset.mem_filter, Finset.mem_range] at hvm
    obtain ⟨hvu, hv0, hsub⟩ := hvm
    have hv2 : v < 2 ^ D 0 := by omega
    rw [ih v hvu hv2 hv0, hE (u - v) (by omega), posSet_sub hD hv u v hu hv2 hsub]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma bit_full (r : ℕ) (hr : r < D 0) : bit (2 ^ D 0 - 1) r = 1 := by
  have hs : ∀ m, ∑ r ∈ Finset.range m, 1 * 2 ^ r = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have := Nat.one_le_two_pow (n := m)
      omega
  rw [← hs (D 0)]
  exact (digit_get 2 (by norm_num) (D 0) (fun _ => 1) (fun _ => by norm_num) r).trans (if_pos hr)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma posSet_full : posSet k n D (2 ^ D 0 - 1) = pairSupport (pairOf n k D) := by
  rw [supp_eq hD hv]
  ext i
  rw [mem_posSet, Finset.mem_map]
  constructor
  · rintro ⟨r, hr, -, he⟩
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, Fin.ext he⟩
  · rintro ⟨r, -, he⟩
    refine ⟨r, r.2, bit_full hD hv r r.2, ?_⟩
    rw [← he]; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem Zspec_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t τ : ℝ) (ex el : ℕ → ℂ) (ex' el' : Idx n k → ℂ)
    (hex : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, ex (oN k n D) = ex' ⟨pairOf n k D, h⟩)
    (hel : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, el (oN k n D) = el' ⟨pairOf n k D, h⟩)
    (j : ℕ) (hj : j < Kc k n) (h : isIdxD k (Dseq k n j)) (a : Idx n k) (ha : a.1 = pairOf n k (Dseq k n j)) :
    Zspec k n t τ ex el (Dseq k n j) = roundVec τ (Urs.FKhat n k t ex' el') a := by
  have hD := Dseq_inRange k n hn j
  have hI := h
  obtain ⟨hv, -, r0, hr0, -⟩ := h
  have hs1 : 1 ≤ 2 ^ Dseq k n j 0 := Nat.one_le_two_pow
  have hlt : 2 ^ Dseq k n j 0 - 1 < 2 ^ Dseq k n j 0 := by omega
  have hb : bit (2 ^ Dseq k n j 0 - 1) 0 = 1 := bit_full hD hv 0 (by omega)
  have hK : ∀ (e : ℕ → ℂ) (e' : Idx n k → ℂ),
      (∀ D, InRange k n D → validD k D →
        ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, e (oN k n D) = e' ⟨pairOf n k D, h⟩) →
      KUm (Dseq k n j 0) (EPm k n e (Dseq k n j)) (2 ^ Dseq k n j 0 - 1) = Urs.Khat n k e' a := by
    intro e e' he
    unfold Urs.Khat
    rw [KUm_urs hD hv (EPm k n e (Dseq k n j)) (fun U => Urs.Eext n k e' (Urs.rpair U a.1))
      (fun w hw => by rw [ha]; exact EPm_eq hn e e' he _ hD hv w hw) _ hlt hb, posSet_full hD hv, ha]
  unfold Zspec
  rw [if_pos hI]
  simp only [roundVec, Urs.FKhat]
  rw [hK ex ex' hex, hK el el' hel]
  congr 1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_zero : compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_site (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + r) =
    if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega), show 1 + r - 1 = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l1 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + k + r) =
    if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l2 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + 2 * k + r) =
    if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (R : ℕ → ℕ) (c : ℕ)
lemma tpD_site (r : ℕ) (hr : r < k) : tpD k R c (1 + r) = R (1 + r) := by
  simp only [tpD]; rw [if_neg (by omega), if_pos (by omega)]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.step {k n : ℕ} {p : ℤ} {s0 s s' : MState} (h : EF k n p s0 s)
    (hP : ∀ q, Kp q → s'.core.ptrs q = s.core.ptrs q) (hR : ∀ q, Kr q → s'.core.regs q = s.core.regs q)
    (hI : ∀ w, ¬ InZones k w → s'.intMem w = s.intMem w)
    (hM : ∀ w, NotMb k n p w → s'.core.mem w = s.core.mem w) : EF k n p s0 s' :=
  ⟨fun q hq => (hP q hq).trans (h.ptrs q hq), fun q hq => (hR q hq).trans (h.regs q hq),
    fun w hw => (hI w hw).trans (h.int w hw), fun w hw => (hM w hw).trans (h.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma bit_lt_two (u r : ℕ) : bit u r < 2 := by unfold bit; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma bit_full (sz : ℕ) (h : 1 ≤ sz) : bit (2 ^ sz - 1) 0 = 1 := by
  unfold bit
  obtain ⟨m, rfl⟩ : ∃ m, sz = m + 1 := ⟨sz - 1, by omega⟩
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ]; simp; omega
end LindbladStructLearn.Mach.M11.PC
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_nil' : sq [] = skp := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_one' (a : Stmt2) : sq [a] = a := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_cc' (a b : Stmt2) (l : List Stmt2) : sq (a :: b :: l) = .seq a (sq (b :: l)) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_pos (by omega)]; simp
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.trans {p : ℤ} {s0 s1 s2 : MState} (h1 : Bs k n p s0 s1) (h2 : Bs k n p s1 s2) : Bs k n p s0 s2 :=
  ⟨fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), fun q hq => (h2.regs q hq).trans (h1.regs q hq),
    fun w hw => (h2.int w hw).trans (h1.int w hw), fun w hw => (h2.mem w hw).trans (h1.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.tick {p : ℤ} {s0 s : MState} (h : Bs k n p s0 s) : Bs k n p s0 (Mach.tick s) :=
  ⟨fun q hq => h.ptrs q hq, fun q hq => h.regs q hq, fun w hw => h.int w hw, fun w hw => h.mem w hw⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.trans {y1 y2 y3 : MState} (h1 : FrM k y1 y2) (h2 : FrM k y2 y3) : FrM k y1 y3 :=
  ⟨fun q hq => (h2.1 q hq).trans (h1.1 q hq), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.trans {p : ℤ} {Z : ℂ} {y1 y2 y3 : MState} {L1 L2 : List (ℕ × ℂ)} (h1 : WAcc k n p Z y1 y2 L1)
    (h2 : WAcc k n p Z y2 y3 L2) : WAcc k n p Z y1 y3 (L1 ++ L2) :=
  ⟨fun j hj => by rw [h2.1 j hj, h1.1 j hj, List.map_append, List.sum_append, add_assoc],
    fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.congr {p : ℤ} {Z : ℂ} {y1 y2 y1' y2' : MState} {L : List (ℕ × ℂ)} (h : WAcc k n p Z y1 y2 L)
    (e1 : y1'.core.mem = y1.core.mem) (e2 : y2'.core.mem = y2.core.mem) : WAcc k n p Z y1' y2' L :=
  ⟨fun j hj => by have := h.1 j hj; simp only [rdC, e1, e2] at this ⊢; exact this,
    fun a ha => by rw [e1, e2]; exact h.2 a ha⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma UCtx.congr {k n : ℕ} {p : ℤ} {t : ℝ} {s s' : MState} (h : UCtx k n p t s)
    (hp : ∀ q, (q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447) → s'.core.ptrs q = s.core.ptrs q)
    (hr1 : s'.core.regs 532 = s.core.regs 532) (hr2 : s'.core.regs 550 = s.core.regs 550)
    (hi : s'.intMem = s.intMem) : UCtx k n p t s' :=
  { p0 := (hp 0 (by norm_num)).trans h.p0, p10 := (hp 10 (by norm_num)).trans h.p10,
    p11 := (hp 11 (by norm_num)).trans h.p11, p12 := (hp 12 (by norm_num)).trans h.p12,
    p14 := (hp 14 (by norm_num)).trans h.p14, p18 := (hp 18 (by norm_num)).trans h.p18,
    p43 := (hp 43 (by norm_num)).trans h.p43, p45 := (hp 45 (by norm_num)).trans h.p45,
    p46 := (hp 46 (by norm_num)).trans h.p46, p47 := (hp 47 (by norm_num)).trans h.p47,
    p401 := (hp 401 (by norm_num)).trans h.p401, p402 := (hp 402 (by norm_num)).trans h.p402,
    p404 := (hp 404 (by norm_num)).trans h.p404, p405 := (hp 405 (by norm_num)).trans h.p405,
    p447 := (hp 447 (by norm_num)).trans h.p447, r532 := hr1.trans h.r532, r550 := hr2.trans h.r550,
    tab := hi ▸ h.tab, recs := hi ▸ h.recs, tabs := hi ▸ h.tabs, hp := h.hp }
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.add {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem _root_.solution :
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t τ : ℝ) (ex el : ℕ → ℂ) (ex' el' : Idx n k → ℂ)
    (hex : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, ex (oN k n D) = ex' ⟨pairOf n k D, h⟩)
    (hel : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, el (oN k n D) = el' ⟨pairOf n k D, h⟩)
    (j : ℕ) (hj : j < Kc k n) (h : isIdxD k (Dseq k n j)) (a : Idx n k) (ha : a.1 = pairOf n k (Dseq k n j)),
    Zspec k n t τ ex el (Dseq k n j) = roundVec τ (Urs.FKhat n k t ex' el') a :=
  @LindbladStructLearn.Mach.M11.Zspec_eq
end LindbladStructLearn.Mach.M11
