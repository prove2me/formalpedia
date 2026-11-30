-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.Wspec_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:40:03.566287+00:00
-- url     : https://prove2.me/submissions/c6858f62-e8f4-4a29-8c4e-adbfc95d6628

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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.left {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) : Placed P base l1 := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.right {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) :
    Placed P (base + l1.length) l2 := by
  intro i hi
  rw [add_assoc, h (l1.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_inj (k n : ℕ) (hn : 1 ≤ n) (j j' : ℕ) (hj : j < Kc k n) (hj' : j' < Kc k n)
    (h : ∀ i ≤ 3 * k, Dseq k n j i = Dseq k n j' i) : j = j' := by
  rw [← Dseq_val k n hn j hj, ← Dseq_val k n hn j' hj']
  exact oval_congr k n _ _ _ h
end LindbladStructLearn.Rec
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
lemma sig_strictMono (hD : InRange k n D) (hv : validD k D) : StrictMono (sig hD) := by
  intro r r' h
  exact site_strict hv (s_le hD) h r'.2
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
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem code_unique (D D' : ℕ → ℕ) (hD : InRange k n D) (hv : validD k D) (hD' : InRange k n D')
    (hv' : validD k D') (h : pairOf n k D = pairOf n k D') : ∀ i ≤ 3 * k, D i = D' i := by
  have h0 : D 0 = D' 0 := by rw [← card_pairOf hD hv, ← card_pairOf hD' hv', h]
  have hs := s_le hD
  have hs' := s_le hD'
  set S := pairSupport (pairOf n k D) with hS
  have hcard : S.card = D 0 := card_pairOf hD hv
  have mem1 : ∀ r, sig hD r ∈ S := by
    intro r; rw [hS, supp_eq hD hv]; exact Finset.mem_map_of_mem _ (Finset.mem_univ r)
  have mem2 : ∀ r, sig hD' (Fin.cast h0 r) ∈ S := by
    intro r; rw [hS, h, supp_eq hD' hv']; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have e1 := Finset.orderEmbOfFin_unique hcard mem1 (sig_strictMono hD hv)
  have e2 := Finset.orderEmbOfFin_unique hcard mem2
    ((sig_strictMono hD' hv').comp (Fin.cast_strictMono h0))
  have hsite : ∀ r (hr : r < D 0), sig hD ⟨r, hr⟩ = sig hD' ⟨r, h0 ▸ hr⟩ := by
    intro r hr
    have := congrFun (e1.trans e2.symm) ⟨r, hr⟩
    exact this
  have hsite' : ∀ r < D 0, D (1 + r) = D' (1 + r) := fun r hr => congrArg Fin.val (hsite r hr)
  have hlet : ∀ r < D 0, D (1 + k + r) = D' (1 + k + r) ∧ D (1 + 2 * k + r) = D' (1 + 2 * k + r) := by
    intro r hr
    have hr' : r < D' 0 := h0 ▸ hr
    have a := pairOf_site hD hv r hr (sig hD ⟨r, hr⟩) rfl
    have b := pairOf_site hD' hv' r hr' (sig hD ⟨r, hr⟩) (by rw [hsite r hr]; rfl)
    rw [h] at a
    rw [← L1_val hD r (by omega), ← L1_val hD' r (by omega), ← L2_val hD r (by omega),
      ← L2_val hD' r (by omega), ← a.1, ← a.2, b.1, b.2]
    exact ⟨rfl, rfl⟩
  intro i hi
  rcases pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact h0
  · by_cases hr0 : r < D 0
    · exact hsite' r hr0
    · rw [((hv r hr).1 (by omega)).1, ((hv' r hr).1 (by omega)).1]
  · by_cases hr0 : r < D 0
    · exact (hlet r hr0).1
    · rw [((hv r hr).1 (by omega)).2.1, ((hv' r hr).1 (by omega)).2.1]
  · by_cases hr0 : r < D 0
    · exact (hlet r hr0).2
    · rw [((hv r hr).1 (by omega)).2.2, ((hv' r hr).1 (by omega)).2.2]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_support_iff (p : Pauli n) (i : Fin n) : i ∈ support p ↔ p i ≠ 0 := by
  simp [support]
end LindbladStructLearn.AAux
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma list_range_sum (N : ℕ) (f : ℕ → ℂ) :
    ((List.range N).map f).sum = ∑ ℓ ∈ Finset.range N, f ℓ := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
end LindbladStructLearn.AAux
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
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : InRange k n D) (i : ℕ) (h1 : k + 1 ≤ i) (h2 : i ≤ 3 * k) : D i < 4 := by
  have := hD i h2; simp only [Rec.rad, show i ≠ 0 by omega, if_false, show ¬ i ≤ k by omega] at this; exact this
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
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.cast {i j : ℕ} (h : i = j) {F : Finset ι → ℂ} (hF : WordRep i F) : WordRep j F := by
  subst h; exact hF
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
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma support_restrict (U : Finset (Fin n)) (R : Pauli n) : support (restrict U R) = support R ∩ U := by
  ext i; by_cases hi : i ∈ U <;> simp [mem_support_iff, restrict, hi]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma pairSupport_rpair (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    pairSupport (rpair U Q) = pairSupport Q ∩ U := by
  simp only [pairSupport, rpair, support_restrict, Finset.union_inter_distrib_right]
end LindbladStructLearn.Urs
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
lemma mem_keepL {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} : r ∈ keepL D keep ↔ r < D 0 ∧ keep r = true := by
  simp [keepL]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_length_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_pairwise (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get (D : ℕ → ℕ) (keep : ℕ → Bool) (r' : ℕ) (h : r' < (keepL D keep).length) :
    (keepL D keep)[r'] < D 0 ∧ keep (keepL D keep)[r'] = true :=
  mem_keepL.1 (List.getElem_mem h)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_strict (D : ℕ → ℕ) (keep : ℕ → Bool) {r' r'' : ℕ} (h1 : r' < r'')
    (h2 : r'' < (keepL D keep).length) :
    (keepL D keep)[r'] < (keepL D keep)[r''] :=
  List.pairwise_iff_getElem.1 (keepL_pairwise D keep) r' r'' (by omega) h2 h1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_zeroG : compD k D keep f1 f2 0 = (keepL D keep).length := by
  simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_siteG (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + r') =
      if h : r' < (keepL D keep).length then D (1 + (keepL D keep)[r']) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + r' - 1 = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l1G (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + k + r') =
      if h : r' < (keepL D keep).length then f1 (keepL D keep)[r'] else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + k + r' - 1 - k = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l2G (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + 2 * k + r') =
      if h : r' < (keepL D keep).length then f2 (keepL D keep)[r'] else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + 2 * k + r' - 1 - 2 * k = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
variable {D keep f1 f2}
lemma compD_inRangeG (hn : 1 ≤ n) (hD : InRange k n D) (hf1 : ∀ r < D 0, f1 r < 4)
    (hf2 : ∀ r < D 0, f2 r < 4) : InRange k n (compD k D keep f1 f2) := by
  have hs := s_le hD
  have hL := keepL_length_le D keep
  intro i hi
  rcases pos_cases (k := k) i hi with h | ⟨r', hr, rfl⟩ | ⟨r', hr, rfl⟩ | ⟨r', hr, rfl⟩
  · subst h; rw [compD_zeroG]; simp [rad]; omega
  · rw [compD_siteG D keep f1 f2 r' hr, rad, if_neg (by omega), if_pos (by omega)]
    split_ifs with h
    · exact site_lt hD _ (by have := (keepL_get D keep r' h).1; omega)
    · omega
  · rw [compD_l1G D keep f1 f2 r' hr, rad, if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · exact hf1 _ (keepL_get D keep r' h).1
    · omega
  · rw [compD_l2G D keep f1 f2 r' hr, rad, if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · exact hf2 _ (keepL_get D keep r' h).1
    · omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
variable {D keep f1 f2}
lemma compD_valid (hD : InRange k n D) (hv : validD k D)
    (hf : ∀ r < D 0, keep r = true → ¬ (f1 r = 0 ∧ f2 r = 0)) : validD k (compD k D keep f1 f2) := by
  have hs := s_le hD
  intro r' hr
  rw [compD_zeroG]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [compD_siteG D keep f1 f2 r' hr, compD_l1G D keep f1 f2 r' hr, compD_l2G D keep f1 f2 r' hr]
    simp [show ¬ r' < (keepL D keep).length by omega]
  · rw [compD_l1G D keep f1 f2 r' hr, compD_l2G D keep f1 f2 r' hr, dif_pos h, dif_pos h]
    refine ⟨hf _ (keepL_get D keep r' h).1 (keepL_get D keep r' h).2, fun h1 => ?_⟩
    rw [compD_siteG D keep f1 f2 r' hr, compD_siteG D keep f1 f2 (r' + 1) (by
      have := keepL_length_le D keep; omega), dif_pos h, dif_pos h1]
    exact site_strict hv hs (keepL_strict D keep (Nat.lt_succ_self r') h1) (keepL_get D keep _ h1).1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
variable {D keep f1 f2}
lemma pairOf_compD_site (hn : 1 ≤ n) (hD : InRange k n D) (hv : validD k D) (hf1 : ∀ r < D 0, f1 r < 4)
    (hf2 : ∀ r < D 0, f2 r < 4) (hf : ∀ r < D 0, keep r = true → ¬ (f1 r = 0 ∧ f2 r = 0))
    (r : ℕ) (hr : r < D 0) (i : Fin n) (hi : (i : ℕ) = D (1 + r)) :
    (pairOf n k (compD k D keep f1 f2)).1 i = (if keep r then f4 (f1 r) else 0) ∧
    (pairOf n k (compD k D keep f1 f2)).2 i = (if keep r then f4 (f2 r) else 0) := by
  have hs := s_le hD
  have hC := compD_inRangeG (keep := keep) hn hD hf1 hf2
  have hCv := compD_valid hD hv hf
  by_cases hk : keep r = true
  · have hmem : r ∈ keepL D keep := mem_keepL.2 ⟨hr, hk⟩
    obtain ⟨r', hr', he⟩ := List.getElem_of_mem hmem
    have hrk : r' < k := by have := keepL_length_le D keep; omega
    have hsite : compD k D keep f1 f2 (1 + r') = D (1 + r) := by
      rw [compD_siteG D keep f1 f2 r' hrk, dif_pos hr', he]
    have h := pairOf_site hC hCv r' (by rw [compD_zeroG]; exact hr') i (by rw [hsite]; exact hi)
    rw [h.1, h.2, if_pos hk, if_pos hk]
    constructor
    · apply Fin.ext; simp only [L1, f4]; rw [compD_l1G D keep f1 f2 r' hrk, dif_pos hr', he]
    · apply Fin.ext; simp only [L2, f4]; rw [compD_l2G D keep f1 f2 r' hrk, dif_pos hr', he]
  · have hoff : ∀ r' < compD k D keep f1 f2 0, compD k D keep f1 f2 (1 + r') ≠ i := by
      intro r' hr' he
      rw [compD_zeroG] at hr'
      have hrk : r' < k := by have := keepL_length_le D keep; omega
      rw [compD_siteG D keep f1 f2 r' hrk, dif_pos hr'] at he
      have hg := keepL_get D keep r' hr'
      have := site_inj hv hs hg.1 hr (he.trans hi)
      rw [this] at hg; exact hk hg.2
    have h := pairOf_off (k := k) i hoff
    rw [h.1, h.2]; simp [hk]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
variable {D keep f1 f2}
lemma pairOf_compD_off (hD : InRange k n D) (i : Fin n) (hi : ∀ r < D 0, D (1 + r) ≠ i) :
    (pairOf n k (compD k D keep f1 f2)).1 i = 0 ∧ (pairOf n k (compD k D keep f1 f2)).2 i = 0 := by
  have hs := s_le hD
  apply pairOf_off
  intro r' hr' he
  rw [compD_zeroG] at hr'
  have hrk : r' < k := by have := keepL_length_le D keep; omega
  rw [compD_siteG D keep f1 f2 r' hrk, dif_pos hr'] at he
  exact hi _ (keepL_get D keep r' hr').1 he
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma pairOf_congrG {V V' : ℕ → ℕ} (hV : InRange k n V) (hv : validD k V) (hV' : InRange k n V')
    (hv' : validD k V') (h : ∀ i ≤ 3 * k, V i = V' i) : pairOf n k V = pairOf n k V' := by
  have hs := s_le hV
  have h0 : V 0 = V' 0 := h 0 (by omega)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · by_cases hex : ∃ r < V 0, V (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have a := pairOf_site hV hv r hr i he.symm
      have b := pairOf_site hV' hv' r (by omega) i (by rw [← h (1 + r) (by omega)]; exact he.symm)
      first
        | (rw [a.1, b.1]; apply Fin.ext; simp only [L1]; rw [h (1 + k + r) (by omega)])
        | (rw [a.2, b.2]; apply Fin.ext; simp only [L2]; rw [h (1 + 2 * k + r) (by omega)])
    · push Not at hex
      have a := pairOf_off (k := k) (D := V) i hex
      have b := pairOf_off (k := k) (D := V') i (fun r hr => by
        rw [← h (1 + r) (by omega)]; exact hex r (by omega))
      first | rw [a.1, b.1] | rw [a.2, b.2]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma oN_eq_iff (hn : 1 ≤ n) {V V' : ℕ → ℕ} (hV : InRange k n V) (hv : validD k V) (hV' : InRange k n V')
    (hv' : validD k V') : oN k n V = oN k n V' ↔ pairOf n k V = pairOf n k V' := by
  constructor
  · intro h
    exact pairOf_congrG hV hv hV' hv' (oval_inj k n (3 * k) V V' hV hV' h)
  · intro h
    exact oval_congr k n (3 * k) V V' (code_unique V V' hV hv hV' hv' h)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma l1Z_iffG {V : ℕ → ℕ} (hV : InRange k n V) (hv : validD k V) :
    l1Z k V = true ↔ (pairOf n k V).1 = 0 := by
  have hs := s_le hV
  unfold l1Z
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h; funext i
    by_cases hex : ∃ r < V 0, V (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      rw [(pairOf_site hV hv r hr i he.symm).1]
      apply Fin.ext; simp [L1, h r hr]
    · push Not at hex; exact (pairOf_off (k := k) i hex).1
  · intro h r hr
    have hlt : V (1 + r) < n := site_lt hV r (by omega)
    have := (pairOf_site hV hv r hr ⟨V (1 + r), hlt⟩ rfl).1
    rw [h] at this
    have := congrArg Fin.val this
    rw [L1_val hV r (by omega)] at this
    simpa using this.symm
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma l2Z_iffG {V : ℕ → ℕ} (hV : InRange k n V) (hv : validD k V) :
    l2Z k V = true ↔ (pairOf n k V).2 = 0 := by
  have hs := s_le hV
  unfold l2Z
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h; funext i
    by_cases hex : ∃ r < V 0, V (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      rw [(pairOf_site hV hv r hr i he.symm).2]
      apply Fin.ext; simp [L2, h r hr]
    · push Not at hex; exact (pairOf_off (k := k) i hex).2
  · intro h r hr
    have hlt : V (1 + r) < n := site_lt hV r (by omega)
    have := (pairOf_site hV hv r hr ⟨V (1 + r), hlt⟩ rfl).2
    rw [h] at this
    have := congrArg Fin.val this
    rw [L2_val hV r (by omega)] at this
    simpa using this.symm
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma bit_one_iff (u r : ℕ) : bit u r = 1 ↔ u.testBit r = true := by
  unfold bit; rw [Nat.testBit_eq_decide_div_mod_eq]; simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma bit_zero_or_one (u r : ℕ) : bit u r = 0 ∨ bit u r = 1 := by
  unfold bit; omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma f4_val (a : ℕ) (h : a < 4) : ((f4 a : Fin 4) : ℕ) = a := Nat.mod_eq_of_lt h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma L1_eq_f4 (D : ℕ → ℕ) (r : ℕ) : L1 k D r = f4 (D (1 + k + r)) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma L2_eq_f4 (D : ℕ → ℕ) (r : ℕ) : L2 k D r = f4 (D (1 + 2 * k + r)) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma mem_posSet_site (u r : ℕ) (hr : r < D 0) (i : Fin n) (hi : (i : ℕ) = D (1 + r)) :
    i ∈ posSet k n D u ↔ bit u r = 1 := by
  have hs := s_le hD
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r', hr', hb, he⟩
    rwa [site_inj hv hs hr hr' (hi.symm.trans he.symm)]
  · intro hb; exact ⟨r, hr, hb, hi.symm⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma not_mem_posSet_off (u : ℕ) (i : Fin n) (hi : ∀ r < D 0, D (1 + r) ≠ i) : i ∉ posSet k n D u := by
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  intro r hr _ he; exact hi r hr he
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma mem_supp_iff_site (i : Fin n) : i ∈ pairSupport (pairOf n k D) ↔ ∃ r < D 0, D (1 + r) = (i : ℕ) := by
  rw [supp_eq hD hv]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r, r.2, congrArg Fin.val hr⟩
  · rintro ⟨r, hr, he⟩; exact ⟨⟨r, hr⟩, Fin.ext he⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma posSet_subG (u : ℕ) : posSet k n D u ⊆ pairSupport (pairOf n k D) := by
  intro i hi
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨r, hr, -, he⟩ := hi
  exact (mem_supp_iff_site hD hv i).2 ⟨r, hr, he⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma restrD_hyps :
    (∀ r < D 0, D (1 + k + r) < 4) ∧ (∀ r < D 0, D (1 + 2 * k + r) < 4) ∧
    ∀ (keep : ℕ → Bool), ∀ r < D 0, keep r = true → ¬ (D (1 + k + r) = 0 ∧ D (1 + 2 * k + r) = 0) := by
  have hs := s_le hD
  exact ⟨fun r hr => l1_lt hD r (by omega), fun r hr => l2_lt hD r (by omega),
    fun _ r hr _ => ((hv r (by omega)).2 hr).1⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma restrD_inRange (hn : 1 ≤ n) (u : ℕ) : InRange k n (restrD k D u) :=
  compD_inRangeG hn hD (restrD_hyps hD hv).1 (restrD_hyps hD hv).2.1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma restrD_valid (u : ℕ) : validD k (restrD k D u) :=
  compD_valid hD hv ((restrD_hyps hD hv).2.2 _)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma pairOf_restrD (hn : 1 ≤ n) (u : ℕ) :
    pairOf n k (restrD k D u) = Urs.rpair (posSet k n D u) (pairOf n k D) := by
  obtain ⟨h1, h2, h3⟩ := restrD_hyps hD hv
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · simp only [Urs.rpair, restrict]
    by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have a := pairOf_compD_site (keep := fun r => bit u r == 1) hn hD hv h1 h2 (h3 _) r hr i he.symm
      have b := pairOf_site hD hv r hr i he.symm
      have m := mem_posSet_site hD hv u r hr i he.symm
      unfold restrD
      first
        | (rw [a.1, b.1, L1_eq_f4]; by_cases hb : bit u r = 1 <;> simp [hb, m])
        | (rw [a.2, b.2, L2_eq_f4]; by_cases hb : bit u r = 1 <;> simp [hb, m])
    · push Not at hex
      have a := pairOf_compD_off (k := k) (keep := fun r => bit u r == 1)
        (f1 := fun r => D (1 + k + r)) (f2 := fun r => D (1 + 2 * k + r)) hD i hex
      unfold restrD
      rw [if_neg (not_mem_posSet_off hD hv u i hex)]
      first | exact a.1 | exact a.2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma transD_props (hn : 1 ≤ n) (u : ℕ) (hz : (Urs.rpair (posSet k n D u) (pairOf n k D)).1 = 0) :
    let V := compD k D (fun r => bit u r == 1) (fun r => D (1 + 2 * k + r)) (fun _ => 0)
    InRange k n V ∧ validD k V ∧ pairOf n k V = (restrict (posSet k n D u) (pairOf n k D).2, 0) := by
  intro V
  have hs := s_le hD
  obtain ⟨h1, h2, h3⟩ := restrD_hyps hD hv
  have hk0 : ∀ r < D 0, (bit u r == 1) = true → D (1 + k + r) = 0 := by
    intro r hr hb
    have hb' : bit u r = 1 := by simpa using hb
    have hlt : D (1 + r) < n := site_lt hD r (by omega)
    have := congrFun hz ⟨D (1 + r), hlt⟩
    simp only [Urs.rpair, restrict] at this
    rw [if_pos ((mem_posSet_site hD hv u r hr _ rfl).2 hb'), (pairOf_site hD hv r hr _ rfl).1] at this
    have := congrArg Fin.val this
    rw [L1_val hD r (by omega)] at this
    simpa using this
  have hf : ∀ r < D 0, (bit u r == 1) = true → ¬ (D (1 + 2 * k + r) = 0 ∧ (fun _ => 0) r = 0) := by
    rintro r hr hb ⟨ha, -⟩
    exact h3 (fun r => bit u r == 1) r hr hb ⟨hk0 r hr hb, ha⟩
  refine ⟨compD_inRangeG hn hD h2 (fun _ _ => by norm_num), compD_valid hD hv hf, ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [restrict]
    by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have a := pairOf_compD_site (keep := fun r => bit u r == 1) hn hD hv h2 (fun _ _ => by norm_num) hf r hr
        i he.symm
      have b := pairOf_site hD hv r hr i he.symm
      have m := mem_posSet_site hD hv u r hr i he.symm
      rw [a.1, b.2, L2_eq_f4]; by_cases hb : bit u r = 1 <;> simp [hb, m]
    · push Not at hex
      have a := pairOf_compD_off (k := k) (keep := fun r => bit u r == 1)
        (f1 := fun r => D (1 + 2 * k + r)) (f2 := fun _ => 0) hD i hex
      rw [if_neg (not_mem_posSet_off hD hv u i hex)]; exact a.1
  · show (pairOf n k V).2 i = 0
    by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have a := pairOf_compD_site (keep := fun r => bit u r == 1) hn hD hv h2 (fun _ _ => by norm_num) hf r hr
        i he.symm
      rw [a.2]; split_ifs <;> rfl
    · push Not at hex
      exact (pairOf_compD_off (k := k) (keep := fun r => bit u r == 1)
        (f1 := fun r => D (1 + 2 * k + r)) (f2 := fun _ => 0) hD i hex).2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma xD_props (hn : 1 ≤ n) :
    let m : ℕ → ℕ := fun r => lmN (D (1 + k + r)) (D (1 + 2 * k + r))
    let V := compD k D (fun r => m r != 0) m (fun _ => 0)
    InRange k n V ∧ validD k V ∧ pairOf n k V = (pauliProd (pairOf n k D).1 (pairOf n k D).2, 0) := by
  intro m V
  have hm4 : ∀ r < D 0, m r < 4 := fun r _ => (letterMul _ _).2
  have hf : ∀ r < D 0, (m r != 0) = true → ¬ (m r = 0 ∧ (fun _ => 0) r = 0) := by
    rintro r _ hb ⟨ha, -⟩; simp [ha] at hb
  refine ⟨compD_inRangeG hn hD hm4 (fun _ _ => by norm_num), compD_valid hD hv hf, ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have a := pairOf_compD_site (keep := fun r => m r != 0) hn hD hv hm4 (fun _ _ => by norm_num) hf r hr
        i he.symm
      have b := pairOf_site hD hv r hr i he.symm
      rw [a.1]
      show _ = letterMul ((pairOf n k D).1 i) ((pairOf n k D).2 i)
      rw [b.1, b.2, L1_eq_f4, L2_eq_f4]
      have e : f4 (m r) = letterMul (f4 (D (1 + k + r))) (f4 (D (1 + 2 * k + r))) := by
        apply Fin.ext; rw [f4_val _ (hm4 r hr)]; rfl
      by_cases h0 : m r = 0
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, if_false]
        apply Fin.ext; rw [← e, f4_val _ (hm4 r hr), h0]; rfl
      · simp only [show (m r != 0) = true by simpa using h0, if_true]; exact e
    · push Not at hex
      have a := pairOf_compD_off (k := k) (keep := fun r => m r != 0) (f1 := m) (f2 := fun _ => 0) hD i hex
      have b := pairOf_off (k := k) i hex
      rw [a.1]; show (0 : Fin 4) = letterMul ((pairOf n k D).1 i) ((pairOf n k D).2 i)
      rw [b.1, b.2]; rfl
  · show (pairOf n k V).2 i = 0
    by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have a := pairOf_compD_site (keep := fun r => m r != 0) hn hD hv hm4 (fun _ _ => by norm_num) hf r hr
        i he.symm
      rw [a.2]; split_ifs <;> rfl
    · push Not at hex
      exact (pairOf_compD_off (k := k) (keep := fun r => m r != 0) (f1 := m) (f2 := fun _ => 0) hD i hex).2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma eqOut_iff (u : ℕ) : eqOut k D u = true ↔
    ∀ i ∉ posSet k n D u, (pairOf n k D).1 i = (pairOf n k D).2 i := by
  have hs := s_le hD
  unfold eqOut
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h i hi
    by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      have b := pairOf_site hD hv r hr i he.symm
      have m := mem_posSet_site hD hv u r hr i he.symm
      rcases h r hr with h1 | h1
      · exact absurd (m.2 h1) hi
      · rw [b.1, b.2, L1_eq_f4, L2_eq_f4, h1]
    · push Not at hex
      have b := pairOf_off (k := k) i hex
      rw [b.1, b.2]
  · intro h r hr
    rcases bit_zero_or_one u r with hb | hb
    · right
      have hlt : D (1 + r) < n := site_lt hD r (by omega)
      have hni : (⟨D (1 + r), hlt⟩ : Fin n) ∉ posSet k n D u := by
        rw [mem_posSet_site hD hv u r hr _ rfl]; omega
      have := h _ hni
      rw [(pairOf_site hD hv r hr _ rfl).1, (pairOf_site hD hv r hr _ rfl).2] at this
      have := congrArg Fin.val this
      rwa [L1_val hD r (by omega), L2_val hD r (by omega)] at this
    · left; exact hb
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma sum_masks {M : Type*} [AddCommMonoid M] (F : Finset (Fin n) → M) :
    ∑ w ∈ Finset.range (2 ^ D 0), F (posSet k n D w) =
      ∑ W ∈ (pairSupport (pairOf n k D)).powerset, F W := by
  have hs := s_le hD
  apply Finset.sum_nbij (posSet k n D)
  · intro w _; exact Finset.mem_powerset.2 (posSet_subG hD hv w)
  · intro w hw w' hw' he
    simp only [Finset.coe_range, Set.mem_Iio] at hw hw'
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < D 0
    · have hlt : D (1 + r) < n := site_lt hD r (by omega)
      have h1 := mem_posSet_site hD hv w r hr (⟨D (1 + r), hlt⟩ : Fin n) rfl
      have h2 := mem_posSet_site hD hv w' r hr (⟨D (1 + r), hlt⟩ : Fin n) rfl
      rw [he] at h1
      have : (w.testBit r = true) ↔ (w'.testBit r = true) := by
        rw [← bit_one_iff, ← bit_one_iff, ← h1, h2]
      cases hw1 : w.testBit r <;> cases hw2 : w'.testBit r <;> simp_all
    · push Not at hr
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) hr)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw' (Nat.pow_le_pow_right (by norm_num) hr))]
  · intro W hW
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hW
    classical
    set R : Finset ℕ := (Finset.range (D 0)).filter (fun r => ∃ i ∈ W, (i : ℕ) = D (1 + r)) with hR
    set w : ℕ := ∑ r ∈ R, 2 ^ r with hw
    have htb : ∀ r, w.testBit r = true ↔ r ∈ R := by
      intro r
      rw [← Nat.mem_bitIndices, ← List.mem_toFinset, hw, Finset.toFinset_bitIndices_sum_two_pow]
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio]
      rw [hw]; exact Nat.geomSum_lt (le_refl 2) (fun r hr => by
        rw [hR, Finset.mem_filter, Finset.mem_range] at hr; exact hr.1)
    · ext i
      constructor
      · intro hi
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨r, hr, hb, he⟩ := hi
        have := (htb r).1 ((bit_one_iff w r).1 hb)
        rw [hR, Finset.mem_filter] at this
        obtain ⟨i', hi', he'⟩ := this.2
        have : i' = i := Fin.ext (he'.trans he)
        rwa [← this]
      · intro hi
        obtain ⟨r, hr, he⟩ := (mem_supp_iff_site hD hv i).1 (hW hi)
        refine (mem_posSet_site hD hv w r hr i he.symm).2 ((bit_one_iff w r).2 ((htb r).2 ?_))
        rw [hR, Finset.mem_filter, Finset.mem_range]
        exact ⟨hr, i, hi, he.symm⟩
  · intro w _; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma list_sum_one (a : ℕ) (c : ℂ) (j : ℕ) (z : ℂ) :
    ([(a, c)].map fun pc : ℕ × ℂ => if pc.1 = j then pc.2 * z else 0).sum = (if a = j then c else 0) * z := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs <;> simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D DP : ℕ → ℕ} (hn : 1 ≤ n) (hD : InRange k n D) (hv : validD k D)
  (hDP : InRange k n DP) (hvP : validD k DP)
include hn hD hv hDP hvP
lemma pushW_col (w : ℕ) (z : ℂ) :
    ((pushW k n D w).map fun pc => if pc.1 = oN k n DP then pc.2 * z else 0).sum =
      cW (pairOf n k D) (pairOf n k DP) (posSet k n D w) * z := by
  classical
  have hRi := restrD_inRange hD hv hn w
  have hRv := restrD_valid hD hv w
  have hR := pairOf_restrD hD hv hn w
  have hWsub := posSet_subG hD hv w
  have hRc : restrD k D w 0 = (posSet k n D w).card := by
    rw [← card_pairOf hRi hRv, hR, Urs.pairSupport_rpair, Finset.inter_eq_right.2 hWsub]
  have hDc : D 0 = (pairSupport (pairOf n k D)).card := (card_pairOf hD hv).symm
  unfold pushW cW sgW
  by_cases he : eqOut k D w = true
  · rw [if_pos ((eqOut_iff hD hv w).1 he)]
    by_cases hl : l1Z k (restrD k D w) = true
    · have hz : (Urs.rpair (posSet k n D w) (pairOf n k D)).1 = 0 := by
        rw [← hR]; exact (l1Z_iffG hRi hRv).1 hl
      rw [if_neg (not_not.2 hz)]
      by_cases h0 : restrD k D w 0 = 0
      · have hW : posSet k n D w = ∅ := Finset.card_eq_zero.1 (hRc ▸ h0)
        simp [he, hl, h0, hW]
      · have hW : posSet k n D w ≠ ∅ := fun h => h0 (by rw [hRc, h, Finset.card_empty])
        obtain ⟨hVi, hVv, hVp⟩ := transD_props hD hv hn w hz
        rw [if_neg hW]
        simp only [he, hl, h0, Bool.not_true, Bool.false_eq_true, if_false]
        rw [list_sum_one]
        by_cases hq : (restrict (posSet k n D w) (pairOf n k D).2, (0 : Pauli n)) = pairOf n k DP
        · rw [if_pos ((oN_eq_iff hn hVi hVv hDP hvP).2 (hVp.trans hq)), if_pos hq, hDc, hRc]
        · rw [if_neg (fun h => hq (hVp.symm.trans ((oN_eq_iff hn hVi hVv hDP hvP).1 h))), if_neg hq]
    · have hz : (Urs.rpair (posSet k n D w) (pairOf n k D)).1 ≠ 0 := by
        rw [← hR]; exact fun h => hl ((l1Z_iffG hRi hRv).2 h)
      rw [if_pos hz]
      simp only [he, hl, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]
      rw [list_sum_one]
      have hc : ((l2Z k (restrD k D w) && restrD k D w 0 == D 0) = true) ↔
          ((Urs.rpair (posSet k n D w) (pairOf n k D)).2 = 0 ∧
            (posSet k n D w).card = (pairSupport (pairOf n k D)).card) := by
        rw [Bool.and_eq_true, beq_iff_eq, l2Z_iffG hRi hRv, hR, hRc, hDc]
      by_cases hq : Urs.rpair (posSet k n D w) (pairOf n k D) = pairOf n k DP
      · rw [if_pos ((oN_eq_iff hn hRi hRv hDP hvP).2 (hR.trans hq)), if_pos hq]
        by_cases hcc : (l2Z k (restrD k D w) && restrD k D w 0 == D 0) = true
        · rw [if_pos hcc, if_pos (hc.1 hcc)]
        · rw [if_neg hcc, if_neg (fun h => hcc (hc.2 h)), hDc, hRc]
      · rw [if_neg (fun h => hq (hR.symm.trans ((oN_eq_iff hn hRi hRv hDP hvP).1 h))), if_neg hq]
  · rw [if_neg (fun h => he ((eqOut_iff hD hv w).2 h))]
    simp [he]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D DP : ℕ → ℕ} (hn : 1 ≤ n) (hD : InRange k n D) (hv : validD k D)
  (hDP : InRange k n DP) (hvP : validD k DP)
include hn hD hv hDP hvP
lemma pushX_col (z : ℂ) :
    ((pushX k n D).map fun pc => if pc.1 = oN k n DP then pc.2 * z else 0).sum =
      cX (pairOf n k D) (pairOf n k DP) * z := by
  classical
  have hs := s_le hD
  have h2 := l2Z_iffG hD hv
  unfold l2Z at h2
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h2
  have hany : ((List.range (D 0)).any (fun r => D (1 + 2 * k + r) != 0) = true) ↔ (pairOf n k D).2 ≠ 0 := by
    rw [ne_eq, ← h2]; simp
  have hall : ((List.range (D 0)).all (fun r => D (1 + k + r) == 0 || D (1 + k + r) != D (1 + 2 * k + r))
      = true) ↔ ∀ i, (pairOf n k D).1 i ≠ 0 → (pairOf n k D).1 i ≠ (pairOf n k D).2 i := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    constructor
    · intro h i hi
      by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
      · obtain ⟨r, hr, he⟩ := hex
        have b := pairOf_site hD hv r hr i he.symm
        rw [b.1] at hi; rw [b.1, b.2]
        intro hq; have := congrArg Fin.val hq
        rw [L1_val hD r (by omega), L2_val hD r (by omega)] at this
        rcases h r hr with h' | h'
        · apply hi; apply Fin.ext; rw [L1_val hD r (by omega), h']; rfl
        · exact h' this
      · push Not at hex
        exact absurd (pairOf_off (k := k) i hex).1 hi
    · intro h r hr
      have hlt : D (1 + r) < n := site_lt hD r (by omega)
      have b := pairOf_site hD hv r hr ⟨D (1 + r), hlt⟩ rfl
      by_cases h0 : D (1 + k + r) = 0
      · left; exact h0
      · right
        have hne : (pairOf n k D).1 ⟨D (1 + r), hlt⟩ ≠ 0 := by
          rw [b.1]; intro h'; apply h0; rw [← L1_val hD r (by omega), h']; rfl
        have := h _ hne
        rw [b.1, b.2] at this
        intro he; apply this; apply Fin.ext; rw [L1_val hD r (by omega), L2_val hD r (by omega), he]
  obtain ⟨hVi, hVv, hVp⟩ := xD_props hD hv hn
  have hphase : Complex.I ^ (∑ r ∈ Finset.range (D 0),
      phN (lmN (D (1 + k + r)) (D (1 + 2 * k + r))) (D (1 + k + r))) = pauliPhase (pauliProd (pairOf n k D).1 (pairOf n k D).2) (pairOf n k D).1 := by
    rw [← Finset.prod_pow_eq_pow_sum]
    unfold pauliPhase
    rw [← Finset.prod_subset (Finset.subset_univ (pairSupport (pairOf n k D))) (fun i _ hi => by
      rw [mem_pairSupport] at hi; push Not at hi
      simp only [pauliProd, hi.1, hi.2]; rfl)]
    rw [supp_eq hD hv, Finset.prod_map,
      ← Fin.prod_univ_eq_prod_range (fun r => Complex.I ^ phN (lmN (D (1 + k + r)) (D (1 + 2 * k + r)))
        (D (1 + k + r))) (D 0)]
    apply Finset.prod_congr rfl
    intro r _
    have b := pairOf_site hD hv r r.2 (sigE hD hv r) rfl
    simp only [pauliProd]
    rw [b.1, b.2, L1_eq_f4, L2_eq_f4, A1.letterPhase_eq]
    unfold phN
    congr 2
    apply Fin.ext
    show ((letterMul (f4 (D (1 + k + r))) (f4 (D (1 + 2 * k + r))) : Fin 4) : ℕ) % 4 = _
    exact Nat.mod_eq_of_lt (letterMul _ _).2
  unfold pushX cX
  by_cases hc : (pairOf n k D).2 ≠ 0 ∧ (∀ i, (pairOf n k D).1 i ≠ 0 → (pairOf n k D).1 i ≠ (pairOf n k D).2 i)
  · have hb : ((List.range (D 0)).any (fun r => D (1 + 2 * k + r) != 0) &&
        (List.range (D 0)).all (fun r => D (1 + k + r) == 0 || D (1 + k + r) != D (1 + 2 * k + r))) = true := by
      rw [Bool.and_eq_true, hany, hall]; exact hc
    simp only [hb, if_true]
    rw [list_sum_one, hphase]
    by_cases hq : (pauliProd (pairOf n k D).1 (pairOf n k D).2, (0 : Pauli n)) = pairOf n k DP
    · rw [if_pos ((oN_eq_iff hn hVi hVv hDP hvP).2 (hVp.trans hq)), if_pos ⟨hc.1, hc.2, hq⟩]
    · rw [if_neg (fun h => hq (hVp.symm.trans ((oN_eq_iff hn hVi hVv hDP hvP).1 h))),
        if_neg (fun h => hq h.2.2)]
  · have hb : ¬ ((List.range (D 0)).any (fun r => D (1 + 2 * k + r) != 0) &&
        (List.range (D 0)).all (fun r => D (1 + k + r) == 0 || D (1 + k + r) != D (1 + 2 * k + r))) = true := by
      rw [Bool.and_eq_true, hany, hall]; exact hc
    simp only [hb, if_false]
    rw [if_neg Bool.false_ne_true, List.map_nil, List.sum_nil,
      if_neg (show ¬ (_ ∧ _ ∧ _) from fun h => hc ⟨h.1, h.2.1⟩), zero_mul]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lm_xor1 (x y z : Fin 4) : letterMul x y = z ↔ y = letterMul z x := by
  revert x y z; decide
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lm_self (x y : Fin 4) : letterMul x y = x ↔ y = 0 := by
  revert x y; decide
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lm_ne0 (x y : Fin 4) : letterMul x y ≠ 0 ↔ x ≠ y := by
  revert x y; decide
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rpair_self (Q : Pauli n × Pauli n) : Urs.rpair (pairSupport Q) Q = Q := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · show (if i ∈ pairSupport Q then _ else 0) = _
    split_ifs with h
    · rfl
    · rw [mem_pairSupport] at h; push Not at h; first | exact h.1.symm | exact h.2.symm
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma conf_iff (Q P : Pauli n × Pauli n) :
    confuses Q P ↔ (∀ i ∉ pairSupport P, Q.1 i = Q.2 i) ∧ Urs.rpair (pairSupport P) Q = P := by
  unfold confuses
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, Prod.ext h1 h2⟩
    have := congrFun h3 i
    simpa [restrict, hi] using this
  · rintro ⟨h, hr⟩
    refine ⟨congrArg Prod.fst hr, congrArg Prod.snd hr, funext fun i => ?_⟩
    simp only [restrict, Finset.mem_compl]
    split_ifs with hi <;> first | rfl | exact h i hi
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma cW_ne {Q P : Pauli n × Pauli n} {W : Finset (Fin n)} (h : cW Q P W ≠ 0) :
    pairSupport P ⊆ pairSupport Q ∩ W ∧ (W ⊆ pairSupport Q → W = pairSupport P) := by
  classical
  unfold cW at h
  by_cases he : ∀ i ∉ W, Q.1 i = Q.2 i
  swap
  · rw [if_neg he] at h; exact absurd rfl h
  rw [if_pos he] at h
  by_cases h1 : (Urs.rpair W Q).1 ≠ 0
  · rw [if_pos h1] at h
    by_cases hr : Urs.rpair W Q = P
    · have e : pairSupport P = pairSupport Q ∩ W := by rw [← hr, Urs.pairSupport_rpair]
      exact ⟨e.le, fun hW => by rw [e, Finset.inter_eq_right.2 hW]⟩
    · rw [if_neg hr] at h; exact absurd rfl h
  · rw [if_neg h1] at h
    have h1' : ∀ i ∈ W, Q.1 i = 0 := fun i hi => by
      have := congrFun (not_not.1 h1) i
      simpa [Urs.rpair, restrict, hi] using this
    by_cases hW0 : W = ∅
    · rw [if_pos hW0] at h; exact absurd rfl h
    rw [if_neg hW0] at h
    by_cases hr : (restrict W Q.2, (0 : Pauli n)) = P
    · have e : pairSupport P = support Q.2 ∩ W := by
        rw [← hr]; ext i
        by_cases hi : i ∈ W <;> simp [pairSupport, support, restrict, hi]
      refine ⟨?_, fun hW => ?_⟩
      · intro i hi
        rw [e, Finset.mem_inter] at hi
        rw [Finset.mem_inter]
        exact ⟨by simp only [pairSupport]; exact Finset.mem_union_right _ hi.1, hi.2⟩
      · rw [e]; ext i; constructor
        · intro hi
          refine Finset.mem_inter.2 ⟨?_, hi⟩
          have := (mem_pairSupport i).1 (hW hi)
          rw [h1' i hi] at this
          simp only [ne_eq, not_true_eq_false, false_or] at this
          simpa [support] using this
        · intro hi; exact (Finset.mem_inter.1 hi).2
    · rw [if_neg hr] at h; exact absurd rfl h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma sum_cW (Q P : Pauli n × Pauli n) :
    ∑ W ∈ (pairSupport Q).powerset, cW Q P W = cW Q P (pairSupport P) := by
  apply Finset.sum_eq_single
  · intro W hW hne; by_contra h; exact hne ((cW_ne h).2 (Finset.mem_powerset.1 hW))
  · intro hn; by_contra h; apply hn; rw [Finset.mem_powerset]
    exact (cW_ne h).1.trans Finset.inter_subset_left
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem col_eq (a b : Idx n k) :
    cW b.1 a.1 (pairSupport a.1) + cX b.1 a.1 = Vmat n k a b := by
  classical
  obtain ⟨P, hP1, hPk⟩ := a
  obtain ⟨Q, hQ1, hQk⟩ := b
  unfold Vmat
  dsimp only
  set S := pairSupport P with hS
  have F1 : Urs.rpair S Q = P → S ⊆ pairSupport Q := by
    intro h
    have := Urs.pairSupport_rpair S Q
    rw [h, ← hS] at this
    rw [this]; exact Finset.inter_subset_left
  by_cases hP2 : P.2 ≠ 0
  · rw [if_pos hP2]
    have hcX : cX Q P = 0 := by
      unfold cX
      rw [if_neg (show ¬ ((Q.2 ≠ 0 ∧ (∀ i, Q.1 i ≠ 0 → Q.1 i ≠ Q.2 i) ∧
        (pauliProd Q.1 Q.2, (0 : Pauli n)) = P)) from fun h => hP2 (by rw [← h.2.2]))]
    rw [hcX, add_zero]
    unfold cW sgW
    by_cases he : ∀ i ∉ S, Q.1 i = Q.2 i
    · rw [if_pos he]
      by_cases hr : Urs.rpair S Q = P
      · have h1 : (Urs.rpair S Q).1 ≠ 0 := by rw [hr]; exact hP1
        rw [if_pos h1, if_pos hr,
          if_neg (show ¬ ((Urs.rpair S Q).2 = 0 ∧ S.card = (pairSupport Q).card) from
            fun h => hP2 (by rw [← hr]; exact h.1)),
          if_pos ((conf_iff Q P).2 ⟨he, hr⟩)]
      · have hne : (restrict S Q.2, (0 : Pauli n)) ≠ P := fun h => hP2 (by rw [← h])
        rw [if_neg (show ¬ confuses Q P from fun h => hr ((conf_iff Q P).1 h).2)]
        simp only [hr, hne, if_false]
        split_ifs <;> rfl
    · rw [if_neg he, if_neg (show ¬ confuses Q P from fun h => he ((conf_iff Q P).1 h).1)]
  · have hP2 : P.2 = 0 := not_not.1 hP2
    rw [if_neg (not_not.2 hP2)]
    have hS0 : pairSupport ((0 : Pauli n), P.1) = S := by
      rw [hS]; ext i; simp [pairSupport, support, hP2]
    have hconf0 : confuses Q (0, P.1) ↔
        (∀ i ∉ S, Q.1 i = Q.2 i) ∧ restrict S Q.1 = 0 ∧ restrict S Q.2 = P.1 := by
      rw [conf_iff, hS0]
      constructor
      · rintro ⟨h, hr⟩; exact ⟨h, congrArg Prod.fst hr, congrArg Prod.snd hr⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, Prod.ext h1 h2⟩
    
    have hcX : cX Q P = (if support Q.1 ⊆ support P.1 ∧ Q.1 ≠ 0 ∧ Q.1 ≠ P.1 ∧ Q.2 = pauliProd P.1 Q.1
        then star (pauliPhase P.1 Q.1) else 0) := by
      unfold cX
      have hpe : (pauliProd Q.1 Q.2, (0 : Pauli n)) = P ↔ Q.2 = pauliProd P.1 Q.1 := by
        constructor
        · intro h; funext i
          exact (lm_xor1 _ _ _).1 (congrFun (congrArg Prod.fst h) i)
        · intro h
          exact Prod.ext (funext fun i => (lm_xor1 _ _ _).2 (congrFun h i)) hP2.symm
      by_cases hq : Q.2 = pauliProd P.1 Q.1
      · have hpp : pauliProd Q.1 Q.2 = P.1 := funext fun i => (lm_xor1 _ _ _).2 (congrFun hq i)
        have c1 : Q.2 ≠ 0 ↔ Q.1 ≠ P.1 := by
          rw [← hpp]; constructor
          · intro h he; apply h; funext i
            exact (lm_self _ _).1 (congrFun he i).symm
          · intro h he; apply h; funext i
            have h0 : Q.2 i = 0 := congrFun he i
            show Q.1 i = letterMul (Q.1 i) (Q.2 i)
            rw [h0]; exact ((lm_self _ _).2 rfl).symm
        have c2 : (∀ i, Q.1 i ≠ 0 → Q.1 i ≠ Q.2 i) ↔ support Q.1 ⊆ support P.1 := by
          constructor
          · intro h i hi
            simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [← congrFun hpp i]; exact (lm_ne0 _ _).2 (h i hi)
          · intro h i hi
            have := h (by simpa [support] using hi)
            simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at this
            rw [← congrFun hpp i] at this
            exact (lm_ne0 _ _).1 this
        by_cases hL : Q.2 ≠ 0 ∧ (∀ i, Q.1 i ≠ 0 → Q.1 i ≠ Q.2 i) ∧ (pauliProd Q.1 Q.2, (0 : Pauli n)) = P
        · rw [if_pos hL, if_pos ⟨c2.1 hL.2.1, hQ1, c1.1 hL.1, hq⟩, hpp]
        · rw [if_neg hL, if_neg (fun h => hL ⟨c1.2 h.2.2.1, c2.2 h.1, hpe.2 hq⟩)]
      · rw [if_neg (fun h => hq (hpe.1 h.2.2)), if_neg (fun h => hq h.2.2.2)]
    
    have hcW : cW Q P S = (if Q = P then 2 else 0) +
        (if confuses Q P ∧ Q ≠ P then ((-1 : ℂ) ^ ((pairSupport Q).card - S.card)) else 0) -
        (if confuses Q (0, P.1) ∧ Q ≠ (0, P.1) then ((-1 : ℂ) ^ ((pairSupport Q).card - S.card)) else 0) := by
      unfold cW sgW
      by_cases he : ∀ i ∉ S, Q.1 i = Q.2 i
      · rw [if_pos he]
        by_cases h1 : (Urs.rpair S Q).1 ≠ 0
        · rw [if_pos h1]
          have hc0 : ¬ confuses Q (0, P.1) := fun h => h1 (hconf0.1 h).2.1
          rw [if_neg (show ¬ (confuses Q (0, P.1) ∧ Q ≠ (0, P.1)) from fun h => hc0 h.1)]
          by_cases hr : Urs.rpair S Q = P
          · have hconf := (conf_iff Q P).2 ⟨he, hr⟩
            have hSsub : S ⊆ pairSupport Q := F1 hr
            rw [if_pos hr]
            by_cases hcard : S.card = (pairSupport Q).card
            · have hSeq : S = pairSupport Q := Finset.eq_of_subset_of_card_le hSsub (by rw [hcard])
              have hQP : Q = P := by rw [← hr, hSeq, rpair_self]
              rw [if_pos (show (Urs.rpair S Q).2 = 0 ∧ S.card = (pairSupport Q).card from
                ⟨by rw [hr]; exact hP2, hcard⟩), if_pos hQP,
                if_neg (show ¬ (confuses Q P ∧ Q ≠ P) from fun h => h.2 hQP)]; ring
            · have hQP : Q ≠ P := fun h => hcard (by rw [hS, ← h])
              rw [if_neg (show ¬ ((Urs.rpair S Q).2 = 0 ∧ S.card = (pairSupport Q).card) from
                fun h => hcard h.2), if_neg hQP,
                if_pos (show confuses Q P ∧ Q ≠ P from ⟨hconf, hQP⟩)]; ring
          · have hQP : Q ≠ P := fun h => hr (by rw [hS, h, rpair_self])
            rw [if_neg hr, if_neg hQP,
              if_neg (show ¬ (confuses Q P ∧ Q ≠ P) from fun h => hr ((conf_iff Q P).1 h.1).2)]; ring
        · rw [if_neg h1]
          have h1' : (Urs.rpair S Q).1 = 0 := not_not.1 h1
          have hSne : S ≠ ∅ := by
            intro h0
            apply hP1; funext i
            by_contra hi
            have : i ∈ S := by rw [hS, mem_pairSupport]; exact Or.inl hi
            rw [h0] at this; exact absurd this (Finset.notMem_empty i)
          rw [if_neg hSne]
          have hQP : Q ≠ P := fun h => h1 (by rw [h, hS, rpair_self]; exact hP1)
          have hnc : ¬ confuses Q P := fun h => hP1 (by
            have := ((conf_iff Q P).1 h).2
            rw [← this]; exact h1')
          rw [if_neg (show ¬ (confuses Q P ∧ Q ≠ P) from fun h => hnc h.1), if_neg hQP]
          have hpe : (restrict S Q.2, (0 : Pauli n)) = P ↔ confuses Q (0, P.1) ∧ Q ≠ (0, P.1) := by
            constructor
            · intro h
              exact ⟨hconf0.2 ⟨he, h1', congrArg Prod.fst h⟩, fun h' => hQ1 (by rw [h'])⟩
            · intro h; exact Prod.ext (hconf0.1 h.1).2.2 hP2.symm
          by_cases hh : (restrict S Q.2, (0 : Pauli n)) = P
          · rw [if_pos hh, if_pos (hpe.1 hh)]; ring
          · rw [if_neg hh, if_neg (show ¬ (confuses Q (0, P.1) ∧ Q ≠ (0, P.1)) from fun h => hh (hpe.2 h))]
            ring
      · rw [if_neg he]
        have hQP : Q ≠ P := fun h => he (fun i hi => by
          have : P.1 i = 0 ∧ P.2 i = 0 := by
            rw [hS, mem_pairSupport] at hi; push Not at hi; exact hi
          rw [h, this.1, this.2])
        rw [if_neg hQP, if_neg (show ¬ (confuses Q P ∧ Q ≠ P) from fun h => he ((conf_iff Q P).1 h.1).1),
          if_neg (show ¬ (confuses Q (0, P.1) ∧ Q ≠ (0, P.1)) from fun h => he (hconf0.1 h.1).1)]; ring
    rw [hcW, hcX]; ring
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem col_sum_eq (a b : Idx n k) :
    ∑ W ∈ (pairSupport b.1).powerset, cW b.1 a.1 W + cX b.1 a.1 = Vmat n k a b := by
  rw [sum_cW, col_eq]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {k n : ℕ}
lemma sum_map_flatMap (L : List ℕ) (f : ℕ → List (ℕ × ℂ)) (g : ℕ × ℂ → ℂ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {k n : ℕ}
lemma list_range_sum (N : ℕ) (h : ℕ → ℂ) : ((List.range N).map h).sum = ∑ w ∈ Finset.range N, h w := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, Finset.sum_range_succ, ih]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {k n : ℕ}
lemma idx_of {D : ℕ → ℕ} (hD : InRange k n D) (hb : isIdxD k D) :
    (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k := by
  obtain ⟨hv, hs, r, hr, hne⟩ := hb
  refine ⟨fun h0 => hne ?_, by rw [card_pairOf hD hv]; exact hs⟩
  have hlt := site_lt hD r (by omega)
  have b := pairOf_site hD hv r hr ⟨D (1 + r), hlt⟩ rfl
  have h1 : (pairOf n k D).1 ⟨D (1 + r), hlt⟩ = 0 := by rw [h0]; rfl
  rw [b.1] at h1
  have := congrArg Fin.val h1
  rw [L1_val hD r (by omega)] at this
  simpa using this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {k n : ℕ}
lemma isIdx_of {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) (h1 : (pairOf n k D).1 ≠ 0) :
    isIdxD k D := by
  have hs := s_le hD
  refine ⟨hv, hs, ?_⟩
  by_contra hcon
  push Not at hcon
  apply h1; funext i
  by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
  · obtain ⟨r, hr, he⟩ := hex
    rw [(pairOf_site hD hv r hr i he.symm).1]
    apply Fin.ext
    rw [L1_val hD r (by omega), hcon r hr]; rfl
  · push Not at hex
    exact (pairOf_off (k := k) i hex).1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {k n : ℕ}
lemma validD_congrG {D E : ℕ → ℕ} (h : ∀ i ≤ 3 * k, D i = E i) (hv : validD k D) : validD k E := by
  intro r hr
  have h0 := h 0 (by omega)
  have h1 := h (1 + r) (by omega)
  have h2 := h (1 + k + r) (by omega)
  have h3 := h (1 + 2 * k + r) (by omega)
  have h4 := h (1 + (r + 1)) (by omega)
  obtain ⟨A, B⟩ := hv r hr
  refine ⟨fun hle => ?_, fun hlt => ⟨?_, fun hlt2 => ?_⟩⟩
  · rw [← h0] at hle; rw [← h1, ← h2, ← h3]; exact A hle
  · rw [← h0] at hlt; rw [← h2, ← h3]; exact (B hlt).1
  · rw [← h0] at hlt hlt2; rw [← h1, ← h4]; exact (B hlt).2 hlt2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {k n : ℕ}
lemma push_record (hn : 1 ≤ n) {D DP : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
    (hDP : InRange k n DP) (hvP : validD k DP)
    (hQ : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k)
    (hP : (pairOf n k DP).1 ≠ 0 ∧ (pairSupport (pairOf n k DP)).card ≤ k) (z : ℂ) :
    ((pushAll k n D).map fun pc => if pc.1 = oN k n DP then pc.2 * z else 0).sum =
      Vmat n k ⟨pairOf n k DP, hP⟩ ⟨pairOf n k D, hQ⟩ * z := by
  unfold pushAll
  rw [List.map_append, List.sum_append, sum_map_flatMap, list_range_sum,
    Finset.sum_congr rfl (fun w _ => pushW_col hn hD hv hDP hvP w z), ← Finset.sum_mul,
    sum_masks hD hv (cW (pairOf n k D) (pairOf n k DP)), pushX_col hn hD hv hDP hvP z, ← add_mul,
    ← col_sum_eq ⟨pairOf n k DP, hP⟩ ⟨pairOf n k D, hQ⟩]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {k n : ℕ}
theorem Wspec_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (Z : ℕ → ℂ) (Z' : Idx n k → ℂ)
    (hZ : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, Z (oN k n D) = Z' ⟨pairOf n k D, h⟩)
    (j : ℕ) (hj : j < Kc k n) (h : isIdxD k (Dseq k n j)) (a : Idx n k) (ha : a.1 = pairOf n k (Dseq k n j)) :
    Wspec k n Z j = (Vmat n k).mulVec Z' a := by
  classical
  have hDPi := Dseq_inRange k n hn j
  have hDPv : validD k (Dseq k n j) := h.1
  have hjv : oN k n (Dseq k n j) = j := Dseq_val k n hn j hj
  unfold Wspec
  rw [← Finset.sum_filter]
  show _ = ∑ c, Vmat n k a c * Z' c
  obtain ⟨P, hP⟩ := a
  simp only at ha
  subst ha
  apply Finset.sum_bij (fun b hb => (⟨pairOf n k (Dseq k n b),
    idx_of (Dseq_inRange k n hn b) (Finset.mem_filter.1 hb).2⟩ : Idx n k))
  · intro b _; exact Finset.mem_univ _
  · intro b1 hb1 b2 hb2 he
    have he' := congrArg Subtype.val he
    simp only at he'
    obtain ⟨hb1r, hb1i⟩ := Finset.mem_filter.1 hb1
    obtain ⟨hb2r, hb2i⟩ := Finset.mem_filter.1 hb2
    exact Dseq_inj k n hn b1 b2 (Finset.mem_range.1 hb1r) (Finset.mem_range.1 hb2r)
      (code_unique _ _ (Dseq_inRange k n hn b1) hb1i.1 (Dseq_inRange k n hn b2) hb2i.1 he')
  · intro c _
    obtain ⟨D, hDi, hDv, hDc⟩ := exists_code (by omega : 0 < n) c.1 c.2.2
    obtain ⟨b, hb, hbD⟩ := Dseq_surj k n hn D hDi
    have hvb : validD k (Dseq k n b) := validD_congrG (fun i hi => (hbD i hi).symm) hDv
    have hpb : pairOf n k (Dseq k n b) = c.1 :=
      (pairOf_congrG (Dseq_inRange k n hn b) hvb hDi hDv hbD).trans hDc
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 hb,
      isIdx_of (Dseq_inRange k n hn b) hvb (by rw [hpb]; exact c.2.1)⟩, Subtype.ext hpb⟩
  · intro b hb
    obtain ⟨hbr, hbi⟩ := Finset.mem_filter.1 hb
    have hbI := Dseq_inRange k n hn b
    have e := push_record hn hbI hbi.1 hDPi hDPv (idx_of hbI hbi) hP (Z b)
    rw [hjv] at e
    rw [e]
    congr 1
    have hz := hZ (Dseq k n b) hbI hbi.1 (idx_of hbI hbi)
    have eb : oN k n (Dseq k n b) = b := Dseq_val k n hn b (Finset.mem_range.1 hbr)
    rw [eb] at hz
    exact hz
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
lemma keepL_mem_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_getD_lt (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (hr : r < (keepL D keep).length) :
    (keepL D keep).getD r 0 < D 0 := by
  apply keepL_mem_lt (keep := keep)
  rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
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
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_inRange (n : ℕ) (hn : 1 ≤ n) (h0 : D 0 ≤ k) (hs : ∀ r < D 0, D (1 + r) < n)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : InRange k n (compD k D keep f1 f2) := by
  intro i hi
  have hL := keepL_len_le D keep
  rcases pos_cases (k := k) i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; simp only [Rec.rad, if_pos]; omega
  · rw [compD_site k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + r) = n := by simp only [Rec.rad]; rw [if_neg (by omega), if_pos (by omega)]
    rw [this]; split_ifs with h
    · exact hs _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l1 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h1 _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l2 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + 2 * k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h2 _ (keepL_getD_lt D keep r h)
    · omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_s {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) : D 0 ≤ k := by
  have := hD 0 (by omega); simp only [Rec.rad, if_pos] at this; omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_site {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega); simp only [Rec.rad] at this; rwa [if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_l1 {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + k + r) < 4 := by
  have := hD (1 + k + r) (by omega); simp only [Rec.rad] at this; rwa [if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_l2 {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) :
    D (1 + 2 * k + r) < 4 := by
  have := hD (1 + 2 * k + r) (by omega); simp only [Rec.rad] at this
  rwa [if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma restrD_inRange (k n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (hD : InRange k n D) (u : ℕ) :
    InRange k n (restrD k D u) := by
  have hs := inRange_s hD
  exact compD_inRange k D _ _ _ n hn hs (fun r hr => inRange_site hD r (by omega))
    (fun r hr => inRange_l1 hD r (by omega)) (fun r hr => inRange_l2 hD r (by omega))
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
lemma keepL_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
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
lemma compD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : Rec.InRange k n (compD k D keep f1 f2) := by
  have hs : D 0 ≤ k := Rec.s_le hD
  intro i hi
  rcases Rec.pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; unfold Rec.rad; simp; have := keepL_len D keep; omega
  · rw [compD_site _ _ _ _ _ hr]
    split_ifs with h
    · have hm := keepL_lt (getD_mem' h)
      have := hD (1 + (keepL D keep).getD r 0) (by omega)
      unfold Rec.rad at this ⊢; rwa [if_neg (by omega), if_pos (by omega)] at this ⊢
    · exact Rec.rad_pos k n hn _
  · unfold Rec.rad
    rw [if_neg (show 1 + k + r ≠ 0 by omega), if_neg (show ¬ 1 + k + r ≤ k by omega), compD_l1 _ _ _ _ _ hr]
    split_ifs with h
    · exact h1 _ (keepL_lt (getD_mem' h))
    · norm_num
  · unfold Rec.rad
    rw [if_neg (show 1 + 2 * k + r ≠ 0 by omega), if_neg (show ¬ 1 + 2 * k + r ≤ k by omega),
      compD_l2 _ _ _ _ _ hr]
    split_ifs with h
    · exact h2 _ (keepL_lt (getD_mem' h))
    · norm_num
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : Rec.InRange k n D) (r : ℕ) (hr : r < D 0) :
    D (1 + k + r) < 4 ∧ D (1 + 2 * k + r) < 4 := by
  have hs : D 0 ≤ k := Rec.s_le hD
  have a := hD (1 + k + r) (by omega)
  have b := hD (1 + 2 * k + r) (by omega)
  unfold Rec.rad at a b
  rw [if_neg (by omega), if_neg (by omega)] at a b
  exact ⟨a, b⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma restrD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (w : ℕ) :
    Rec.InRange k n (restrD k D w) :=
  compD_inRange hn hD _ _ _ (fun r hr => (letter_lt hD r hr).1) (fun r hr => (letter_lt hD r hr).2)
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
lemma eqOut_iff (D : ℕ → ℕ) (w : ℕ) : eqOut k D w = true ↔
    ∀ r < D 0, bit w r = 1 ∨ D (1 + k + r) = D (1 + 2 * k + r) := by
  simp [eqOut, List.all_eq_true]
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
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
end LindbladStructLearn.Mach.M11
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
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (Z : ℕ → ℂ) (Z' : Idx n k → ℂ)
    (hZ : ∀ D, InRange k n D → validD k D →
      ∀ h : (pairOf n k D).1 ≠ 0 ∧ (pairSupport (pairOf n k D)).card ≤ k, Z (oN k n D) = Z' ⟨pairOf n k D, h⟩)
    (j : ℕ) (hj : j < Kc k n) (h : isIdxD k (Dseq k n j)) (a : Idx n k) (ha : a.1 = pairOf n k (Dseq k n j)),
    Wspec k n Z j = (Vmat n k).mulVec Z' a :=
  @LindbladStructLearn.Mach.M11.Wspec_eq
end LindbladStructLearn.Mach.M11
