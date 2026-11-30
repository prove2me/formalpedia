-- Prove2me | solution 1 for LindbladStructLearn.Gibbs.dfs_cluster_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:06:53.199058+00:00
-- url     : https://prove2.me/submissions/f0e38522-294f-41c0-a06b-b40aa1119cc2

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_f2.hex_d5.Thm_LindbladStructLearn_Gibbs_cluster_identity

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
lemma toL_val {z : ℤ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : ((toL z : ℕ) : ℤ) = z := by
  simp only [toL]; rw [Nat.mod_eq_of_lt (by omega)]; omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
lemma toL_eq_zero {z : ℤ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : toL z = 0 ↔ z = 0 := by
  constructor
  · intro h; have := toL_val h0 h3; rw [h] at this; simp at this; omega
  · intro h; subst h; rfl
end LindbladStructLearn.Gibbs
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma letAt_not_mem (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) (hs : s ∉ Mach.B.sitesL im q) : Mach.B.letAt im k q s = 0 := by
  unfold Mach.B.letAt
  have : ∀ (L : List ℤ) (acc : ℤ), (∀ r ∈ L, im (q + 1 + r) ≠ s) →
      L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc = acc := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro acc h
      rw [List.foldl_cons, if_neg (h a List.mem_cons_self)]
      exact ih acc (fun r hr => h r (List.mem_cons_of_mem _ hr))
  apply this
  intro r hr he
  apply hs
  unfold Mach.B.sitesL
  exact List.mem_map.2 ⟨r, hr, he⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma letAt_pos (im : ℤ → ℤ) (k : ℕ) (q s : ℤ)
    (hl : ∀ r : ℤ, 0 ≤ r → r < im q → 1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3)
    (hs : s ∈ Mach.B.sitesL im q) : 1 ≤ Mach.B.letAt im k q s ∧ Mach.B.letAt im k q s ≤ 3 := by
  unfold Mach.B.sitesL at hs
  obtain ⟨r0, hr0, he0⟩ := List.mem_map.1 hs
  unfold Mach.B.letAt
  have key : ∀ (L : List ℤ) (acc : ℤ), (∀ r ∈ L, 0 ≤ r ∧ r < im q) →
      ((1 ≤ acc ∧ acc ≤ 3) ∨ ∃ r ∈ L, im (q + 1 + r) = s) →
      1 ≤ L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ∧
      L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ≤ 3 := by
    intro L
    induction L with
    | nil =>
      intro acc _ h
      rcases h with h | ⟨r, hr, _⟩
      · exact h
      · simp at hr
    | cons a L ih =>
      intro acc hL h
      rw [List.foldl_cons]
      have ha := hl a (hL a List.mem_cons_self).1 (hL a List.mem_cons_self).2
      refine ih _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)) ?_
      split_ifs with hae
      · exact Or.inl ha
      · rcases h with h | ⟨r, hr, hre⟩
        · exact Or.inl h
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact absurd hre hae
          · exact Or.inr ⟨r, hr, hre⟩
  refine key _ 0 (fun r hr => ?_) (Or.inr ⟨r0, hr0, he0⟩)
  simp at hr
  obtain ⟨a, ha, rfl⟩ := hr
  omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma support_recP {n : ℕ} (im : ℤ → ℤ) (k : ℕ) (q : ℤ)
    (hl : ∀ r : ℤ, 0 ≤ r → r < im q → 1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3) :
    support (recP (n := n) im k q) =
      Finset.univ.filter (fun s : Fin n => ((s : ℕ) : ℤ) ∈ Mach.B.sitesL im q) := by
  ext s
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  change toL (Mach.B.letAt im k q ((s : ℕ) : ℤ)) ≠ 0 ↔ _
  by_cases hs : ((s : ℕ) : ℤ) ∈ Mach.B.sitesL im q
  · have := letAt_pos im k q _ hl hs
    simp only [hs, iff_true]
    intro h; rw [toL_eq_zero (by omega) this.2] at h; omega
  · simp only [hs, iff_false, not_not]
    rw [letAt_not_mem im k q _ hs]; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma ovl_iff {n : ℕ} (im : ℤ → ℤ) (k : ℕ) (a b : ℤ)
    (hla : ∀ r : ℤ, 0 ≤ r → r < im a → 1 ≤ im (a + 1 + k + r) ∧ im (a + 1 + k + r) ≤ 3)
    (hlb : ∀ r : ℤ, 0 ≤ r → r < im b → 1 ≤ im (b + 1 + k + r) ∧ im (b + 1 + k + r) ≤ 3)
    (hsa : ∀ x ∈ Mach.B.sitesL im a, 0 ≤ x ∧ x < n) :
    ¬ Disjoint (support (recP (n := n) im k a)) (support (recP (n := n) im k b)) ↔
      ∃ s, s ∈ Mach.B.sitesL im a ∧ s ∈ Mach.B.sitesL im b := by
  rw [support_recP im k a hla, support_recP im k b hlb, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨s, h1, h2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact ⟨_, h1, h2⟩
  · rintro ⟨s, h1, h2⟩
    obtain ⟨h0, hn⟩ := hsa s h1
    refine ⟨⟨s.toNat, by omega⟩, ?_, ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
      rwa [show ((s.toNat : ℕ) : ℤ) = s by omega]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma conn_image {V W : Type*} [DecidableEq V] [DecidableEq W] (adj : V → V → Prop) (adj' : W → W → Prop)
    (e : V → W) (C : Finset V) (hinj : Set.InjOn e C)
    (hadj : ∀ a ∈ C, ∀ b ∈ C, adj a b ↔ adj' (e a) (e b)) (q : V) (hq : q ∈ C) :
    Conn adj C q ↔ Conn adj' (C.image e) (e q) := by
  classical
  constructor
  · rintro ⟨-, hC⟩
    refine ⟨Finset.mem_image_of_mem e hq, fun Y' hY' hqY' hsep => ?_⟩
    have hY := hC (C.filter (fun c => e c ∈ Y')) (Finset.filter_subset _ _)
      (Finset.mem_filter.2 ⟨hq, hqY'⟩) (fun a ha b hb hab => ?_)
    · refine le_antisymm hY' fun w hw => ?_
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
      rw [← hY] at hc
      exact (Finset.mem_filter.1 hc).2
    · obtain ⟨haC, haY⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbC, hbY⟩ := Finset.mem_sdiff.1 hb
      refine hsep (e a) haY (e b) (Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem e hbC, fun h => hbY ?_⟩)
        ((hadj a haC b hbC).1 hab)
      exact Finset.mem_filter.2 ⟨hbC, h⟩
  · rintro ⟨-, hC⟩
    refine ⟨hq, fun Y hY hqY hsep => ?_⟩
    have hY' := hC (Y.image e) (Finset.image_subset_image hY) (Finset.mem_image_of_mem e hqY)
      (fun a' ha' b' hb' hab => ?_)
    · refine le_antisymm hY fun c hc => ?_
      have : e c ∈ Y.image e := by rw [hY']; exact Finset.mem_image_of_mem e hc
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 this
      rw [hinj (hY hy) hc hye] at hy; exact hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb1
      refine hsep a ha b (Finset.mem_sdiff.2 ⟨hb, fun h => hb2 (Finset.mem_image_of_mem e h)⟩) ?_
      exact (hadj a (hY ha) b hb).2 hab
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem dfs_cluster_sum {n : ℕ} (im : ℤ → ℤ) (k m : ℕ) (hm : 1 ≤ m) (rA : ℤ) (S : List ℤ)
    (hS0 : ∀ q ∈ S, 0 < q)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: S, ∀ r : ℤ, 0 ≤ r → r < im q → 1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3)
    (z : ℤ → ℂ) (L0 : List ℤ) :
    ∑ D ∈ Ext (adjZ im rA) (insert 0 S.toFinset) 0 m (st0 0 L0),
        Wt (Tm (recP (n := n) im k rA) (recP im k) z m) (D.erase 0) =
      Tm (recP (n := n) im k rA) (recP im k) z m S.toFinset := by
  classical
  set P := recP (n := n) im k rA
  set Q : ℤ → Pauli n := recP im k
  rw [cluster_identity P Q z m S.toFinset]
  have h0S : (0 : ℤ) ∉ S.toFinset := fun h => (lt_irrefl (0 : ℤ)) (hS0 0 (List.mem_toFinset.1 h))
  
  have hconn : ∀ X ⊆ S.toFinset, Conn (ovl (Qo P Q)) (rootSet X) none ↔ Conn (adjZ im rA) (insert 0 X) 0 := by
    intro X hX
    have him : (rootSet X).image eV = insert 0 X := by
      ext x; simp [rootSet, eV]
    have hinj : Set.InjOn eV (rootSet X) := by
      intro a ha b hb hab
      simp only [rootSet, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Function.Embedding.some_apply] at ha hb
      rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
      · rfl
      · simp only [eV, Option.elim] at hab
        exact absurd (hab ▸ hX hy) h0S
      · simp only [eV, Option.elim] at hab
        exact absurd (hab ▸ hX hx) h0S
      · simp only [eV, Option.elim, id] at hab; rw [hab]
    have hrec : ∀ o ∈ rootSet X, Qo P Q o = recP im k (Mach.B.recOf rA (eV o)) ∧
        Mach.B.recOf rA (eV o) ∈ rA :: S := by
      intro o ho
      simp only [rootSet, Finset.mem_insert, Finset.mem_map, Function.Embedding.some_apply] at ho
      rcases ho with rfl | ⟨x, hx, rfl⟩
      · simp [Qo, eV, Mach.B.recOf, P]
      · have hxS := List.mem_toFinset.1 (hX hx)
        have hx0 : x ≠ 0 := (hS0 x hxS).ne'
        have hr : Mach.B.recOf rA (eV (some x)) = x := by unfold Mach.B.recOf eV; simp [hx0]
        rw [hr]
        exact ⟨rfl, List.mem_cons_of_mem _ hxS⟩
    rw [← him]
    refine conn_image _ _ eV _ hinj (fun a ha b hb => ?_) none (Finset.mem_insert_self _ _)
    obtain ⟨ea, ma⟩ := hrec a ha
    obtain ⟨eb, mb⟩ := hrec b hb
    unfold ovl adjZ
    rw [ea, eb]
    exact ovl_iff im k _ _ (hlet _ ma) (hlet _ mb) (hsite _ ma)
  symm
  refine Finset.sum_nbij' (fun X => insert 0 X) (fun D => D.erase 0) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX
    obtain ⟨hXS, hc, hC⟩ := hX
    simp only [Ext, st0, Finset.mem_filter, Finset.mem_powerset,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    refine ⟨Finset.insert_subset_insert _ hXS, (hconn X hXS).1 hC, by simp, by simp, ?_⟩
    rw [Finset.card_insert_of_notMem (fun h => h0S (hXS h))]; omega
  · intro D hD
    simp only [Ext, st0, Finset.mem_filter, Finset.mem_powerset,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hD
    obtain ⟨hDT, hC, h0, -, hcard⟩ := hD
    have h0D : (0 : ℤ) ∈ D := Finset.singleton_subset_iff.1 h0
    have hXS : D.erase 0 ⊆ S.toFinset := by
      intro x hx
      obtain ⟨hx0, hxD⟩ := Finset.mem_erase.1 hx
      rcases Finset.mem_insert.1 (hDT hxD) with h | h
      · exact absurd h hx0
      · exact h
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hXS, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem h0D]
      have : 1 ≤ D.card := Finset.card_pos.2 ⟨0, h0D⟩
      omega
    · rw [hconn _ hXS, Finset.insert_erase h0D]; exact hC
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX
    exact Finset.erase_insert (fun h => h0S (hX.1 h))
  · intro D hD
    simp only [Ext, st0, Finset.mem_filter, Finset.mem_powerset,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hD
    exact Finset.insert_erase (Finset.singleton_subset_iff.1 hD.2.2.1)
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX
    rw [Finset.erase_insert (fun h => h0S (hX.1 h))]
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

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem _root_.solution :
    ∀ {n : ℕ} (im : ℤ → ℤ) (k m : ℕ) (hm : 1 ≤ m) (rA : ℤ) (S : List ℤ)
    (hS0 : ∀ q ∈ S, 0 < q)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: S, ∀ r : ℤ, 0 ≤ r → r < im q → 1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3)
    (z : ℤ → ℂ) (L0 : List ℤ),
    ∑ D ∈ Ext (adjZ im rA) (insert 0 S.toFinset) 0 m (st0 0 L0),
        Wt (Tm (recP (n := n) im k rA) (recP im k) z m) (D.erase 0) =
      Tm (recP (n := n) im k rA) (recP im k) z m S.toFinset :=
  @LindbladStructLearn.Gibbs.dfs_cluster_sum
end LindbladStructLearn.Gibbs
