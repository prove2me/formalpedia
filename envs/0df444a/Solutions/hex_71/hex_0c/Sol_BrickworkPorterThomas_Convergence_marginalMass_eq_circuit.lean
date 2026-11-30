-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.marginalMass_eq_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:23.347432+00:00
-- url     : https://prove2.me/submissions/df382891-a1bf-45c0-8170-d9ad671398d0

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory
open scoped ComplexConjugate
namespace BPT_F6
open BrickworkPorterThomas.Convergence
def Agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x y : Bits N) : Prop := ∀ q, q ∉ Set.range e → x q = y q
lemma mem_range_two {N : ℕ} (e : Fin 2 ↪ Fin N) (q : Fin N) :
    q ∈ Set.range e ↔ q = e 0 ∨ q = e 1 := by
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a <;> simp
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
lemma liftGate_eq {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) (x y : Bits N) :
    liftGate e G x y = @ite _ (Agree e x y) (Classical.propDecidable _) (G (x ∘ e) (y ∘ e)) 0 := by
  unfold liftGate Agree; split_ifs <;> rfl
lemma lift_mul_lift_apply {N : ℕ} (e f : Fin 2 ↪ Fin N) (hef : ∀ a b, e a ≠ f b)
    (G H : QMat 2) (x y : Bits N) :
    (liftGate e G * liftGate f H) x y =
      @ite _ (∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q) (Classical.propDecidable _)
        (G (x ∘ e) (y ∘ e) * H (x ∘ f) (y ∘ f)) 0 := by
  classical
  have hfe : ∀ b, f b ∉ Set.range e := by
    rintro b ⟨a, ha⟩; exact hef a b ha
  have hef' : ∀ a, e a ∉ Set.range f := by
    rintro a ⟨b, hb⟩; exact hef a b hb.symm
  let z1 : Bits N := fun q => if q ∈ Set.range e then y q else x q
  have hz1e : z1 ∘ e = y ∘ e := by funext a; simp only [z1, Function.comp_apply, Set.mem_range_self, if_true]
  have hz1f : z1 ∘ f = x ∘ f := by funext b; simp only [z1, Function.comp_apply, if_neg (hfe b)]
  rw [Matrix.mul_apply, Finset.sum_eq_single z1]
  · simp only [liftGate_eq, hz1e, hz1f]
    have hA : Agree e x z1 := fun q hq => by simp only [z1, if_neg hq]
    rw [if_pos hA]
    by_cases hC : ∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q
    · have hB : Agree f z1 y := by
        intro q hq
        by_cases hqe : q ∈ Set.range e
        · simp only [z1, if_pos hqe]
        · simp only [z1, if_neg hqe]; exact hC q hqe hq
      rw [if_pos hB, if_pos hC]
    · have hB : ¬ Agree f z1 y := by
        intro hB; apply hC; intro q hqe hqf
        have := hB q hqf; simp only [z1, if_neg hqe] at this; exact this
      rw [if_neg hB, if_neg hC]; simp
  · intro z _ hz
    simp only [liftGate_eq]
    by_cases h1 : Agree e x z
    · by_cases h2 : Agree f z y
      · exfalso; apply hz; funext q
        by_cases hqe : q ∈ Set.range e
        · have hqf : q ∉ Set.range f := by
            obtain ⟨a, rfl⟩ := hqe; exact hef' a
          simp only [z1, if_pos hqe]; exact h2 q hqf
        · simp only [z1, if_neg hqe]; exact (h1 q hqe).symm
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
lemma liftGate_comm {N : ℕ} (e f : Fin 2 ↪ Fin N) (hef : ∀ a b, e a ≠ f b) (G H : QMat 2) :
    liftGate e G * liftGate f H = liftGate f H * liftGate e G := by
  classical
  ext x y
  rw [lift_mul_lift_apply e f hef, lift_mul_lift_apply f e (fun a b h => hef b a h.symm)]
  by_cases hC : ∀ q, q ∉ Set.range e → q ∉ Set.range f → x q = y q
  · have hC' : ∀ q, q ∉ Set.range f → q ∉ Set.range e → x q = y q := fun q h1 h2 => hC q h2 h1
    rw [if_pos hC, if_pos hC', mul_comm]
  · have hC' : ¬ ∀ q, q ∉ Set.range f → q ∉ Set.range e → x q = y q :=
      fun h => hC fun q h1 h2 => h q h2 h1
    rw [if_neg hC, if_neg hC']
def ins {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : Bits N :=
  fun q => if q = e 0 then w 0 else if q = e 1 then w 1 else x q
lemma ins_comp {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : ins e w x ∘ e = w := by
  funext a; fin_cases a
  · simp [ins]
  · have : e 1 ≠ e 0 := fun h => by simpa using e.injective h
    simp [ins, this]
lemma agree_ins {N : ℕ} (e : Fin 2 ↪ Fin N) (w : Bits 2) (x : Bits N) : Agree e x (ins e w x) := by
  intro q hq
  rw [mem_range_two] at hq; push Not at hq
  simp [ins, hq.1, hq.2]
lemma ins_of_agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x z : Bits N) (h : Agree e x z) :
    ins e (z ∘ e) x = z := by
  funext q
  by_cases h0 : q = e 0
  · subst h0; simp [ins]
  by_cases h1 : q = e 1
  · subst h1; simp [ins, h0]
  · have hq : q ∉ Set.range e := by rw [mem_range_two]; tauto
    simp [ins, h0, h1, h q hq]
lemma agree_trans {N : ℕ} (e : Fin 2 ↪ Fin N) {x y z : Bits N} (h1 : Agree e x y) (h2 : Agree e y z) :
    Agree e x z := fun q hq => (h1 q hq).trans (h2 q hq)
lemma agree_symm {N : ℕ} (e : Fin 2 ↪ Fin N) {x y : Bits N} (h1 : Agree e x y) : Agree e y x :=
  fun q hq => (h1 q hq).symm
open Classical in
lemma sum_agree {N : ℕ} (e : Fin 2 ↪ Fin N) (x : Bits N) (φ : Bits 2 → ℂ) :
    ∑ z ∈ Finset.univ.filter (fun z => Agree e x z), φ (z ∘ e) = ∑ w, φ w := by
  apply Finset.sum_nbij' (fun z => z ∘ e) (fun w => ins e w x)
  · intro z _; exact Finset.mem_univ _
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq]
    exact agree_ins e w x
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq] at hz
    exact ins_of_agree e x z hz
  · intro w _; exact ins_comp e w x
  · intro z _; rfl
lemma liftGate_mul {N : ℕ} (e : Fin 2 ↪ Fin N) (G H : QMat 2) :
    liftGate e G * liftGate e H = liftGate e (G * H) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : Agree e x y
  · rw [liftGate_eq e (G * H), if_pos hxy, Matrix.mul_apply]
    rw [← sum_agree e x (fun w => G (x ∘ e) w * H w (y ∘ e))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [liftGate_eq]
    by_cases hz : Agree e x z
    · rw [if_pos hz, if_pos (agree_trans e (agree_symm e hz) hxy), if_pos hz]
    · rw [if_neg hz, if_neg hz]; simp
  · rw [liftGate_eq e (G * H), if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [liftGate_eq]
    by_cases hz : Agree e x z
    · have : ¬ Agree e z y := fun h => hxy (agree_trans e hz h)
      rw [if_neg this]; simp
    · rw [if_neg hz]; simp
lemma liftGate_one {N : ℕ} (e : Fin 2 ↪ Fin N) : liftGate e (1 : QMat 2) = 1 := by
  classical
  ext x y
  rw [liftGate_eq]
  by_cases hxy : x = y
  · subst hxy; simp [Agree]
  · rw [Matrix.one_apply_ne hxy]
    by_cases h : Agree e x y
    · rw [if_pos h]
      have : x ∘ e ≠ y ∘ e := by
        intro h2; apply hxy; funext q
        by_cases hq : q ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hq; exact congrFun h2 a
        · exact h q hq
      exact Matrix.one_apply_ne this
    · rw [if_neg h]
lemma liftGate_conjTranspose {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) :
    (liftGate e G).conjTranspose = liftGate e G.conjTranspose := by
  classical
  ext x y
  rw [Matrix.conjTranspose_apply, liftGate_eq, liftGate_eq]
  by_cases h : Agree e x y
  · rw [if_pos (agree_symm e h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (agree_symm e h')), if_neg h]; simp
lemma liftGate_unitary {N : ℕ} (e : Fin 2 ↪ Fin N) (G : SU4) :
    (liftGate e G.val).conjTranspose * liftGate e G.val = 1 := by
  rw [liftGate_conjTranspose, liftGate_mul]
  have : (G.val).conjTranspose * G.val = 1 := by
    have := (Matrix.mem_specialUnitaryGroup_iff.mp G.2).1
    exact Matrix.mem_unitaryGroup_iff'.mp this
  rw [this, liftGate_one]
lemma continuous_liftGate {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous fun G : QMat 2 => liftGate e G := by
  classical
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [liftGate_eq]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
lemma sum_normSq_eq {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ((∑ y, ‖c y‖ ^ 2 : ℝ) : ℂ) = dotProduct (star c) c := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
lemma isometry_sum {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.conjTranspose * A = 1) (w : ι → ℂ) :
    ∑ y, ‖(Matrix.mulVec A w) y‖ ^ 2 = ∑ y, ‖w y‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_normSq_eq, sum_normSq_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
lemma mass_invariant {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.conjTranspose * A = 1) (T : Finset ι)
    (hT : ∀ y z, A y z ≠ 0 → (y ∈ T ↔ z ∈ T)) (v : ι → ℂ) :
    ∑ y ∈ T, ‖(Matrix.mulVec A v) y‖ ^ 2 = ∑ y ∈ T, ‖v y‖ ^ 2 := by
  classical
  let w : ι → ℂ := fun z => if z ∈ T then v z else 0
  have h1 : ∀ y ∈ T, (Matrix.mulVec A v) y = (Matrix.mulVec A w) y := by
    intro y hy
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ T
    · simp [w, hz]
    · by_cases hA0 : A y z = 0
      · simp [hA0]
      · exact absurd ((hT y z hA0).mp hy) hz
  have h2 : ∀ y, y ∉ T → (Matrix.mulVec A w) y = 0 := by
    intro y hy
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ T
    · by_cases hA0 : A y z = 0
      · simp [hA0]
      · exact absurd ((hT y z hA0).mpr hz) hy
    · simp [w, hz]
  have h3 : ∑ y ∈ T, ‖(Matrix.mulVec A v) y‖ ^ 2 = ∑ y, ‖(Matrix.mulVec A w) y‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun y hy => by rw [h1 y hy]
    · intro y _ hy; rw [h2 y hy]; simp
  rw [h3, isometry_sum A hA w, ← Finset.sum_subset (Finset.subset_univ T)]
  · exact Finset.sum_congr rfl fun y hy => by simp [w, hy]
  · intro y _ hy; simp [w, hy]
lemma two_mul_mod (M p : ℕ) (hp : p < M) :
    (2 * p + 2) % (2 * M) = if 2 * p + 2 < 2 * M then 2 * p + 2 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : 2 * p + 2 = 2 * M := by omega
    rw [this, Nat.mod_self]
lemma bp_val (M l : ℕ) (p : Fin M) (a : Fin 2) :
    (ShallowShadows.ShadowNorm.brickPair M l p a).val =
      if l % 2 = 0 then 2 * p.val + a.val
      else if a = 0 then 2 * p.val + 1 else (2 * p.val + 2) % (2 * M) := by
  unfold ShallowShadows.ShadowNorm.brickPair
  split_ifs with h1 h2 <;> fin_cases a <;> first | rfl | simp_all
lemma brickPair_disjoint (M l : ℕ) (p q : Fin M) (hpq : p ≠ q) (a b : Fin 2) :
    ShallowShadows.ShadowNorm.brickPair M l p a ≠ ShallowShadows.ShadowNorm.brickPair M l q b := by
  have hp := p.isLt; have hq := q.isLt
  have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  intro h
  have h2 := congrArg Fin.val h
  rw [bp_val, bp_val, two_mul_mod M _ hp, two_mul_mod M _ hq] at h2
  have ha := a.isLt; have hb := b.isLt
  fin_cases a <;> fin_cases b <;> simp at h2 <;> split_ifs at h2 <;> omega
lemma layer_split_list {K : ℕ} {α : Type} [DecidableEq α] (F F' : α → QMat K) (p : α) :
    ∀ L : List α, L.Nodup → p ∈ L → (∀ q ∈ L, q ≠ p → F' q = F q) → F' p = 1 →
      (∀ q ∈ L, q ≠ p → Commute (F p) (F q)) →
      (L.map F).prod = F p * (L.map F').prod
  | [], _, hp, _, _, _ => by simp at hp
  | a :: L, hnd, hp, hF', hF'p, hc => by
    rw [List.nodup_cons] at hnd
    by_cases ha : a = p
    · subst ha
      have : L.map F' = L.map F := List.map_congr_left fun q hq =>
        hF' q (List.mem_cons_of_mem _ hq) (fun h => hnd.1 (h ▸ hq))
      simp [this, hF'p]
    · have hpL : p ∈ L := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := layer_split_list F F' p L hnd.2 hpL (fun q hq hqp => hF' q (List.mem_cons_of_mem _ hq) hqp)
        hF'p (fun q hq hqp => hc q (List.mem_cons_of_mem _ hq) hqp)
      simp only [List.map_cons, List.prod_cons]
      rw [ih, hF' a List.mem_cons_self ha, ← mul_assoc, ← mul_assoc,
        (hc a List.mem_cons_self ha).eq]
abbrev bp (M l : ℕ) (p : Fin M) : Fin 2 ↪ Fin (2 * M) := ShallowShadows.ShadowNorm.brickPair M l p
lemma layer_split (M l : ℕ) (g g' : Fin M → SU4) (p : Fin M)
    (hg' : ∀ q, q ≠ p → g' q = g q) (hp : g' p = 1) :
    layerMat M l g = liftGate (bp M l p) (g p).val * layerMat M l g' := by
  unfold layerMat
  apply layer_split_list (fun q => liftGate (bp M l q) (g q).val)
    (fun q => liftGate (bp M l q) (g' q).val) p
  · exact List.nodup_finRange M
  · exact List.mem_finRange p
  · intro q _ hq; simp only [hg' q hq]
  · simp only [hp, OneMemClass.coe_one, liftGate_one]
  · intro q _ hq; exact liftGate_comm _ _ (brickPair_disjoint M l p q (Ne.symm hq)) _ _
lemma circuit_succ (M l : ℕ) (g : Gates M (l + 1)) :
    circuitMat M (l + 1) g = layerMat M l (g (Fin.last l)) * circuitMat M l (fun j => g j.castSucc) := by
  unfold circuitMat
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil, Fin.val_last, Fin.coe_castSucc]
lemma circuit_decomp (M l : ℕ) (g : Gates M (l + 1)) (p : Fin M) :
    circuitMat M (l + 1) g = liftGate (bp M l p) (g (Fin.last l) p).val * restCircuit g p := by
  unfold restCircuit
  have hpre : (fun j : Fin l => removeFinal g p j.castSucc) = (fun j => g j.castSucc) := by
    funext j q
    have := Fin.castSucc_ne_last j
    simp [removeFinal, this]
  rw [circuit_succ, circuit_succ, hpre,
    layer_split M l (g (Fin.last l)) (removeFinal g p (Fin.last l)) p, mul_assoc]
  · intro q hq; simp [removeFinal, hq]
  · simp [removeFinal]
lemma mem_finalPair (M l : ℕ) (p : Fin M) (a : Fin 2) : bp M l p a ∈ finalPair M l p := by
  unfold finalPair; exact Finset.mem_map_of_mem _ (Finset.mem_univ a)
open Classical in
lemma mass_rest (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 := by
  rw [circuit_decomp M l g p]
  have h := mass_invariant (liftGate (bp M l p) (g (Fin.last l) p).val)
    (liftGate_unitary _ _) (Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q))
    ?_ (fun z => restCircuit g p z (zeroBits (2 * M)))
  · simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  · intro y z hyz
    rw [liftGate_eq] at hyz
    by_cases hag : Agree (bp M l p) y z
    · have key : ∀ q, q ∉ S → y q = z q := by
        intro q hq
        apply hag q
        rintro ⟨a, rfl⟩
        exact hq (hS (mem_finalPair M l p a))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h q hq; rw [← key q hq]; exact h q hq
      · intro h q hq; rw [key q hq]; exact h q hq
    · rw [if_neg hag] at hyz; exact absurd rfl hyz
open Classical in
lemma marginal_eq_filter (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖restCircuit g p y (zeroBits (2 * M))‖ ^ 2 := by
  unfold marginalMass
  apply Finset.sum_nbij' (fun z => glue S z x) (fun y => fun q => y q.val)
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro q hq; simp [glue, hq]
  · intro y _; exact Finset.mem_univ _
  · intro z _; funext q; simp [glue, q.2]
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter] at hy
    funext q
    by_cases hq : q ∈ S
    · simp [glue, hq]
    · simp [glue, hq, hy q hq]
  · intro z _; rfl
open Classical in
theorem marg_eq (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M)))
    (x : Bits (2 * M)) (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 := by
  rw [marginal_eq_filter, mass_rest M l p S x hS g]
end BPT_F6
open BrickworkPorterThomas.Convergence in
theorem solution (M l : ℕ) (p : Fin M) (S : Finset (Fin (2 * M)))
    (x : Bits (2 * M)) (hS : finalPair M l p ⊆ S) (g : Gates M (l + 1)) :
    marginalMass p S x g =
      ∑ y ∈ Finset.univ.filter (fun y : Bits (2 * M) => ∀ q, q ∉ S → y q = x q),
        ‖circuitMat M (l + 1) g y (zeroBits (2 * M))‖ ^ 2 := by
  rw [BPT_F6.marg_eq M l p S x hS g]
