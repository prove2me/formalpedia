-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.depth_one_not_design
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:37.415936+00:00
-- url     : https://prove2.me/submissions/db2020a1-426e-48ea-9734-53606dfbac93

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_da.hex_0d.Thm_BrickworkPorterThomas_Convergence_design_mass_moments
import Theorems.hex_c6.hex_73.Thm_BrickworkPorterThomas_Convergence_haar_mass_moments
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
instance haar_prob {ι : Type} [Fintype ι] [DecidableEq ι] : IsProbabilityMeasure (haarSU ι) :=
  ⟨Measure.haarMeasure_self⟩
instance scQ (n : ℕ) : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Bits n → Bits n → ℂ))
instance scSU4 : SecondCountableTopology SU4 :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance scL (M : ℕ) : SecondCountableTopology (Fin M → SU4) := inferInstance
instance omL (M : ℕ) : OpensMeasurableSpace (Fin M → SU4) := inferInstance
instance omG (M l : ℕ) : OpensMeasurableSpace (Gates M l) := inferInstance
lemma continuous_layerMat (M j : ℕ) : Continuous fun g : Fin M → SU4 => layerMat M j g := by
  unfold layerMat
  exact continuous_list_prod _ fun i _ =>
    (continuous_liftGate _).comp (continuous_subtype_val.comp (continuous_apply i))
lemma continuous_foldl (M : ℕ) {l : ℕ} : ∀ (L : List (Fin l)) (U0 : Gates M l → QMat (2 * M)),
    Continuous U0 →
    Continuous fun g => L.foldl (fun U (j : Fin l) => layerMat M j.val (g j) * U) (U0 g)
  | [], _, h => h
  | a :: L, U0, h => continuous_foldl M L _
      (((continuous_layerMat M a.val).comp (continuous_apply a)).mul h)
lemma continuous_circuitMat (M l : ℕ) : Continuous (circuitMat M l) :=
  continuous_foldl M _ (fun _ => 1) continuous_const
lemma measurable_circuitMat (M l : ℕ) : Measurable (circuitMat M l) :=
  (continuous_circuitMat M l).measurable
lemma integrable_cont {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (h : X → ℝ) (hc : Continuous h) :
    Integrable h μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))
instance gateLaw_prob (M l : ℕ) : IsProbabilityMeasure (gateLaw M l) := by
  unfold gateLaw; infer_instance
instance circuitLaw_prob (M l : ℕ) : IsProbabilityMeasure (circuitLaw M l) :=
  Measure.isProbabilityMeasure_map (measurable_circuitMat M l).aemeasurable
instance haarLaw_prob (N : ℕ) : IsProbabilityMeasure (haarLaw N) :=
  Measure.isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable
lemma integrable_circuitLaw (M l : ℕ) (h : QMat (2 * M) → ℝ) (hc : Continuous h) :
    Integrable h (circuitLaw M l) :=
  (integrable_map_measure hc.measurable.aestronglyMeasurable
    (measurable_circuitMat M l).aemeasurable).mpr
    (integrable_cont _ _ (hc.comp (continuous_circuitMat M l)))
lemma integrable_haarLaw (N : ℕ) (h : QMat N → ℝ) (hc : Continuous h) :
    Integrable h (haarLaw N) :=
  (integrable_map_measure hc.measurable.aestronglyMeasurable
    continuous_subtype_val.measurable.aemeasurable).mpr
    (integrable_cont _ _ (hc.comp continuous_subtype_val))
lemma integral_circuitLaw (M l : ℕ) (h : QMat (2 * M) → ℝ) (hc : Continuous h) :
    ∫ U, h U ∂circuitLaw M l = ∫ g, h (circuitMat M l g) ∂gateLaw M l :=
  integral_map (measurable_circuitMat M l).aemeasurable hc.measurable.aestronglyMeasurable
lemma continuous_mass {N : ℕ} (T : Finset (Bits N)) :
    Continuous fun U : QMat N => ∑ y ∈ T, ‖U y (zeroBits N)‖ ^ 2 :=
  continuous_finsetSum _ fun y _ =>
    (((continuous_apply (zeroBits N)).comp (continuous_apply y)).norm).pow 2
lemma centered_diff {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) (F : X → ℝ) (G : Y → ℝ)
    (hF : ∀ m : ℕ, Integrable (fun x => F x ^ m) μ) (hG : ∀ m : ℕ, Integrable (fun y => G y ^ m) ν)
    (a ε : ℝ) (ha : 0 ≤ a) (j : ℕ) (hd : ∀ m ≤ j, |∫ x, F x ^ m ∂μ - ∫ y, G y ^ m ∂ν| ≤ ε) :
    |∫ x, (F x - a) ^ j ∂μ - ∫ y, (G y - a) ^ j ∂ν| ≤ (1 + a) ^ j * ε := by
  have expand : ∀ t : ℝ, (t - a) ^ j =
      ∑ m ∈ Finset.range (j + 1), t ^ m * (-a) ^ (j - m) * (j.choose m : ℝ) := by
    intro t; rw [sub_eq_add_neg, add_pow]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun m _ => ((hF m).mul_const _).mul_const _),
    integral_finsetSum _ (fun m _ => ((hG m).mul_const _).mul_const _), ← Finset.sum_sub_distrib]
  simp_rw [integral_mul_const, ← sub_mul]
  have h1a : (1 + a) ^ j = ∑ m ∈ Finset.range (j + 1), a ^ (j - m) * (j.choose m : ℝ) := by
    rw [add_pow]; simp
  rw [h1a, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm' : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg ha, Nat.abs_cast]
  have := hd m hm'
  have h0 : 0 ≤ a ^ (j - m) * (j.choose m : ℝ) := by positivity
  nlinarith [abs_nonneg (∫ x, F x ^ m ∂μ - ∫ y, G y ^ m ∂ν)]
end BPT_F6
namespace BPT_F6
open BrickworkPorterThomas.Convergence
def Supp {K : ℕ} (B : QMat K) (E : Set (Fin K)) : Prop :=
  ∀ z y, B z y ≠ 0 → ∀ q ∈ E, z q = y q
lemma supp_one {K : ℕ} (E : Set (Fin K)) : Supp (1 : QMat K) E := by
  intro z y h q _
  by_contra hne
  apply h
  rw [Matrix.one_apply_ne]
  intro hzy; exact hne (hzy ▸ rfl)
lemma supp_mul {K : ℕ} {A B : QMat K} {E : Set (Fin K)} (hA : Supp A E) (hB : Supp B E) :
    Supp (A * B) E := by
  intro z y h q hq
  rw [Matrix.mul_apply] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have := mul_ne_zero_iff.mp hw
  exact (hA z w this.1 q hq).trans (hB w y this.2 q hq)
lemma supp_lift {K : ℕ} (f : Fin 2 ↪ Fin K) (G : QMat 2) (E : Set (Fin K))
    (hE : ∀ q ∈ E, q ∉ Set.range f) : Supp (liftGate f G) E := by
  intro z y h q hq
  rw [liftGate_eq] at h
  by_cases hag : Agree f z y
  · exact hag q (hE q hq)
  · rw [if_neg hag] at h; exact absurd rfl h
lemma lift_mul_entry00 {K : ℕ} (e : Fin 2 ↪ Fin K) (G : QMat 2) (B : QMat K)
    (hB : Supp B (Set.range e)) :
    (liftGate e G * B) (zeroBits K) (zeroBits K) =
      G (zeroBits 2) (zeroBits 2) * B (zeroBits K) (zeroBits K) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (zeroBits K)]
  · rw [liftGate_eq, if_pos (show Agree e (zeroBits K) (zeroBits K) from fun q _ => rfl)]; rfl
  · intro z _ hz
    rw [liftGate_eq]
    by_cases hag : Agree e (zeroBits K) z
    · have hB0 : B z (zeroBits K) = 0 := by
        by_contra hne
        apply hz; funext q
        by_cases hq : q ∈ Set.range e
        · exact hB z _ hne q hq
        · exact (hag q hq).symm
      rw [if_pos hag, hB0, mul_zero]
    · rw [if_neg hag, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma supp_layer_list (M : ℕ) (g : Fin M → SU4) (a : Fin M) :
    ∀ L : List (Fin M), (∀ q ∈ L, q ≠ a) →
      Supp ((L.map fun q => liftGate (bp M 0 q) (g q).val).prod) (Set.range (bp M 0 a))
  | [], _ => by simpa using supp_one _
  | b :: L, h => by
    simp only [List.map_cons, List.prod_cons]
    refine supp_mul (supp_lift _ _ _ ?_) (supp_layer_list M g a L fun q hq => h q (List.mem_cons_of_mem _ hq))
    rintro q ⟨c, rfl⟩ ⟨c', hc'⟩
    exact brickPair_disjoint M 0 a b (h b List.mem_cons_self).symm c c' hc'.symm
lemma layer_entry00 (M : ℕ) (g : Fin M → SU4) :
    ∀ L : List (Fin M), L.Nodup →
      ((L.map fun q => liftGate (bp M 0 q) (g q).val).prod) (zeroBits (2 * M)) (zeroBits (2 * M)) =
        (L.map fun q => (g q).val (zeroBits 2) (zeroBits 2)).prod
  | [], _ => by simp
  | a :: L, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    rw [lift_mul_entry00 _ _ _ (supp_layer_list M g a L (fun q hq h => hnd.1 (h ▸ hq))),
      layer_entry00 M g L hnd.2]
lemma circuit_one_entry (M : ℕ) (g : Gates M 1) :
    circuitMat M 1 g (zeroBits (2 * M)) (zeroBits (2 * M)) =
      ∏ q, (g 0 q).val (zeroBits 2) (zeroBits 2) := by
  rw [circuit_succ]
  have : circuitMat M 0 (fun j => g j.castSucc) = 1 := rfl
  rw [this, mul_one]
  unfold layerMat
  rw [layer_entry00 M _ _ (List.nodup_finRange M), Fin.prod_univ_def]
  rfl
lemma haar_e0_moment (N : ℕ) :
    ∫ V, (‖(V.val) (zeroBits N) (zeroBits N)‖ ^ 2) ^ 2 ∂haarSU (Bits N) =
      ∏ i ∈ Finset.range 2, ((1 : ℝ) + i) / ((2 : ℝ) ^ N + i) := by
  have hu : ∑ y, ‖(Pi.single (zeroBits N) (1 : ℂ) : Bits N → ℂ) y‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (zeroBits N)]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have := BrickworkPorterThomas.Convergence.haar_mass_moments N (Pi.single (zeroBits N) 1) hu
    {zeroBits N} 2
  have hmv : ∀ V : SU (Bits N), Matrix.mulVec V.val (Pi.single (zeroBits N) 1) (zeroBits N) =
      V.val (zeroBits N) (zeroBits N) := by
    intro V; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [Finset.sum_singleton, hmv, Finset.card_singleton, Nat.cast_one] at this
  exact this
theorem depth_one (M k : ℕ) (hM : 2 ≤ M) (hk : 3 ≤ k) :
    ¬ IsApproxDesign (circuitLaw M 1) k (designTol M k) := by
  intro hdes
  have hmom := BrickworkPorterThomas.Convergence.design_mass_moments M 1 k 2 {zeroBits (2 * M)}
    (by omega)
  simp only [Finset.sum_singleton] at hmom
  have hcont : Continuous fun U : QMat (2 * M) => (‖U (zeroBits (2 * M)) (zeroBits (2 * M))‖ ^ 2) ^ 2 :=
    ((((continuous_apply _).comp (continuous_apply _)).norm).pow 2).pow 2
  have hc : ∫ U, (‖U (zeroBits (2 * M)) (zeroBits (2 * M))‖ ^ 2) ^ 2 ∂circuitLaw M 1 =
      ((1 : ℝ) / 10) ^ M := by
    rw [integral_circuitLaw M 1 _ hcont]
    have h1 : ∀ g : Gates M 1, (‖circuitMat M 1 g (zeroBits (2 * M)) (zeroBits (2 * M))‖ ^ 2) ^ 2 =
        ∏ i : Fin 1, ∏ q, (‖(g i q).val (zeroBits 2) (zeroBits 2)‖ ^ 2) ^ 2 := by
      intro g
      rw [Fin.prod_univ_one, circuit_one_entry, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
    simp_rw [h1]
    unfold gateLaw
    refine (integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (μ := fun _ : Fin 1 => Measure.pi fun _ : Fin M => haarSU (Bits 2))
      (fun (_ : Fin 1) (h : Fin M → SU4) => ∏ q, (‖(h q).val (zeroBits 2) (zeroBits 2)‖ ^ 2) ^ 2)).trans ?_
    rw [Fin.prod_univ_one, integral_fintype_prod_eq_pow (𝕜 := ℝ)
      (fun V : SU4 => (‖V.val (zeroBits 2) (zeroBits 2)‖ ^ 2) ^ 2), Fintype.card_fin, haar_e0_moment]
    norm_num
  have hh : ∫ U, (‖U (zeroBits (2 * M)) (zeroBits (2 * M))‖ ^ 2) ^ 2 ∂haarLaw (2 * M) =
      ∏ i ∈ Finset.range 2, ((1 : ℝ) + i) / ((2 : ℝ) ^ (2 * M) + i) := by
    unfold haarLaw
    rw [integral_map continuous_subtype_val.measurable.aemeasurable hcont.aestronglyMeasurable]
    exact haar_e0_moment (2 * M)
  rw [hc, hh] at hmom
  have hdes' : designError (circuitLaw M 1) k ≤ (((2 : ℝ) ^ (2 * M))⁻¹) ^ k := hdes
  set d : ℝ := (2 : ℝ) ^ (2 * M) with hd
  have hd4 : d = 4 ^ M := by rw [hd, pow_mul]; norm_num
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hdpos : 0 < d := by linarith
  have hk3 : (d⁻¹) ^ k ≤ (d⁻¹) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) hk
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
    add_zero] at hmom
  have hbound := (abs_le.mp (hmom.trans (hdes'.trans hk3))).2
  set u : ℝ := ((1 : ℝ) / 10) ^ M with hu
  have hupos : 0 < u := by positivity
  have hv : (d⁻¹) ^ 2 = u * ((5 : ℝ) / 8) ^ M := by
    rw [hd4, hu, ← mul_pow, ← inv_pow, ← pow_mul, mul_comm M 2, pow_mul]; norm_num
  have hw : (d⁻¹) ^ 3 = u * ((5 : ℝ) / 32) ^ M := by
    rw [hd4, hu, ← mul_pow, ← inv_pow, ← pow_mul, mul_comm M 3, pow_mul]; norm_num
  have h58 : ((5 : ℝ) / 8) ^ M ≤ ((5 : ℝ) / 8) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
  have h532 : ((5 : ℝ) / 32) ^ M ≤ ((5 : ℝ) / 32) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
  have hhaar_le : 1 / d * ((1 + 1) / (d + 1)) ≤ 2 * (d⁻¹) ^ 2 := by
    rw [inv_pow, div_mul_div_comm]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h58 hupos.le, mul_le_mul_of_nonneg_left h532 hupos.le]
end BPT_F6
open BrickworkPorterThomas.Convergence in
theorem solution (M k : ℕ) (hM : 2 ≤ M) (hk : 3 ≤ k) :
    ¬ IsApproxDesign (circuitLaw M 1) k (designTol M k) :=
  BPT_F6.depth_one M k hM hk
