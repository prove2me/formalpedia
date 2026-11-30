-- Prove2me | solution 1 for PhyloCSP.corollary_8_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:14:00.763162+00:00
-- url     : https://prove2.me/submissions/074ccc22-48ef-4a2c-b19a-ad20a4218701

import Mathlib
import Theorems.hex_13.hex_91.Thm_PhyloCSP_theorem_8_1
import Theorems.hex_c3.hex_4c.Thm_PhyloCSP_theorem_7_4
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.C82Aux

/-- the underlying finite set of a leaf -/
def zs (x : Z) : Finset ℚ := x

/-- min of a symmetric difference is unchanged by adding a large new element. -/
lemma symmDiff_insert_big (A B : Finset ℚ) (q : ℚ) (hA : ∀ x ∈ A, x < q) (hB : ∀ x ∈ B, x < q) :
    symmDiff (insert q A) B = insert q (symmDiff A B) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact h1
    · right; left; exact ⟨h1, h2⟩
    · right; right; push Not at h2; exact ⟨h1, h2.2⟩
  · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨Or.inl rfl, fun h => lt_irrefl _ (hB _ h)⟩
    · left; exact ⟨Or.inr h1, h2⟩
    · right; refine ⟨h1, ?_⟩; push Not
      exact ⟨fun h => lt_irrefl _ (h ▸ hB _ h1), h2⟩

lemma min_insert_big (S : Finset ℚ) (q : ℚ) (hS : S.Nonempty) (hq : ∀ x ∈ S, x < q) :
    (insert q S).min = S.min := by
  rw [Finset.min_insert]
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hS
  rw [hm]
  have : m < q := hq m (Finset.mem_of_min hm)
  exact min_eq_right (by exact_mod_cast this.le)

lemma filter_insert_big (A : Finset ℚ) (q : ℚ) (r : WithTop ℚ) (hr : r ≤ (q : WithTop ℚ)) :
    (insert q A).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < r) =
      A.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < r) := by
  rw [Finset.filter_insert, if_neg (not_lt.mpr hr)]

lemma leafJoin_twin_left (A B : Finset ℚ) (q : ℚ) (hA : ∀ x ∈ A, x < q) (hB : ∀ x ∈ B, x < q)
    (hAB : A ≠ B) : leafJoin (insert q A) B = leafJoin A B := by
  have hne : (symmDiff A B).Nonempty := Finset.symmDiff_nonempty.mpr hAB
  have hlt : ∀ x ∈ symmDiff A B, x < q := by
    intro x hx; rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩; exact hA x h; exact hB x h
  have hmin : (symmDiff (insert q A) B).min = (symmDiff A B).min := by
    rw [symmDiff_insert_big A B q hA hB, min_insert_big _ q hne hlt]
  have hr : (symmDiff A B).min ≤ (q : WithTop ℚ) := by
    obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
    rw [hm]; exact_mod_cast (hlt m (Finset.mem_of_min hm)).le
  unfold leafJoin
  rw [hmin, filter_insert_big A q _ hr]

lemma leafJoin_twin_right (A B : Finset ℚ) (q : ℚ) (hA : ∀ x ∈ A, x < q) (hB : ∀ x ∈ B, x < q)
    (hAB : A ≠ B) : leafJoin B (insert q A) = leafJoin B A := by
  have h := leafJoin_twin_left A B q hA hB hAB
  unfold leafJoin at h ⊢
  have h1 := congrArg Prod.fst h
  simp only at h1
  rw [symmDiff_comm B (insert q A), symmDiff_comm B A, h1]



lemma fraisse_false (a b c : Z) (h : ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c)) : fraisseRel a b c = false := by
  unfold fraisseRel; rw [decide_eq_false_iff_not]
  rintro ⟨h1, h2, h3, _⟩; exact h ⟨h1, h2, h3⟩

lemma fraisse_congr {n : ℕ} (k k' : Fin n → Z) (hk : Function.Injective k)
    (hk' : Function.Injective k')
    (hJ : ∀ a b, a ≠ b → leafJoin (k' a) (k' b) = leafJoin (k a) (k b)) (a b c : Fin n) :
    fraisseRel (k' a) (k' b) (k' c) = fraisseRel (k a) (k b) (k c) := by
  by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · unfold fraisseRel
    rw [hJ a b hd.1, hJ b c hd.2.2, hJ a c hd.2.1]
    simp only [hk.ne_iff, hk'.ne_iff]
  · rw [fraisse_false, fraisse_false]
    · intro h; apply hd; exact ⟨hk.ne_iff.mp h.1, hk.ne_iff.mp h.2.1, hk.ne_iff.mp h.2.2⟩
    · intro h; apply hd; exact ⟨hk'.ne_iff.mp h.1, hk'.ne_iff.mp h.2.1, hk'.ne_iff.mp h.2.2⟩

lemma extend_tuple {n : ℕ} (k k' : Fin n → Z) (hk : Function.Injective k)
    (hk' : Function.Injective k')
    (hC : ∀ a b c, fraisseRel (k' a) (k' b) (k' c) = fraisseRel (k a) (k b) (k c)) :
    ∃ g ∈ AutF, ∀ t, g (k t) = k' t := by
  classical
  let Y1 : Finset Z := Finset.univ.image k
  let Y2 : Finset Z := Finset.univ.image k'
  have mem1 : ∀ y : ↥Y1, ∃ t, k t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  have mem2 : ∀ y : ↥Y2, ∃ t, k' t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  let p1 : ↥Y1 → Fin n := fun y => Classical.choose (mem1 y)
  let p2 : ↥Y2 → Fin n := fun y => Classical.choose (mem2 y)
  have hp1 : ∀ y, k (p1 y) = y := fun y => Classical.choose_spec (mem1 y)
  have hp2 : ∀ y, k' (p2 y) = y := fun y => Classical.choose_spec (mem2 y)
  have hp1k : ∀ t (h : k t ∈ Y1), p1 ⟨k t, h⟩ = t := fun t h => hk (hp1 _)
  have hp2k : ∀ t (h : k' t ∈ Y2), p2 ⟨k' t, h⟩ = t := fun t h => hk' (hp2 _)
  let f : ↥Y1 ≃ ↥Y2 :=
    { toFun := fun y => ⟨k' (p1 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun y => ⟨k (p2 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp2k, hp1]
      right_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp1k, hp2] }
  have hf : ∀ a b c : ↥Y1, fraisseRel ↑(f a) ↑(f b) ↑(f c) = fraisseRel ↑a ↑b ↑c := by
    intro a b c
    show fraisseRel (k' (p1 a)) (k' (p1 b)) (k' (p1 c)) = fraisseRel ↑a ↑b ↑c
    rw [hC, hp1, hp1, hp1]
  obtain ⟨g, hg, hgy⟩ := theorem_7_4.1.2.2.2.2 Y1 Y2 f hf
  refine ⟨g, hg, fun t => ?_⟩
  have := hgy ⟨k t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [this]; show k' (p1 _) = k' t; rw [hp1k]

lemma twin {n : ℕ} (k : Fin n → Z) (hk : Function.Injective k) (i : Fin n) :
    ∃ z : Z, (∀ t, z ≠ k t) ∧ ∀ a b c,
      fraisseRel (Function.update k i z a) (Function.update k i z b) (Function.update k i z c) =
        fraisseRel (k a) (k b) (k c) := by
  classical
  let q : ℚ := 1 + ∑ t, ∑ x ∈ zs (k t), |x|
  have hq : ∀ t, ∀ x ∈ zs (k t), x < q := by
    intro t x hx
    have h1 : |x| ≤ ∑ y ∈ zs (k t), |y| :=
      Finset.single_le_sum (f := fun y => |y|) (fun _ _ => abs_nonneg _) hx
    have h2 : ∑ y ∈ zs (k t), |y| ≤ ∑ t, ∑ y ∈ zs (k t), |y| :=
      Finset.single_le_sum (f := fun t => ∑ y ∈ zs (k t), |y|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ t)
    have := le_abs_self x
    simp only [q]; linarith
  let z : Z := (insert q (zs (k i)) : Finset ℚ)
  have hz : ∀ t, z ≠ k t := by
    intro t h
    have : q ∈ zs (k t) := by
      rw [← h]; exact Finset.mem_insert_self _ _
    exact lt_irrefl _ (hq t q this)
  refine ⟨z, hz, ?_⟩
  have hk' : Function.Injective (Function.update k i z) := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · subst ha; rw [Function.update_self, Function.update_of_ne hb] at hab; exact absurd hab (hz b)
    · subst hb; rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab.symm (hz a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hk hab
  apply fraisse_congr k _ hk hk'
  intro a b hab
  by_cases ha : a = i
  · subst ha
    rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]
    exact leafJoin_twin_left (k a) (k b) q (hq a) (hq b) (hk.ne hab)
  · by_cases hb : b = i
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha]
      exact leafJoin_twin_right (k b) (k a) q (hq b) (hq a) (hk.ne (Ne.symm hab))
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]


instance infZ : Infinite Z := by
  show Infinite (Finset ℚ)
  exact Infinite.of_injective (fun q : ℚ => ({q} : Finset ℚ)) Finset.singleton_injective

end PhyloCSP.C82Aux

open PhyloCSP.C82Aux in
theorem solution {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] [StandardBorelSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : PhyloCSP.Z → Ω → β) (hX : ∀ x, Measurable (X x))
    (hinv : ∀ g ∈ PhyloCSP.AutF, P.map (fun ω x => X (g x) ω) = P.map (fun ω x => X x ω)) :
    ∀ σ : Equiv.Perm PhyloCSP.Z, {x | σ x ≠ x}.Finite →
      P.map (fun ω x => X (σ x) ω) = P.map (fun ω x => X x ω) := by
  classical
  intro σ hσ
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real β
  letI : Denumerable PhyloCSP.Z := Denumerable.ofEncodableOfInfinite PhyloCSP.Z
  let e : ℕ ≃ PhyloCSP.Z := (Denumerable.eqv PhyloCSP.Z).symm
  let W : ℕ → Ω → ℝ := fun n ω => φ (X (e n) ω)
  have mXall : Measurable (fun ω x => X x ω) := measurable_pi_lambda _ hX
  have hW : ∀ n, Measurable (W n) := fun n => hφ.measurable.comp (hX _)
  -- transfer along automorphisms
  have autMap : ∀ g ∈ PhyloCSP.AutF, ∀ {γ : Type} [MeasurableSpace γ] (F : (PhyloCSP.Z → β) → γ),
      Measurable F → P.map (fun ω => F (fun x => X (g x) ω)) = P.map (fun ω => F (fun x => X x ω)) := by
    intro g hg γ _ F hF
    have mg : Measurable (fun ω x => X (g x) ω) := measurable_pi_lambda _ (fun x => hX _)
    have := congrArg (Measure.map F) (hinv g hg)
    rwa [Measure.map_map hF mg, Measure.map_map hF mXall] at this
  have h1 : ∀ i j, P.map (W i) = P.map (W j) := by
    intro i j
    obtain ⟨g, hg, hgt⟩ := extend_tuple (fun _ : Fin 1 => e j) (fun _ : Fin 1 => e i)
      (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b)
      (fun a b c => by
        rw [fraisse_false, fraisse_false] <;>
        · intro h; exact h.1 rfl)
    have := autMap g hg (fun x => φ (x (e j))) (hφ.measurable.comp (measurable_pi_apply _))
    simp only [hgt 0] at this
    exact this
  have h2 : ∀ i j i' j', i ≠ j → i' ≠ j' →
      P.map (fun ω => (W i ω, W j ω)) = P.map (fun ω => (W i' ω, W j' ω)) := by
    intro i j i' j' hij hij'
    have inj : ∀ a b : ℕ, a ≠ b → Function.Injective ![e a, e b] := by
      intro a b hab x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [e.injective.eq_iff]
    have nd : ∀ a b c : Fin 2, ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
      intro a b c ⟨h1, h2, h3⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    obtain ⟨g, hg, hgt⟩ := extend_tuple ![e i', e j'] ![e i, e j] (inj _ _ hij') (inj _ _ hij)
      (fun a b c => by
        rw [fraisse_false, fraisse_false]
        · intro h; apply nd a b c
          exact ⟨fun hab => h.1 (by rw [hab]), fun hac => h.2.1 (by rw [hac]),
            fun hbc => h.2.2 (by rw [hbc])⟩
        · intro h; apply nd a b c
          exact ⟨fun hab => h.1 (by rw [hab]), fun hac => h.2.1 (by rw [hac]),
            fun hbc => h.2.2 (by rw [hbc])⟩)
    have := autMap g hg (fun x => (φ (x (e i')), φ (x (e j'))))
      ((hφ.measurable.comp (measurable_pi_apply _)).prodMk
        (hφ.measurable.comp (measurable_pi_apply _)))
    have g0 := hgt 0; have g1 := hgt 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at g0 g1
    simp only [g0, g1] at this
    exact this
  have h3 : ∀ n : ℕ, 1 ≤ n → ∀ i < n, ∃ j, n ≤ j ∧
      P.map (fun ω (t : Fin n) => W t ω) =
        P.map (fun ω (t : Fin n) => W (if (t : ℕ) = i then j else t) ω) := by
    intro n _ i hi
    let k : Fin n → PhyloCSP.Z := fun t => e t
    have hk : Function.Injective k := fun a b h => Fin.ext (e.injective h)
    obtain ⟨z, hz, hC⟩ := twin k hk ⟨i, hi⟩
    obtain ⟨g, hg, hgt⟩ := extend_tuple k (Function.update k ⟨i, hi⟩ z) hk
      (by
        intro a b hab
        by_cases ha : a = ⟨i, hi⟩ <;> by_cases hb : b = ⟨i, hi⟩
        · rw [ha, hb]
        · subst ha; rw [Function.update_self, Function.update_of_ne hb] at hab
          exact absurd hab (hz b)
        · subst hb; rw [Function.update_self, Function.update_of_ne ha] at hab
          exact absurd hab.symm (hz a)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hk hab) hC
    refine ⟨e.symm z, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      exact hz ⟨e.symm z, hlt⟩ (by simp [k])
    · have := autMap g hg (fun x (t : Fin n) => φ (x (e t)))
        (measurable_pi_lambda _ (fun t => hφ.measurable.comp (measurable_pi_apply _)))
      rw [← this]
      congr 1; funext ω t
      have := hgt t
      simp only [k] at this
      simp only [W]; rw [this]
      by_cases ht : (t : ℕ) = i
      · have : t = ⟨i, hi⟩ := Fin.ext ht
        rw [if_pos ht, this, Function.update_self, Equiv.apply_symm_apply]
      · have : t ≠ ⟨i, hi⟩ := fun h => ht (by rw [h])
        rw [if_neg ht, Function.update_of_ne this]
  have thm := PhyloCSP.theorem_8_1 P W hW h1 h2 h3
  let τ : Equiv.Perm ℕ := e.trans (σ.trans e.symm)
  have hτ : {n | τ n ≠ n}.Finite := by
    refine (hσ.image e.symm).subset ?_
    intro n hn
    refine ⟨e n, ?_, by simp⟩
    intro h; apply hn
    show e.symm (σ (e n)) = n
    rw [h, Equiv.symm_apply_apply]
  have hlaw := thm τ hτ
  have m1 : Measurable (fun ω x => X (σ x) ω) := measurable_pi_lambda _ (fun x => hX _)
  haveI := Measure.isProbabilityMeasure_map (μ := P) m1.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := P) mXall.aemeasurable
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun t ht => ?_) (by simp)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 ht
  rw [Measure.map_apply m1 (hS.cylinder), Measure.map_apply mXall (hS.cylinder)]
  have ms1 : Measurable (fun ω (l : ↥s) => X (σ l) ω) := measurable_pi_lambda _ (fun l => hX _)
  have ms2 : Measurable (fun ω (l : ↥s) => X l ω) := measurable_pi_lambda _ (fun l => hX _)
  have e1 : (fun ω x => X (σ x) ω) ⁻¹' MeasureTheory.cylinder s S =
    (fun ω (l : ↥s) => X (σ l) ω) ⁻¹' S := rfl
  have e2 : (fun ω x => X x ω) ⁻¹' MeasureTheory.cylinder s S =
    (fun ω (l : ↥s) => X l ω) ⁻¹' S := rfl
  rw [e1, e2, ← Measure.map_apply ms1 hS, ← Measure.map_apply ms2 hS]
  congr 1
  haveI := Measure.isProbabilityMeasure_map (μ := P) ms1.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := P) ms2.aemeasurable
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi (fun B hB => ?_) (by simp)
  obtain ⟨A, hA, rfl⟩ := hB
  have hA' : ∀ l, MeasurableSet (A l) := fun l => hA l (Set.mem_univ l)
  rw [Measure.map_apply ms1 (MeasurableSet.univ_pi hA'), Measure.map_apply ms2 (MeasurableSet.univ_pi hA')]
  let Cset : Set (ℕ → ℝ) := {w | ∀ l : ↥s, w (e.symm l) ∈ φ '' A l}
  have hCset : MeasurableSet Cset := by
    have : Cset = ⋂ l : ↥s, (fun w : ℕ → ℝ => w (e.symm l)) ⁻¹' (φ '' A l) := by
      ext w; simp [Cset]
    rw [this]
    exact MeasurableSet.iInter (fun l => measurable_pi_apply _ (hφ.measurableSet_image' (hA' l)))
  have mW1 : Measurable (fun ω n => W (τ n) ω) := measurable_pi_lambda _ (fun n => hW _)
  have mW2 : Measurable (fun ω n => W n ω) := measurable_pi_lambda _ hW
  have p1 : (fun ω (l : ↥s) => X (σ l) ω) ⁻¹' Set.univ.pi A = (fun ω n => W (τ n) ω) ⁻¹' Cset := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_setOf_eq, Cset, W, τ,
      Equiv.trans_apply, Equiv.apply_symm_apply, hφ.injective.mem_set_image]
  have p2 : (fun ω (l : ↥s) => X l ω) ⁻¹' Set.univ.pi A = (fun ω n => W n ω) ⁻¹' Cset := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_setOf_eq, Cset, W,
      Equiv.apply_symm_apply, hφ.injective.mem_set_image]
  rw [p1, p2, ← Measure.map_apply mW1 hCset, ← Measure.map_apply mW2 hCset, hlaw]
