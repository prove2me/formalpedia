-- Prove2me | solution 1 for PhyloCSP.lemma_10_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:58:15.329525+00:00
-- url     : https://prove2.me/submissions/b1919d26-8042-400c-873b-d501316eb367

import Mathlib
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF
import Definitions.hex_2b.hex_34.Def_PhyloCSP_sampledOrder
import Definitions.hex_a8.hex_24.Def_PhyloCSP_IsConvexOrder

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.L101Aux
open PhyloCSP

section Tree
variable {X : Type} {C : X → X → X → Bool}

theorem mem_cl {a b z : X} : z ∈ clusterSet C a b ↔ (z = a ∨ z = b ∨ C z a b = false) := Iff.rfl

theorem mem_cl_left (a b : X) : a ∈ clusterSet C a b := Or.inl rfl
theorem mem_cl_right (a b : X) : b ∈ clusterSet C a b := Or.inr (Or.inl rfl)

theorem t_false (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · rw [hT.2.2.2 x y z (Or.inl he)] at h; exact absurd h (by simp)
  · rw [hT.2.2.2 x y z (Or.inr (Or.inl he))] at h; exact absurd h (by simp)
  · rw [hT.2.2.2 x y z (Or.inr (Or.inr he))] at h; exact absurd h (by simp)

theorem t_symm (hT : IsTreeRel C) (x y z : X) : C x y z = C x z y := by
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · have := hT.1 x y z h
    cases hx : C x y z <;> cases hy : C x z y <;> simp_all
  · have h' : (x = y ∨ x = z ∨ y = z) := by tauto
    rw [hT.2.2.2 x y z h', hT.2.2.2 x z y (by tauto)]

theorem t_out (hT : IsTreeRel C) {x y z : X} (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    C x y z = true ∨ C y x z = true ∨ C z x y = true := (hT.2.1 x y z h).1

theorem t_ex12 (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) : C y x z = false := by
  have hd := t_false hT h
  have := (hT.2.1 x y z hd).2.1
  cases hc : C y x z <;> simp_all

theorem t_ex13 (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) : C z x y = false := by
  have hd := t_false hT h
  have := (hT.2.1 x y z hd).2.2.1
  cases hc : C z x y <;> simp_all

theorem cl_symm (hT : IsTreeRel C) (a b : X) : clusterSet C a b = clusterSet C b a := by
  ext z; simp only [mem_cl, t_symm hT z a b]; tauto

theorem i0 (hT : IsTreeRel C) {z a b w : X} (hz : C z a b = true) (hw : w ∈ clusterSet C a b)
    (hwa : w ≠ a) : C z a w = true := by
  obtain ⟨hza, hzb, hab⟩ := t_false hT hz
  by_cases hwb : w = b
  · subst hwb; exact hz
  rcases mem_cl.1 hw with h | h | h
  · exact absurd h hwa
  · exact absurd h hwb
  have hzw : z ≠ w := by rintro rfl; rw [hz] at h; exact absurd h (by simp)
  have h3 := hT.2.2.1 z b a w ⟨hzb, hza, hzw, Ne.symm hab, Ne.symm hwb, Ne.symm hwa⟩
    (by rw [t_symm hT]; exact hz)
  rw [t_symm hT w b a, h] at h3
  simp only [Bool.false_eq_true, or_false] at h3
  rw [t_symm hT]; exact h3

theorem cl_sub (hT : IsTreeRel C) {a b u v : X} (hab : a ≠ b) (hu : u ∈ clusterSet C a b)
    (hv : v ∈ clusterSet C a b) (huv : u ≠ v) : clusterSet C u v ⊆ clusterSet C a b := by
  intro z hz
  by_contra hn
  rw [mem_cl] at hn
  have hza : z ≠ a := fun h => hn (Or.inl h)
  have hzb : z ≠ b := fun h => hn (Or.inr (Or.inl h))
  have hzab : C z a b = true := by
    cases h : C z a b
    · exact absurd (Or.inr (Or.inr h)) hn
    · rfl
  have hzu : z ≠ u := by rintro rfl; exact hn (mem_cl.1 hu)
  have hzv : z ≠ v := by rintro rfl; exact hn (mem_cl.1 hv)
  have key : C z u v = true := by
    by_cases hua : u = a
    · subst hua
      exact i0 hT hzab hv (Ne.symm huv)
    by_cases hva : v = a
    · subst hva
      rw [t_symm hT]; exact i0 hT hzab hu huv
    have h1 := i0 hT hzab hu hua
    have h2 := i0 hT hzab hv hva
    have h3 := hT.2.2.1 z a u v ⟨hza, hzu, hzv, Ne.symm hua, Ne.symm hva, huv⟩ h1
    have h4 := hT.2.2.1 z a v u ⟨hza, hzv, hzu, Ne.symm hva, Ne.symm hua, Ne.symm huv⟩ h2
    rcases h3 with h3 | h3
    · rw [t_symm hT]; exact h3
    rcases h4 with h4 | h4
    · exact h4
    exfalso
    rw [t_symm hT] at h3 h4
    exact (hT.2.1 u v a ⟨huv, hua, hva⟩).2.1 ⟨h4, h3⟩
  rcases mem_cl.1 hz with h | h | h
  · exact hzu h
  · exact hzv h
  · rw [key] at h; exact absurd h (by simp)

theorem cl_eq_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterSet C x y = clusterSet C x z := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hy : y ∈ clusterSet C x z := mem_cl.2 (Or.inr (Or.inr (t_ex12 hT h)))
  have hz : z ∈ clusterSet C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  apply Set.Subset.antisymm
  · exact cl_sub hT hxz (mem_cl_left x z) hy hxy
  · exact cl_sub hT hxy (mem_cl_left x y) hz hxz

theorem cl_ssub_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterSet C y z ⊆ clusterSet C x y ∧ clusterSet C y z ≠ clusterSet C x y := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hz : z ∈ clusterSet C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  refine ⟨cl_sub hT hxy (mem_cl_right x y) hz hyz, ?_⟩
  intro he
  have : x ∈ clusterSet C y z := he ▸ mem_cl_left x y
  rcases mem_cl.1 this with h' | h' | h'
  · exact hxy h'
  · exact hxz h'
  · rw [h] at h'; exact absurd h' (by simp)

/-- Same side relation inside a cluster `K`. -/
def SS (C : X → X → X → Bool) (K : Set X) (x y : X) : Prop :=
  x = y ∨ clusterSet C x y ≠ K

theorem ss_symm (hT : IsTreeRel C) {K : Set X} {x y : X} : SS C K x y ↔ SS C K y x := by
  unfold SS; rw [cl_symm hT x y]; constructor <;> rintro (h | h) <;>
    first | exact Or.inl h.symm | exact Or.inr h

theorem ss_trans (hT : IsTreeRel C) {K : Set X} (hK : ∃ a b, a ≠ b ∧ K = clusterSet C a b)
    {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    SS C K x y → SS C K y z → SS C K x z := by
  obtain ⟨a, b, hab, rfl⟩ := hK
  intro h1 h2
  by_cases hxy : x = y
  · subst hxy; exact h2
  by_cases hyz : y = z
  · subst hyz; exact h1
  by_cases hxz : x = z
  · exact Or.inl hxz
  have h1 : clusterSet C x y ≠ clusterSet C a b := h1.resolve_left hxy
  have h2 : clusterSet C y z ≠ clusterSet C a b := h2.resolve_left hyz
  right
  intro h3
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact h1 ((cl_eq_of_out hT h).trans h3)
  · have e1 := cl_ssub_of_out hT h
    have e2 : clusterSet C y x ⊆ clusterSet C a b := cl_sub hT hab hy hx (Ne.symm hxy)
    exact e1.2 (Set.Subset.antisymm e1.1 (h3 ▸ e2))
  · have e := cl_eq_of_out hT h
    rw [cl_symm hT z x, h3, cl_symm hT z y] at e
    exact h2 e.symm

theorem ss_two (hT : IsTreeRel C) {K : Set X} {x y z : X} :
    ¬ SS C K x y → ¬ SS C K y z → SS C K x z := by
  intro h1 h2
  unfold SS at h1 h2
  push Not at h1 h2
  obtain ⟨hxy, h1⟩ := h1
  obtain ⟨hyz, h2⟩ := h2
  by_cases hxz : x = z
  · exact Or.inl hxz
  right
  intro h3
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact (cl_ssub_of_out hT h).2 (h2.trans h1.symm)
  · have e := (cl_ssub_of_out hT h).2
    rw [cl_symm hT y x, h1, h3] at e
    exact e rfl
  · have e := (cl_ssub_of_out hT h).2
    rw [cl_symm hT z x, h1, h3] at e
    exact e rfl

theorem ss_xor (hT : IsTreeRel C) {K : Set X} (hK : ∃ a b, a ≠ b ∧ K = clusterSet C a b)
    {x a b : X} (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K) :
    SS C K x b ↔ (SS C K x a ↔ SS C K a b) := by
  by_cases hab : SS C K a b
  · simp only [hab, iff_true]
    constructor
    · intro hxb; exact ss_trans hT hK hx hb ha hxb ((ss_symm hT).1 hab)
    · intro hxa; exact ss_trans hT hK hx ha hb hxa hab
  · simp only [hab, iff_false]
    constructor
    · intro hxb hxa; exact hab (ss_trans hT hK ha hx hb ((ss_symm hT).1 hxa) hxb)
    · intro hxa; exact ss_two hT hxa hab

/-- Cone membership at a representative pair `(u, v)` is the same-side relation with `u`. -/
theorem incone_iff (hT : IsTreeRel C) {u v x : X} (huv : u ≠ v) (hx : x ∈ clusterSet C u v) :
    (x = u ∨ C v x u = true) ↔ SS C (clusterSet C u v) x u := by
  by_cases hxu : x = u
  · simp [hxu, SS]
  simp only [hxu, false_or, SS]
  constructor
  · intro h
    have e1 := (cl_ssub_of_out hT h).2
    rw [cl_eq_of_out hT h, cl_symm hT v u] at e1
    exact e1
  · intro h
    by_contra hn
    apply h
    by_cases hxv : x = v
    · subst hxv; exact cl_symm hT x u
    have hxuv : C x u v = false := by
      rcases mem_cl.1 hx with h' | h' | h'
      · exact absurd h' hxu
      · exact absurd h' hxv
      · exact h'
    have hd : x ≠ u ∧ x ≠ v ∧ u ≠ v := ⟨hxu, hxv, huv⟩
    rcases t_out hT hd with h' | h' | h'
    · rw [hxuv] at h'; exact absurd h' (by simp)
    · rw [cl_symm hT x u]; exact (cl_eq_of_out hT h')
    · exact absurd h' hn

end Tree

section Rep

theorem rep_spec (D : Z → Z → Z → Bool) {x y : Z} (hxy : x ≠ y) :
    (repPair D x y).1 ≠ (repPair D x y).2 ∧
      clusterSet D (repPair D x y).1 (repPair D x y).2 = clusterSet D x y := by
  unfold repPair
  rw [dif_pos hxy]
  exact (Function.argminOn_mem (fun p : Z × Z => Encodable.encode p)
    {p : Z × Z | p.1 ≠ p.2 ∧ clusterSet D p.1 p.2 = clusterSet D x y} _ :)

theorem rep_congr (D : Z → Z → Z → Bool) {x y x' y' : Z} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h : clusterSet D x y = clusterSet D x' y') : repPair D x y = repPair D x' y' := by
  unfold repPair
  rw [dif_pos hxy, dif_pos hxy']
  have key : ∀ (s t : Set (Z × Z)) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      Function.argminOn (fun p : Z × Z => Encodable.encode p) s hs =
        Function.argminOn (fun p : Z × Z => Encodable.encode p) t ht := by
    rintro s t hs ht rfl; rfl
  apply key
  rw [h]

/-- Never-between at `a` for `b, c` with outgroup `b` is a constant parity of two coins. -/
theorem never_between_xor {D : Z → Z → Z → Bool} (hT : IsTreeRel D) {a b c : Z}
    (hbac : D b a c = true) (c0 : ℕ × (Z × Z) → Bool) :
    repPair D a b ≠ repPair D a c ∧ ∃ ε : Bool, ∀ j : ℕ,
      (¬ Between (sampledOrder D c0 j) a b c ↔
        (c0 (j, repPair D a b) == c0 (j, repPair D a c)) = ε) := by
  classical
  obtain ⟨hba, hbc, hac⟩ := t_false hT hbac
  set r := repPair D a b with hr_def
  set q := repPair D a c with hq_def
  obtain ⟨hr1, hr2⟩ := rep_spec D (Ne.symm hba)
  obtain ⟨hq1, hq2⟩ := rep_spec D hac
  rw [← hr_def] at hr1 hr2
  rw [← hq_def] at hq1 hq2
  have hrba : repPair D b a = r := rep_congr D hba (Ne.symm hba) (cl_symm hT b a)
  have hqca : repPair D c a = q := rep_congr D (Ne.symm hac) hac (cl_symm hT c a)
  have hbK : b ∉ clusterSet D a c := by
    rintro (h | h | h)
    · exact hba h
    · exact hbc h
    · rw [hbac] at h; exact absurd h (by simp)
  refine ⟨?_, ?_⟩
  · intro hrq
    apply hbK
    rw [← hq2, ← hrq, hr2]
    exact mem_cl_right a b
  -- cone facts
  set Kr := clusterSet D a b
  set Kq := clusterSet D a c
  have hKr : ∃ u v, u ≠ v ∧ Kr = clusterSet D u v := ⟨r.1, r.2, hr1, hr2.symm⟩
  have hKq : ∃ u v, u ≠ v ∧ Kq = clusterSet D u v := ⟨q.1, q.2, hq1, hq2.symm⟩
  have haKr : a ∈ Kr := mem_cl_left a b
  have hbKr : b ∈ Kr := mem_cl_right a b
  have hr1K : r.1 ∈ Kr := hr2 ▸ mem_cl_left r.1 r.2
  have haKq : a ∈ Kq := mem_cl_left a c
  have hcKq : c ∈ Kq := mem_cl_right a c
  have hq1K : q.1 ∈ Kq := hq2 ▸ mem_cl_left q.1 q.2
  have hPa : (a = r.1 ∨ D r.2 a r.1 = true) ↔ SS D Kr a r.1 := by
    rw [← hr2]; exact incone_iff hT hr1 (hr2 ▸ haKr)
  have hPb : (b = r.1 ∨ D r.2 b r.1 = true) ↔ SS D Kr b r.1 := by
    rw [← hr2]; exact incone_iff hT hr1 (hr2 ▸ hbKr)
  have hQa : (a = q.1 ∨ D q.2 a q.1 = true) ↔ SS D Kq a q.1 := by
    rw [← hq2]; exact incone_iff hT hq1 (hq2 ▸ haKq)
  have hQc : (c = q.1 ∨ D q.2 c q.1 = true) ↔ SS D Kq c q.1 := by
    rw [← hq2]; exact incone_iff hT hq1 (hq2 ▸ hcKq)
  have hnba : ¬ SS D Kr b a := by
    rintro (h | h)
    · exact hba h
    · exact h (cl_symm hT b a)
  have hnca : ¬ SS D Kq c a := by
    rintro (h | h)
    · exact hac h.symm
    · exact h (cl_symm hT c a)
  have xb := ss_xor hT hKr (x := b) (a := a) (b := r.1) hbKr haKr hr1K
  have xc := ss_xor hT hKq (x := c) (a := a) (b := q.1) hcKq haKq hq1K
  simp only [hnba, false_iff] at xb
  simp only [hnca, false_iff] at xc
  refine ⟨decide ¬ (SS D Kr b r.1 ↔ SS D Kq a q.1), fun j => ?_⟩
  have e1 : sampledOrder D c0 j b a ↔ (SS D Kr b r.1 ↔ c0 (j, r) = true) := by
    unfold sampledOrder; rw [hrba, ← hPb]; simp [hba]
  have e2 : sampledOrder D c0 j a b ↔ (SS D Kr a r.1 ↔ c0 (j, r) = true) := by
    unfold sampledOrder; rw [← hr_def, ← hPa]; simp [Ne.symm hba]
  have e3 : sampledOrder D c0 j a c ↔ (SS D Kq a q.1 ↔ c0 (j, q) = true) := by
    unfold sampledOrder; rw [← hq_def, ← hQa]; simp [hac]
  have e4 : sampledOrder D c0 j c a ↔ (SS D Kq c q.1 ↔ c0 (j, q) = true) := by
    unfold sampledOrder; rw [hqca, ← hQc]; simp [Ne.symm hac]
  unfold Between
  rw [e1, e2, e3, e4]
  by_cases h1 : SS D Kr b r.1 <;> by_cases h2 : SS D Kq a q.1 <;>
    cases c0 (j, r) <;> cases c0 (j, q) <;> simp_all

end Rep

section Conv

/-- Convexity direction: if `a` is the outgroup of `b, c`, then `a` is never between them. -/
theorem convex_dir {D : Z → Z → Z → Bool} (hT : IsTreeRel D) {a b c : Z}
    (habc : D a b c = true) (c0 : ℕ × (Z × Z) → Bool) (j : ℕ) :
    ¬ Between (sampledOrder D c0 j) a b c := by
  classical
  obtain ⟨hab, hac, hbc⟩ := t_false hT habc
  set r := repPair D a b with hr_def
  obtain ⟨hr1, hr2⟩ := rep_spec D hab
  rw [← hr_def] at hr1 hr2
  have hcl : clusterSet D a b = clusterSet D a c := cl_eq_of_out hT habc
  have hrba : repPair D b a = r := rep_congr D (Ne.symm hab) hab (cl_symm hT b a)
  have hrac : repPair D a c = r := rep_congr D hac hab hcl.symm
  have hrca : repPair D c a = r := rep_congr D (Ne.symm hac) hab (by rw [cl_symm hT c a, hcl])
  set K := clusterSet D a b
  have hK : ∃ u v, u ≠ v ∧ K = clusterSet D u v := ⟨r.1, r.2, hr1, hr2.symm⟩
  have haK : a ∈ K := mem_cl_left a b
  have hbK : b ∈ K := mem_cl_right a b
  have hcK : c ∈ K := by rw [hcl]; exact mem_cl_right a c
  have hr1K : r.1 ∈ K := hr2 ▸ mem_cl_left r.1 r.2
  have hP : ∀ x ∈ K, (x = r.1 ∨ D r.2 x r.1 = true) ↔ SS D K x r.1 := by
    intro x hx; rw [← hr2]; exact incone_iff hT hr1 (hr2 ▸ hx)
  have hnba : ¬ SS D K b a := by
    rintro (h | h)
    · exact hab h.symm
    · exact h (cl_symm hT b a)
  have hscb : SS D K c b := by
    right
    have e := (cl_ssub_of_out hT habc).2
    rwa [cl_symm hT c b]
  have xb := ss_xor hT hK (x := b) (a := a) (b := r.1) hbK haK hr1K
  have xc := ss_xor hT hK (x := c) (a := b) (b := r.1) hcK hbK hr1K
  simp only [hnba, false_iff] at xb
  simp only [hscb, true_iff] at xc
  have e1 : sampledOrder D c0 j b a ↔ (SS D K b r.1 ↔ c0 (j, r) = true) := by
    unfold sampledOrder; rw [hrba, ← hP b hbK]; simp [Ne.symm hab]
  have e2 : sampledOrder D c0 j a b ↔ (SS D K a r.1 ↔ c0 (j, r) = true) := by
    unfold sampledOrder; rw [← hr_def, ← hP a haK]; simp [hab]
  have e3 : sampledOrder D c0 j a c ↔ (SS D K a r.1 ↔ c0 (j, r) = true) := by
    unfold sampledOrder; rw [hrac, ← hP a haK]; simp [hac]
  have e4 : sampledOrder D c0 j c a ↔ (SS D K c r.1 ↔ c0 (j, r) = true) := by
    unfold sampledOrder; rw [hrca, ← hP c hcK]; simp [Ne.symm hac]
  unfold Between
  rw [e1, e2, e3, e4]
  by_cases h1 : SS D K b r.1 <;> cases c0 (j, r) <;> simp_all

theorem between_swap {lt : Z → Z → Prop} {a b c : Z} (h : Between lt a b c) :
    Between lt a c b := by
  unfold Between at *; tauto

end Conv

section Meas
open scoped ENNReal
open Filter Topology

instance fairCoin_prob : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance

instance coinMeasure_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  unfold fairCoin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply]

theorem meas_pairbeq (r q : Z × Z) : Measurable (fun d : Z × Z → Bool => d r == d q) := by
  have h1 : Measurable (fun d : Z × Z → Bool => (d r, d q)) :=
    (measurable_pi_apply r).prodMk (measurable_pi_apply q)
  exact (measurable_of_countable (fun p : Bool × Bool => p.1 == p.2)).comp h1

theorem pair_le (r q : Z × Z) (hrq : r ≠ q) (ε : Bool) :
    (Measure.infinitePi fun _ : Z × Z => fairCoin) {d | (d r == d q) = ε} ≤ 1 - 2⁻¹ * 2⁻¹ := by
  classical
  set S := {d : Z × Z → Bool | (d r == d q) = ε}
  have hS : MeasurableSet S := meas_pairbeq r q (measurableSet_singleton ε)
  set t : Z × Z → Set Bool := fun i => if i = r then {true} else {!ε}
  have hB : Set.pi (({r, q} : Finset (Z × Z)) : Set (Z × Z)) t ⊆ Sᶜ := by
    intro d hd
    have h1 : d r ∈ t r := hd r (by simp)
    have h2 : d q ∈ t q := hd q (by simp)
    simp only [t, if_pos rfl, if_neg (Ne.symm hrq), Set.mem_singleton_iff] at h1 h2
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, h1, h2]
    cases ε <;> simp
  have hBm : (Measure.infinitePi fun _ : Z × Z => fairCoin)
      (Set.pi (({r, q} : Finset (Z × Z)) : Set (Z × Z)) t) = 2⁻¹ * 2⁻¹ := by
    rw [Measure.infinitePi_pi _ (fun i _ => by
      simp only [t]; split_ifs <;> exact measurableSet_singleton _)]
    rw [Finset.prod_pair hrq]
    simp only [t, if_pos rfl, if_neg (Ne.symm hrq), fairCoin_singleton]
  have hc := prob_compl_eq_one_sub (μ := Measure.infinitePi fun _ : Z × Z => fairCoin) hS.compl
  rw [compl_compl] at hc
  rw [hc]
  exact tsub_le_tsub_left (hBm ▸ measure_mono hB) 1

theorem coin_null (r q : Z × Z) (hrq : r ≠ q) (ε : Bool) :
    coinMeasure {c | ∀ j : ℕ, (c (j, r) == c (j, q)) = ε} = 0 := by
  set g : (Z × Z → Bool) → Bool := fun d => d r == d q
  have hg : Measurable g := meas_pairbeq r q
  set ρ := (Measure.infinitePi fun _ : Z × Z => fairCoin).map g
  have hρ : ρ {ε} ≤ 1 - 2⁻¹ * 2⁻¹ := by
    simp only [ρ]
    rw [Measure.map_apply hg (measurableSet_singleton ε)]
    exact pair_le r q hrq ε
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hcur : coinMeasure.map (MeasurableEquiv.curry ℕ (Z × Z) Bool) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Z × Z => fairCoin)) :=
    Measure.infinitePi_map_curry (X := Bool) (fun (_ : ℕ) (_ : Z × Z) => fairCoin)
  have hG : Measurable (fun (x : ℕ → Z × Z → Bool) (j : ℕ) => g (x j)) := by
    rw [measurable_pi_iff]; intro j; exact hg.comp (measurable_pi_apply j)
  have hmap : (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Z × Z => fairCoin))).map
      (fun (x : ℕ → Z × Z → Bool) (j : ℕ) => g (x j)) = Measure.infinitePi (fun _ : ℕ => ρ) :=
    Measure.infinitePi_map_pi _ (fun _ => hg)
  set T : (ℕ × (Z × Z) → Bool) → (ℕ → Bool) :=
    (fun (x : ℕ → Z × Z → Bool) (j : ℕ) => g (x j)) ∘ (MeasurableEquiv.curry ℕ (Z × Z) Bool)
  have hT : Measurable T := hG.comp (MeasurableEquiv.measurable _)
  have hTmap : coinMeasure.map T = Measure.infinitePi (fun _ : ℕ => ρ) := by
    rw [← hmap, ← hcur, Measure.map_map hG (MeasurableEquiv.measurable _)]
  have hbound : ∀ n : ℕ, coinMeasure {c | ∀ j : ℕ, (c (j, r) == c (j, q)) = ε} ≤
      (1 - 2⁻¹ * 2⁻¹) ^ n := by
    intro n
    have hA : MeasurableSet (Set.pi ((Finset.range n : Finset ℕ) : Set ℕ)
        (fun _ : ℕ => ({ε} : Set Bool))) :=
      MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton ε)
    have hsub : {c : ℕ × (Z × Z) → Bool | ∀ j : ℕ, (c (j, r) == c (j, q)) = ε} ⊆
        T ⁻¹' (Set.pi ((Finset.range n : Finset ℕ) : Set ℕ) (fun _ : ℕ => ({ε} : Set Bool))) := by
      intro c hc j _
      exact hc j
    calc coinMeasure {c | ∀ j : ℕ, (c (j, r) == c (j, q)) = ε}
        ≤ coinMeasure (T ⁻¹' (Set.pi ((Finset.range n : Finset ℕ) : Set ℕ)
            (fun _ : ℕ => ({ε} : Set Bool)))) := measure_mono hsub
      _ = (coinMeasure.map T) (Set.pi ((Finset.range n : Finset ℕ) : Set ℕ)
            (fun _ : ℕ => ({ε} : Set Bool))) := (Measure.map_apply hT hA).symm
      _ = ρ {ε} ^ n := by
          rw [hTmap, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton ε)]
          simp
      _ ≤ (1 - 2⁻¹ * 2⁻¹) ^ n := pow_le_pow_left₀ (by simp) hρ n
  have hk : (1 : ℝ≥0∞) - 2⁻¹ * 2⁻¹ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hk) hbound)
    (by simp)

theorem key_ae (μ : Measure (Z → Z → Z → Bool)) [IsProbabilityMeasure μ] (a b c : Z) :
    ∀ᵐ ω ∂(μ.prod coinMeasure), IsTreeRel ω.1 → ω.1 b a c = true →
      ∃ j : ℕ, Between (sampledOrder ω.1 ω.2 j) a b c := by
  rw [ae_iff]
  set E : Set (ℕ × (Z × Z) → Bool) := ⋃ (x : {x : (Z × Z) × (Z × Z) // x.1 ≠ x.2}) (ε : Bool),
    {c | ∀ j : ℕ, (c (j, x.1.1) == c (j, x.1.2)) = ε}
  have hE : coinMeasure E = 0 :=
    measure_iUnion_null (fun x => measure_iUnion_null (fun ε => coin_null x.1.1 x.1.2 x.2 ε))
  apply measure_mono_null (t := Set.univ ×ˢ E)
  · intro ω hω
    obtain ⟨hT, hb, hnb⟩ : IsTreeRel ω.1 ∧ ω.1 b a c = true ∧
        ∀ j : ℕ, ¬ Between (sampledOrder ω.1 ω.2 j) a b c := by
      by_contra hc
      apply hω
      intro hT hb
      by_contra hn
      push Not at hn
      exact hc ⟨hT, hb, hn⟩
    obtain ⟨hrq, ε, hε⟩ := never_between_xor hT hb ω.2
    refine ⟨trivial, ?_⟩
    simp only [E, Set.mem_iUnion]
    exact ⟨⟨(repPair ω.1 a b, repPair ω.1 a c), hrq⟩, ε, fun j => (hε j).1 (hnb j)⟩
  · rw [Measure.prod_prod, hE, mul_zero]

theorem meas_decide {α : Type} [MeasurableSpace α] (p : α → Prop) [inst : ∀ a, Decidable (p a)]
    (hp : MeasurableSet {a | p a}) : Measurable (fun a => decide (p a)) := by
  refine measurable_to_countable' (fun x => ?_)
  cases x
  · have : (fun a => decide (p a)) ⁻¹' {false} = {a | p a}ᶜ := by ext a; simp
    rw [this]; exact hp.compl
  · have : (fun a => decide (p a)) ⁻¹' {true} = {a | p a} := by ext a; simp
    rw [this]; exact hp

end Meas

end PhyloCSP.L101Aux

open MeasureTheory PhyloCSP PhyloCSP.L101Aux

open Classical in
theorem solution (μ : Measure (Z → Z → Z → Bool)) (hμ : IsTransformationOfF μ) :
    haveI : IsProbabilityMeasure μ := hμ.1
    (∀ᵐ ω ∂(μ.prod coinMeasure), ∀ a b c : Z, a ≠ b → a ≠ c → b ≠ c →
      (ω.1 a b c = true ↔ ∀ j : ℕ, ¬ Between (sampledOrder ω.1 ω.2 j) a b c)) ∧
    ∃ Φ : (ℕ → Z → Z → Bool) → (Z → Z → Z → Bool), Measurable Φ ∧
      ∀ᵐ ω ∂(μ.prod coinMeasure),
        ω.1 = Φ (fun j u v => decide (sampledOrder ω.1 ω.2 j u v)) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hTree : ∀ᵐ ω ∂(μ.prod coinMeasure), IsTreeRel ω.1 := by
    have h := hμ.2
    rw [ae_iff] at h ⊢
    have : {ω : (Z → Z → Z → Bool) × (ℕ × (Z × Z) → Bool) | ¬ IsTreeRel ω.1} =
        {D | ¬ IsTreeRel D} ×ˢ Set.univ := by ext; simp
    rw [this, Measure.prod_prod, h, zero_mul]
  have hall : ∀ᵐ ω ∂(μ.prod coinMeasure), ∀ a b c : Z, IsTreeRel ω.1 → ω.1 b a c = true →
      ∃ j : ℕ, Between (sampledOrder ω.1 ω.2 j) a b c :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => ae_all_iff.2 fun c => key_ae μ a b c
  have h1 : ∀ᵐ ω ∂(μ.prod coinMeasure), ∀ a b c : Z, a ≠ b → a ≠ c → b ≠ c →
      (ω.1 a b c = true ↔ ∀ j : ℕ, ¬ Between (sampledOrder ω.1 ω.2 j) a b c) := by
    filter_upwards [hTree, hall] with ω hT hk a b c hab hac hbc
    constructor
    · intro h j
      exact convex_dir hT h ω.2 j
    · intro h
      by_contra hf
      rcases t_out hT ⟨hab, hac, hbc⟩ with h' | h' | h'
      · exact hf h'
      · obtain ⟨j, hj⟩ := hk a b c hT h'
        exact h j hj
      · obtain ⟨j, hj⟩ := hk a c b hT h'
        exact h j (between_swap hj)
  refine ⟨h1, fun o a b c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ j : ℕ, ¬ Between (fun u v => o j u v = true) a b c), ?_, ?_⟩
  · have hm : ∀ (j : ℕ) (x y : Z), MeasurableSet {o : ℕ → Z → Z → Bool | o j x y = true} :=
      fun j x y => by
        have hf : Measurable (fun o : ℕ → Z → Z → Bool => o j x y) := by fun_prop
        exact hf (measurableSet_singleton true)
    rw [measurable_pi_iff]; intro a
    rw [measurable_pi_iff]; intro b
    rw [measurable_pi_iff]; intro c
    apply meas_decide
    have hB : ∀ j : ℕ, MeasurableSet
        {o : ℕ → Z → Z → Bool | ¬ Between (fun u v => o j u v = true) a b c} := by
      intro j
      have : {o : ℕ → Z → Z → Bool | ¬ Between (fun u v => o j u v = true) a b c} =
          (({o | o j b a = true} ∩ {o | o j a c = true}) ∪
            ({o | o j c a = true} ∩ {o | o j a b = true}))ᶜ := by
        ext o; simp [Between]
      rw [this]
      exact (((hm _ _ _).inter (hm _ _ _)).union ((hm _ _ _).inter (hm _ _ _))).compl
    have : {o : ℕ → Z → Z → Bool | a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ j : ℕ, ¬ Between (fun u v => o j u v = true) a b c} =
        {_o | a ≠ b ∧ a ≠ c ∧ b ≠ c} ∩
          ⋂ j : ℕ, {o : ℕ → Z → Z → Bool | ¬ Between (fun u v => o j u v = true) a b c} := by
      ext o; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
    rw [this]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter hB)
  · filter_upwards [h1, hTree] with ω h hT
    funext a b c
    by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · have := h a b c hd.1 hd.2.1 hd.2.2
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [decide_eq_true_eq]
      rw [this]
      tauto
    · rw [hT.2.2.2 a b c (by tauto)]
      symm
      rw [decide_eq_false_iff_not]
      tauto
