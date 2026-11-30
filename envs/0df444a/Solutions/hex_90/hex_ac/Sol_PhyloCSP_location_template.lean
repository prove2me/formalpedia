-- Prove2me | solution 1 for PhyloCSP.location_template
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:50:25.965775+00:00
-- url     : https://prove2.me/submissions/5abe2557-ef79-4949-8da1-6c25f6dcd594

import Mathlib
import Definitions.hex_25.hex_2d.Def_PhyloCSP_psiRel
import Definitions.hex_80.hex_ec.Def_PhyloCSP_IsTreeRel
import Definitions.hex_ec.hex_b1.Def_PhyloCSP_Pattern
import Definitions.hex_aa.hex_50.Def_PhyloCSP_rawOut

set_option maxHeartbeats 400000

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP PhyloCSP.Template

section Tree
variable {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool}

theorem mem_cl {a b z : X} : z ∈ clusterOf C a b ↔ (z = a ∨ z = b ∨ C z a b = false) := by
  simp [clusterOf]

theorem mem_cl_right (a b : X) : b ∈ clusterOf C a b := by simp [clusterOf]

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

theorem cl_symm (hT : IsTreeRel C) (a b : X) : clusterOf C a b = clusterOf C b a := by
  ext z; simp only [mem_cl, t_symm hT z a b]; tauto

theorem i0 (hT : IsTreeRel C) {z a b w : X} (hz : C z a b = true) (hw : w ∈ clusterOf C a b)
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

theorem cl_sub (hT : IsTreeRel C) {a b u v : X} (hab : a ≠ b) (hu : u ∈ clusterOf C a b)
    (hv : v ∈ clusterOf C a b) (huv : u ≠ v) : clusterOf C u v ⊆ clusterOf C a b := by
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
    clusterOf C x y = clusterOf C x z := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hy : y ∈ clusterOf C x z := mem_cl.2 (Or.inr (Or.inr (t_ex12 hT h)))
  have hz : z ∈ clusterOf C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  apply subset_antisymm
  · exact cl_sub hT hxz (mem_clusterOf_left C x z) hy hxy
  · exact cl_sub hT hxy (mem_clusterOf_left C x y) hz hxz

theorem cl_ssub_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterOf C y z ⊆ clusterOf C x y ∧ clusterOf C y z ≠ clusterOf C x y := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hz : z ∈ clusterOf C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  refine ⟨cl_sub hT hxy (mem_cl_right x y) hz hyz, ?_⟩
  intro he
  have : x ∈ clusterOf C y z := he ▸ mem_clusterOf_left C x y
  rcases mem_cl.1 this with h' | h' | h'
  · exact hxy h'
  · exact hxz h'
  · rw [h] at h'; exact absurd h' (by simp)

def SS (C : X → X → X → Bool) (K : Finset X) (x y : X) : Prop :=
  x = y ∨ clusterOf C x y ≠ K

instance (C : X → X → X → Bool) (K : Finset X) (x y : X) : Decidable (SS C K x y) := by
  unfold SS; infer_instance

theorem ss_symm (hT : IsTreeRel C) {K : Finset X} {x y : X} : SS C K x y ↔ SS C K y x := by
  unfold SS; rw [cl_symm hT x y]; constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h

theorem ss_trans (hT : IsTreeRel C) {K : Finset X} (hK : ∃ a b, a ≠ b ∧ K = clusterOf C a b)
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
  have h1 : clusterOf C x y ≠ clusterOf C a b := h1.resolve_left hxy
  have h2 : clusterOf C y z ≠ clusterOf C a b := h2.resolve_left hyz
  right
  intro h3
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact h1 ((cl_eq_of_out hT h).trans h3)
  · have e1 := cl_ssub_of_out hT h
    have e2 : clusterOf C y x ⊆ clusterOf C a b := cl_sub hT hab hy hx (Ne.symm hxy)
    exact e1.2 (subset_antisymm e1.1 (h3 ▸ e2))
  · have e := cl_eq_of_out hT h
    rw [cl_symm hT z x, h3, cl_symm hT z y] at e
    exact h2 e.symm

theorem ss_two (hT : IsTreeRel C) {K : Finset X} {x y z : X} :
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

theorem ss_xor (hT : IsTreeRel C) {K : Finset X} (hK : ∃ a b, a ≠ b ∧ K = clusterOf C a b)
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

theorem oms_iff (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) :
    OnMinSide C x y ↔
      SS C (clusterOf C x y) x ((clusterOf C x y).min' ⟨x, mem_clusterOf_left C x y⟩) := by
  have hm := Finset.min'_mem (clusterOf C x y) ⟨x, mem_clusterOf_left C x y⟩
  unfold OnMinSide SS
  generalize (clusterOf C x y).min' ⟨x, mem_clusterOf_left C x y⟩ = m at hm ⊢
  by_cases hxm : x = m
  · simp [hxm]
  by_cases hym : y = m
  · subst hym; simp [hxm]
  have hmf : C m x y = false := by
    rcases mem_cl.1 hm with h | h | h
    · exact absurd h.symm hxm
    · exact absurd h.symm hym
    · exact h
  simp only [hxm, false_or, hym, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h
    have := (cl_ssub_of_out hT h).2
    rwa [cl_symm hT y x] at this
  · intro h
    rcases t_out hT ⟨hxy, hxm, hym⟩ with h' | h' | h'
    · exact absurd (cl_eq_of_out hT h').symm h
    · exact h'
    · rw [hmf] at h'; exact absurd h' (by simp)

theorem oms_iff' (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) (K : Finset X)
    (hK : clusterOf C x y = K) (hne : K.Nonempty) :
    OnMinSide C x y ↔ SS C K x (K.min' hne) := by
  subst hK; exact oms_iff hT hxy

theorem intnode_ne (K : IntNode C) : K.1.Nonempty := by
  obtain ⟨a, b, _, h⟩ := K.2
  exact ⟨a, h ▸ mem_clusterOf_left C a b⟩

theorem not_ss_self (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) :
    ¬ SS C (clusterOf C x y) x y := by
  unfold SS; push Not; exact ⟨hxy, rfl⟩

theorem cb_swap (hT : IsTreeRel C) (s : IntNode C → Bool) {x y : X} (hxy : x ≠ y) :
    CatBefore C s y x ↔ ¬ CatBefore C s x y := by
  have hK : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
  have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
  have h1 := oms_iff' hT hxy (clusterOf C x y) rfl hne
  have h2 := oms_iff' hT (Ne.symm hxy) (clusterOf C x y) (cl_symm hT y x) hne
  have hm := Finset.min'_mem _ hne
  have h4 := ss_xor hT hK (mem_cl_right x y) (mem_clusterOf_left C x y) hm
  have h3 : ¬ SS C (clusterOf C x y) y x := fun h => not_ss_self hT hxy ((ss_symm hT).1 h)
  have hs : s ⟨clusterOf C y x, y, x, Ne.symm hxy, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
    congrArg s (Subtype.ext (cl_symm hT y x))
  unfold CatBefore
  constructor
  · rintro ⟨_, hh⟩ ⟨_, hh'⟩
    rw [hs, h2, h4] at hh
    rw [h1] at hh'
    tauto
  · intro hn
    refine ⟨Ne.symm hxy, ?_⟩
    rw [hs, h2, h4]
    have : ¬ (SS C (clusterOf C x y) x ((clusterOf C x y).min' hne) ↔
        s ⟨clusterOf C x y, x, y, hxy, rfl⟩ = true) := fun hh => hn ⟨hxy, by rw [h1]; exact hh⟩
    tauto

theorem cb_total (hT : IsTreeRel C) (s : IntNode C → Bool) {x y : X} (hxy : x ≠ y) :
    CatBefore C s x y ∨ CatBefore C s y x := by
  rw [cb_swap hT s hxy]; tauto

theorem cb_trans (hT : IsTreeRel C) (s : IntNode C → Bool) {x y z : X} :
    CatBefore C s x y → CatBefore C s y z → CatBefore C s x z := by
  rintro ⟨hxy, h1⟩ ⟨hyz, h2⟩
  by_cases hxz : x = z
  · subst hxz
    exact absurd ⟨hxy, h1⟩ ((cb_swap hT s hxy).1 ⟨hyz, h2⟩)
  refine ⟨hxz, ?_⟩
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · 
    have e := cl_eq_of_out hT h
    have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
    rw [oms_iff' hT hxy _ rfl hne] at h1
    rw [oms_iff' hT hxz _ e.symm hne]
    have hs : s ⟨clusterOf C x z, x, z, hxz, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
      congrArg s (Subtype.ext e.symm)
    rw [hs]; exact h1
  · 
    exfalso
    have e := cl_eq_of_out hT h
    have e' : clusterOf C y z = clusterOf C x y := by rw [← e, cl_symm hT y x]
    have hK : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
    have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
    rw [oms_iff' hT hxy _ rfl hne] at h1
    rw [oms_iff' hT hyz _ e' hne] at h2
    have hs : s ⟨clusterOf C y z, y, z, hyz, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
      congrArg s (Subtype.ext e')
    rw [hs] at h2
    have hm := Finset.min'_mem _ hne
    have h4 := ss_xor hT hK (mem_cl_right x y) (mem_clusterOf_left C x y) hm
    have h3 : ¬ SS C (clusterOf C x y) y x := fun h => not_ss_self hT hxy ((ss_symm hT).1 h)
    rw [h4] at h2
    tauto
  · 
    have e := cl_eq_of_out hT h
    have e' : clusterOf C y z = clusterOf C x z := by
      rw [cl_symm hT y z, ← e, cl_symm hT z x]
    have hK : ∃ a b, a ≠ b ∧ clusterOf C x z = clusterOf C a b := ⟨x, z, hxz, rfl⟩
    have hne : (clusterOf C x z).Nonempty := ⟨x, mem_clusterOf_left C x z⟩
    rw [oms_iff' hT hyz _ e' hne] at h2
    rw [oms_iff' hT hxz _ rfl hne]
    have hs : s ⟨clusterOf C y z, y, z, hyz, rfl⟩ = s ⟨clusterOf C x z, x, z, hxz, rfl⟩ :=
      congrArg s (Subtype.ext e')
    rw [hs] at h2
    have hm := Finset.min'_mem _ hne
    have hy : y ∈ clusterOf C x z := e' ▸ mem_clusterOf_left C y z
    have h4 := ss_xor hT hK (mem_clusterOf_left C x z) hy hm
    have h3 : SS C (clusterOf C x z) x y := by
      right
      have := (cl_ssub_of_out hT h).2
      rwa [cl_symm hT z x] at this
    rw [h4]
    simp only [h3, true_iff]
    exact h2

end Tree
section Restr
variable {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

noncomputable def gmap (f : Y ↪ X) (C : X → X → X → Bool) (C' : Y → Y → Y → Bool)
    (K' : IntNode C') : IntNode C :=
  ⟨clusterOf C (f K'.2.choose) (f K'.2.choose_spec.choose), f K'.2.choose,
    f K'.2.choose_spec.choose, f.injective.ne K'.2.choose_spec.choose_spec.1, rfl⟩

def minOf {Z : Type} [Fintype Z] [LinearOrder Z] {D : Z → Z → Z → Bool} (K : IntNode D) : Z :=
  K.1.min' (intnode_ne K)

noncomputable def flipB (f : Y ↪ X) (C : X → X → X → Bool) (C' : Y → Y → Y → Bool)
    (K' : IntNode C') : Bool :=
  decide (¬ SS C (gmap f C C' K').1 (minOf (gmap f C C' K')) (f (minOf K')))

noncomputable def Phi {E : Type} (f : Y ↪ X) (C : X → X → X → Bool) (C' : Y → Y → Y → Bool)
    (r : IntNode C → E → Bool) : IntNode C' → E → Bool :=
  fun K' e => xor (r (gmap f C C' K') e) (flipB f C C' K')

variable (f : Y ↪ X) {C : X → X → X → Bool} {C' : Y → Y → Y → Bool}
  (hC' : ∀ a b c, C' a b c = C (f a) (f b) (f c)) (hT : IsTreeRel C)
include hC'

theorem treeC' (hT : IsTreeRel C) : IsTreeRel C' := by
  have : C' = fun a b c => C (f a) (f b) (f c) := by
    funext a b c; exact hC' a b c
  subst this; exact hT.comap f

theorem mem_cl' {a b z : Y} : z ∈ clusterOf C' a b ↔ f z ∈ clusterOf C (f a) (f b) := by
  simp only [mem_cl, hC', f.injective.eq_iff]

include hT

theorem cl_restr {a b c d : Y} (hab : a ≠ b) (hcd : c ≠ d)
    (h : clusterOf C' a b = clusterOf C' c d) :
    clusterOf C (f a) (f b) = clusterOf C (f c) (f d) := by
  apply subset_antisymm
  · apply cl_sub hT (f.injective.ne hcd)
    · rw [← mem_cl' f hC', ← h]; exact mem_clusterOf_left C' a b
    · rw [← mem_cl' f hC', ← h]; exact mem_cl_right a b
    · exact f.injective.ne hab
  · apply cl_sub hT (f.injective.ne hab)
    · rw [← mem_cl' f hC', h]; exact mem_clusterOf_left C' c d
    · rw [← mem_cl' f hC', h]; exact mem_cl_right c d
    · exact f.injective.ne hcd

theorem gmap_spec {u v : Y} (h : u ≠ v) :
    gmap f C C' ⟨clusterOf C' u v, u, v, h, rfl⟩ =
      ⟨clusterOf C (f u) (f v), f u, f v, f.injective.ne h, rfl⟩ := by
  apply Subtype.ext
  have hs := (⟨u, v, h, rfl⟩ : ∃ a b, a ≠ b ∧ clusterOf C' u v = clusterOf C' a b).choose_spec.choose_spec
  exact (cl_restr f hC' hT h hs.1 hs.2).symm

omit hT in
theorem mem_gmap (K' : IntNode C') (z : Y) : z ∈ K'.1 ↔ f z ∈ (gmap f C C' K').1 := by
  have := K'.2.choose_spec.choose_spec.2
  conv_lhs => rw [this]
  exact mem_cl' f hC'

omit hT in
theorem gmap_inj : Function.Injective (gmap f C C') := by
  intro K1 K2 h
  apply Subtype.ext
  ext z
  rw [mem_gmap f hC', mem_gmap f hC', h]

theorem ss_restr {a b u w : Y} (hab : a ≠ b) :
    SS C' (clusterOf C' a b) u w ↔ SS C (clusterOf C (f a) (f b)) (f u) (f w) := by
  unfold SS
  rw [f.injective.eq_iff]
  by_cases huw : u = w
  · simp [huw]
  simp only [huw, false_or]
  constructor
  · intro h1 h2
    apply h1
    ext z
    rw [mem_cl' f hC', mem_cl' f hC', h2]
  · intro h1 h2
    exact h1 (cl_restr f hC' hT huw hab h2)

theorem oms_restr {u v : Y} (h : u ≠ v) :
    OnMinSide C' u v ↔
      (OnMinSide C (f u) (f v) ↔ flipB f C C' ⟨clusterOf C' u v, u, v, h, rfl⟩ = false) := by
  rw [oms_iff (treeC' f hC' hT) h, oms_iff hT (f.injective.ne h)]
  unfold flipB
  rw [gmap_spec f hC' hT h]
  rw [ss_restr f hC' hT h]
  have hK : ∃ a b, a ≠ b ∧ clusterOf C (f u) (f v) = clusterOf C a b :=
    ⟨f u, f v, f.injective.ne h, rfl⟩
  have hm' : (clusterOf C' u v).min' ⟨u, mem_clusterOf_left C' u v⟩ ∈ clusterOf C' u v :=
    Finset.min'_mem _ _
  have hfm' := (mem_cl' f hC').1 hm'
  have hm := Finset.min'_mem (clusterOf C (f u) (f v)) ⟨f u, mem_clusterOf_left C (f u) (f v)⟩
  rw [ss_xor hT hK (mem_clusterOf_left C (f u) (f v)) hm hfm']
  simp only [minOf]
  refine iff_congr Iff.rfl ⟨fun hP => by simp [hP], fun hd => by_contra (fun hP => by simp [hP] at hd)⟩

theorem cb_restr (s : IntNode C → Bool) (u v : Y) :
    CatBefore C' (fun K' => xor (s (gmap f C C' K')) (flipB f C C' K')) u v ↔
      CatBefore C s (f u) (f v) := by
  unfold CatBefore
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨f.injective.ne h, ?_⟩
    beta_reduce at hh
    rw [gmap_spec f hC' hT h, oms_restr f hC' hT h] at hh
    revert hh
    generalize flipB f C C' ⟨clusterOf C' u v, u, v, h, rfl⟩ = fl
    generalize s ⟨clusterOf C (f u) (f v), f u, f v, f.injective.ne h, rfl⟩ = t
    cases t <;> cases fl <;> simp
  · rintro ⟨h, hh⟩
    have h' : u ≠ v := fun e => h (congrArg f e)
    refine ⟨h', ?_⟩
    beta_reduce
    rw [gmap_spec f hC' hT h', oms_restr f hC' hT h']
    revert hh
    generalize flipB f C C' ⟨clusterOf C' u v, u, v, h', rfl⟩ = fl
    generalize s ⟨clusterOf C (f u) (f v), f u, f v, f.injective.ne h', rfl⟩ = t
    cases t <;> cases fl <;> simp

end Restr

section Defs

abbrev Col : Type := ℕ → ℝ × ℕ
abbrev St : Type := ℕ × ℕ → Bool

variable {X : Type} [Fintype X] [LinearOrder X]

noncomputable def PT (α : Measure Col) (ν : Measure St) (T : Pattern X) :
    Measure ((X → Col) × (IntNode T.1 → St)) :=
  (Measure.pi fun _ : X => α).prod (Measure.pi fun _ : IntNode T.1 => ν)

def Om (C : X → X → X → Bool) (s : IntNode C → St) (ρ : ℕ × ℕ) (x y : X) : Prop :=
  CatBefore C (fun w => s w ρ) x y

noncomputable def psiB (C : X → X → X → Bool) (u : X → Col) (s : IntNode C → St) :
    X → X → X → Bool := fun a b c => decide (psiRel C u s a b c)

def psiCol (c1 c2 c3 : Col) : Prop :=
  ∀ j, ¬ ((toLex (c2 j) < toLex (c1 j) ∧ toLex (c1 j) < toLex (c3 j)) ∨
      (toLex (c3 j) < toLex (c1 j) ∧ toLex (c1 j) < toLex (c2 j)))

def catRel (Y : Type) [LinearOrder Y] : Y → Y → Y → Bool :=
  fun a b c => decide (a < b ∧ a < c ∧ b ≠ c)

theorem catRel_tree (Y : Type) [LinearOrder Y] : IsTreeRel (catRel Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h; simp only [catRel, decide_eq_true_eq]; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨h2, h1, Ne.symm h3⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    simp only [catRel, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases lt_trichotomy x y with h | h | h
      · rcases lt_trichotomy x z with h' | h' | h'
        · exact Or.inl ⟨h, h', hyz⟩
        · exact absurd h' hxz
        · exact Or.inr (Or.inr ⟨h', lt_trans h' h, hxy⟩)
      · exact absurd h hxy
      · rcases lt_trichotomy y z with h' | h' | h'
        · exact Or.inr (Or.inl ⟨h, h', hxz⟩)
        · exact absurd h' hyz
        · exact Or.inr (Or.inr ⟨lt_trans h' h, h', hxy⟩)
    · rintro ⟨⟨h1, _, _⟩, ⟨h2, _, _⟩⟩; exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · rintro ⟨⟨_, h1, _⟩, ⟨h2, _, _⟩⟩; exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · rintro ⟨⟨_, h1, _⟩, ⟨_, h2, _⟩⟩; exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · intro x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩
    simp only [catRel, decide_eq_true_eq]
    rintro ⟨h1, h2, h3⟩
    rcases lt_or_gt_of_ne hxw with h | h
    · exact Or.inl ⟨h, h2, hzw.symm⟩
    · exact Or.inr ⟨lt_trans h h1, lt_trans h h2, h3⟩
  · intro x y z h
    simp only [catRel, decide_eq_false_iff_not]
    rintro ⟨h1, h2, h3⟩
    rcases h with rfl | rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
    · exact h3 rfl

def catPat (Y : Type) [LinearOrder Y] : Pattern Y := ⟨catRel Y, catRel_tree Y⟩

def HGen (α : Measure Col) (ν : Measure St) : Prop :=
  ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y),
    ∀ᵐ us ∂PT α ν T, IsTreeRel (psiB T.1 us.1 us.2)

end Defs

section TreeLemmas
variable {X : Type} {R : X → X → X → Bool}

theorem tl_false (hR : IsTreeRel R) {x y z : X} (h : R x y z = true) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · rw [hR.2.2.2 x y z (Or.inl he)] at h; exact absurd h (by simp)
  · rw [hR.2.2.2 x y z (Or.inr (Or.inl he))] at h; exact absurd h (by simp)
  · rw [hR.2.2.2 x y z (Or.inr (Or.inr he))] at h; exact absurd h (by simp)

theorem tl_symm (hR : IsTreeRel R) (x y z : X) : R x y z = R x z y := by
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · have := hR.1 x y z h
    cases hx : R x y z <;> cases hy : R x z y <;> simp_all
  · have h' : (x = y ∨ x = z ∨ y = z) := by tauto
    rw [hR.2.2.2 x y z h', hR.2.2.2 x z y (by tauto)]

theorem tl_ex12 (hR : IsTreeRel R) {x y z : X} (h : R x y z = true) : R y x z = false := by
  have hd := tl_false hR h
  have := (hR.2.1 x y z hd).2.1
  cases hc : R y x z <;> simp_all

theorem tl_ex13 (hR : IsTreeRel R) {x y z : X} (h : R x y z = true) : R z x y = false := by
  have hd := tl_false hR h
  have := (hR.2.1 x y z hd).2.2.1
  cases hc : R z x y <;> simp_all

theorem tl_out (hR : IsTreeRel R) {x y z : X} (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    R x y z = true ∨ R y x z = true ∨ R z x y = true := (hR.2.1 x y z h).1

theorem two_out (hR : IsTreeRel R) {x y z w : X} (h1 : R x y z = true) (h2 : R x y w = true)
    (hzw : z ≠ w) : R x z w = true := by
  obtain ⟨hxy, hxz, hyz⟩ := tl_false hR h1
  obtain ⟨-, hxw, hyw⟩ := tl_false hR h2
  rcases hR.2.2.1 x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ h1 with h | h
  · rw [tl_symm hR]; exact h
  rcases hR.2.2.1 x y w z ⟨hxy, hxw, hxz, hyw, hyz, hzw.symm⟩ h2 with h' | h'
  · exact h'
  exfalso
  rw [tl_symm hR] at h
  exact (hR.2.1 z y w ⟨hyz.symm, hzw, hyw⟩).2.2.1 ⟨h', h⟩

theorem swap4_aux (hR : IsTreeRel R) {x y z z' : X} (hx : R x z z' = true) (hy : R y z z' = true)
    (hxy : x ≠ y) :
    (R z x y = true → R z' x y = true) ∧ (R x z y = true → R x z' y = true) ∧
      (R y z x = true → R y z' x = true) := by
  obtain ⟨hxz, hxz', hzz'⟩ := tl_false hR hx
  obtain ⟨hyz, hyz', -⟩ := tl_false hR hy
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hR.2.2.1 z x y z' ⟨hxz.symm, hyz.symm, hzz', hxy, hxz', hyz'⟩ h with h' | h'
    · exfalso
      exact (hR.2.1 z z' y ⟨hzz', hyz.symm, hyz'.symm⟩).2.2.1 ⟨h', hy⟩
    · exact h'
  · rw [tl_symm hR]; exact two_out hR h hx hyz'
  · rw [tl_symm hR]; exact two_out hR h hy hxz'

theorem bool_eq_of_iff {a b : Bool} (h1 : a = true → b = true) (h2 : b = true → a = true) :
    a = b := by
  cases a <;> cases b <;> simp_all

theorem swap4 (hR : IsTreeRel R) {x y z z' : X} (hx : R x z z' = true) (hy : R y z z' = true)
    (hxy : x ≠ y) :
    R z x y = R z' x y ∧ R x z y = R x z' y ∧ R y z x = R y z' x := by
  have A := swap4_aux hR hx hy hxy
  have B := swap4_aux hR (z := z') (z' := z) (by rw [tl_symm hR]; exact hx)
    (by rw [tl_symm hR]; exact hy) hxy
  exact ⟨bool_eq_of_iff A.1 B.1, bool_eq_of_iff A.2.1 B.2.1, bool_eq_of_iff A.2.2 B.2.2⟩

theorem cherry_aux (hR : IsTreeRel R) {a b c d : X} (h : R c a b = true) (had : a ≠ d)
    (hbd : b ≠ d) (hcd : c ≠ d) : R d a b = true ∨ (R c a d = true ∧ R c b d = true) := by
  obtain ⟨hca, hcb, hab⟩ := tl_false hR h
  rcases hR.2.2.1 c a b d ⟨hca, hcb, hcd, hab, had, hbd⟩ h with h1 | h1
  · rcases hR.2.2.1 c b a d ⟨hcb, hca, hcd, hab.symm, hbd, had⟩ (by rw [tl_symm hR]; exact h)
      with h2 | h2
    · right; exact ⟨by rw [tl_symm hR]; exact h2, by rw [tl_symm hR]; exact h1⟩
    · left; rw [tl_symm hR]; exact h2
  · left; exact h1

theorem cherry4 (hR : IsTreeRel R) {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (R c a b = true ∧ R d a b = true) ∨ (R b a c = true ∧ R d a c = true) ∨
    (R b a d = true ∧ R c a d = true) ∨ (R a b c = true ∧ R d b c = true) ∨
    (R a b d = true ∧ R c b d = true) ∨ (R a c d = true ∧ R b c d = true) := by
  have sy := tl_symm hR
  rcases tl_out hR ⟨hab, hac, hbc⟩ with h | h | h
  · 
    rcases cherry_aux hR h hbd hcd had with h' | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))
    rcases tl_out hR ⟨hbc, hbd, hcd⟩ with g | g | g
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, g⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, g⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, g⟩)))
  · 
    rcases cherry_aux hR h had hcd hbd with h' | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    rcases tl_out hR ⟨hac, had, hcd⟩ with g | g | g
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, h2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, g⟩))
    · exact Or.inr (Or.inl ⟨h, g⟩)
  · 
    rcases cherry_aux hR h had hbd hcd with h' | ⟨h1, h2⟩
    · exact Or.inl ⟨h, h'⟩
    rcases tl_out hR ⟨hab, had, hbd⟩ with g | g | g
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, h2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨g, h1⟩))
    · exact Or.inl ⟨h, g⟩

theorem no_two_orders (hR : IsTreeRel R) (lt1 lt2 : X → X → Prop)
    (h1 : ∀ x y z, R x y z = true → ¬ Between lt1 x y z)
    (h2 : ∀ x y z, R x y z = true → ¬ Between lt2 x y z)
    {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d)
    (o1 : lt1 a b) (o2 : lt1 b c) (o3 : lt1 c d) (o4 : lt1 b d)
    (p1 : lt2 b d) (p2 : lt2 d a) (p3 : lt2 a c) (p4 : lt2 d c) : False := by
  rcases cherry4 hR hab hac had hbc hbd hcd with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · exact h2 _ _ _ h (Or.inr ⟨p1, p2⟩)
  · exact h1 _ _ _ h (Or.inl ⟨o1, o2⟩)
  · exact h1 _ _ _ h (Or.inl ⟨o1, o4⟩)
  · exact h2 _ _ _ h (Or.inl ⟨p1, p4⟩)
  · exact h1 _ _ _ h (Or.inl ⟨o2, o3⟩)
  · exact h2 _ _ _ h (Or.inr ⟨p2, p3⟩)

theorem i0g [Fintype X] [DecidableEq X] (hR : IsTreeRel R) {z a b w : X} (hz : R z a b = true)
    (hw : w ∈ clusterOf R a b) (hwa : w ≠ a) : R z a w = true := by
  obtain ⟨hza, hzb, hab⟩ := tl_false hR hz
  by_cases hwb : w = b
  · subst hwb; exact hz
  have hw' : w = a ∨ w = b ∨ R w a b = false := by simpa [clusterOf] using hw
  rcases hw' with h | h | h
  · exact absurd h hwa
  · exact absurd h hwb
  have hzw : z ≠ w := by rintro rfl; rw [hz] at h; exact absurd h (by simp)
  have h3 := hR.2.2.1 z b a w ⟨hzb, hza, hzw, Ne.symm hab, Ne.symm hwb, Ne.symm hwa⟩
    (by rw [tl_symm hR]; exact hz)
  rw [tl_symm hR w b a, h] at h3
  simp only [Bool.false_eq_true, or_false] at h3
  rw [tl_symm hR]; exact h3

theorem out_of_cl [Fintype X] [DecidableEq X] (hR : IsTreeRel R) {a b c x y : X}
    (hc : R c a b = true) (hx : x ∈ clusterOf R a b) (hy : y ∈ clusterOf R a b) (hxy : x ≠ y) :
    R c x y = true := by
  by_cases hxa : x = a
  · subst hxa; exact i0g hR hc hy (Ne.symm hxy)
  by_cases hya : y = a
  · subst hya; rw [tl_symm hR]; exact i0g hR hc hx hxy
  exact two_out hR (i0g hR hc hx hxa) (i0g hR hc hy hya) hxy

end TreeLemmas

section RuleLt
variable {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool}

theorem psiB_iff {u : X → Col} {s : IntNode C → St} {a b c : X} :
    psiB C u s a b c = true ↔ psiRel C u s a b c := by
  simp [psiB]

theorem between_symm {lt : X → X → Prop} {a b c : X} : Between lt a b c ↔ Between lt a c b := by
  unfold Between; tauto

theorem psi_symm {u : X → Col} {s : IntNode C → St} {a b c : X} :
    psiRel C u s a b c ↔ psiRel C u s a c b := by
  unfold psiRel
  simp only [between_symm (a := a) (b := b) (c := c)]
  tauto

theorem psi_not_between {u : X → Col} {s : IntNode C → St} {a b c : X}
    (h : psiRel C u s a b c) (j : ℕ) : ¬ Between (ruleLt C u s j) a b c := h.2.2.2 j

theorem ruleLt_lex {u : X → Col} {s : IntNode C → St} {j : ℕ} {x y : X} (h : u x j ≠ u y j) :
    ruleLt C u s j x y ↔ toLex (u x j) < toLex (u y j) := by
  unfold ruleLt; simp [h]

theorem ruleLt_tie {u : X → Col} {s : IntNode C → St} {j : ℕ} {x y : X} (h : u x j = u y j) :
    ruleLt C u s j x y ↔ Om C s (j, (u x j).2) x y := by
  unfold ruleLt Om; simp [h]

theorem ruleLt_irrefl {u : X → Col} {s : IntNode C → St} {j : ℕ} (x : X) :
    ¬ ruleLt C u s j x x := by
  unfold ruleLt CatBefore; simp

theorem ruleLt_trans (hC : IsTreeRel C) {u : X → Col} {s : IntNode C → St} {j : ℕ} {x y z : X} :
    ruleLt C u s j x y → ruleLt C u s j y z → ruleLt C u s j x z := by
  unfold ruleLt
  rintro (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
  · exact Or.inl (lt_trans h1 h2)
  · rw [e2] at h1; exact Or.inl h1
  · rw [e1]; exact Or.inl h2
  · right
    refine ⟨e1.trans e2, ?_⟩
    rw [← e1] at h2
    exact cb_trans hC _ h1 h2

theorem ruleLt_asymm (hC : IsTreeRel C) {u : X → Col} {s : IntNode C → St} {j : ℕ} {x y : X} :
    ruleLt C u s j x y → ¬ ruleLt C u s j y x := by
  unfold ruleLt
  rintro (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
  · exact lt_asymm h1 h2
  · rw [e2] at h1; exact lt_irrefl _ h1
  · rw [e1] at h2; exact lt_irrefl _ h2
  · rw [← e1] at h2
    exact (cb_swap hC _ h1.1).1 h2 h1

theorem ruleLt_total (hC : IsTreeRel C) {u : X → Col} {s : IntNode C → St} {j : ℕ} {x y : X}
    (hxy : x ≠ y) : ruleLt C u s j x y ∨ ruleLt C u s j y x := by
  unfold ruleLt
  rcases lt_trichotomy (toLex (u x j)) (toLex (u y j)) with h | h | h
  · exact Or.inl (Or.inl h)
  · have e : u x j = u y j := toLex_inj.1 h
    rcases cb_total hC (fun v => s v (j, (u x j).2)) hxy with h' | h'
    · exact Or.inl (Or.inr ⟨e, h'⟩)
    · right; right; refine ⟨e.symm, ?_⟩; rw [← e]; exact h'
  · exact Or.inr (Or.inl h)

theorem om_trans (hC : IsTreeRel C) {s : IntNode C → St} {ρ : ℕ × ℕ} {x y z : X} :
    Om C s ρ x y → Om C s ρ y z → Om C s ρ x z := cb_trans hC _

theorem om_swap (hC : IsTreeRel C) {s : IntNode C → St} {ρ : ℕ × ℕ} {x y : X} (hxy : x ≠ y) :
    Om C s ρ y x ↔ ¬ Om C s ρ x y := cb_swap hC _ hxy

theorem om_total (hC : IsTreeRel C) {s : IntNode C → St} {ρ : ℕ × ℕ} {x y : X} (hxy : x ≠ y) :
    Om C s ρ x y ∨ Om C s ρ y x := cb_total hC _ hxy

theorem om_ne {s : IntNode C → St} {ρ : ℕ × ℕ} {x y : X} (h : Om C s ρ x y) : x ≠ y := h.1

theorem cb_not_between (hC : IsTreeRel C) (σ : IntNode C → Bool) {x y z : X}
    (h : C x y z = true) : ¬ Between (CatBefore C σ) x y z := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hC h
  have key : CatBefore C σ x y ↔ CatBefore C σ x z := by
    have e := cl_eq_of_out hC h
    have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
    have o1 := oms_iff' hC hxy _ rfl hne
    have o2 := oms_iff' hC hxz _ e.symm hne
    have hs : σ ⟨clusterOf C x z, x, z, hxz, rfl⟩ = σ ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
      congrArg σ (Subtype.ext e.symm)
    unfold CatBefore
    constructor
    · rintro ⟨_, hh⟩; refine ⟨hxz, ?_⟩; rw [hs, o2]; rw [o1] at hh; exact hh
    · rintro ⟨_, hh⟩; refine ⟨hxy, ?_⟩; rw [o1]; rw [hs, o2] at hh; exact hh
  unfold Between
  rw [cb_swap hC σ hxy, cb_swap hC σ hxz]
  tauto

theorem psi_of_same (hC : IsTreeRel C) {u : X → Col} {s : IntNode C → St} {x y z : X}
    (hy : u y = u x) (hz : u z = u x) (h : C x y z = true) : psiRel C u s x y z := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hC h
  refine ⟨hxy, hxz, hyz, fun j hb => ?_⟩
  apply cb_not_between hC (fun w => s w (j, (u x j).2)) h
  have e : ∀ a b : X, u a = u x → u b = u x →
      (ruleLt C u s j a b ↔ CatBefore C (fun w => s w (j, (u x j).2)) a b) := by
    intro a b ha hb
    rw [ruleLt_tie (by rw [ha, hb])]
    unfold Om; rw [ha]
  unfold Between at hb ⊢
  rwa [e y x hy rfl, e x z rfl hz, e z x hz rfl, e x y rfl hy] at hb

theorem psi_out_of_tie {u : X → Col} {s : IntNode C → St} {x y z : X}
    (hxy : u x = u y) (hz : ∀ j, u z j ≠ u x j) (h1 : z ≠ x) (h2 : z ≠ y) (h3 : x ≠ y) :
    psiRel C u s z x y := by
  refine ⟨h1, h2, h3, fun j hb => ?_⟩
  have hzy : u z j ≠ u y j := by rw [← hxy]; exact hz j
  unfold Between at hb
  rw [ruleLt_lex (Ne.symm (hz j)), ruleLt_lex (hz j), ruleLt_lex (Ne.symm hzy),
    ruleLt_lex hzy, ← hxy] at hb
  rcases hb with ⟨a, b⟩ | ⟨a, b⟩
  · exact lt_asymm a b
  · exact lt_asymm a b

theorem psi_iff_col {u : X → Col} {s : IntNode C → St} {x y z : X}
    (hnt : ∀ j, u x j ≠ u y j ∧ u x j ≠ u z j ∧ u y j ≠ u z j) :
    psiRel C u s x y z ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ psiCol (u x) (u y) (u z) := by
  unfold psiRel psiCol Between
  have e : ∀ j, ((ruleLt C u s j y x ∧ ruleLt C u s j x z) ∨
      (ruleLt C u s j z x ∧ ruleLt C u s j x y)) ↔
      ((toLex (u y j) < toLex (u x j) ∧ toLex (u x j) < toLex (u z j)) ∨
      (toLex (u z j) < toLex (u x j) ∧ toLex (u x j) < toLex (u y j))) := by
    intro j
    obtain ⟨a, b, -⟩ := hnt j
    rw [ruleLt_lex (Ne.symm a), ruleLt_lex b, ruleLt_lex (Ne.symm b), ruleLt_lex a]
  simp only [e]

end RuleLt

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP PhyloCSP.Template

variable {X Y : Type} [Fintype X] [LinearOrder X] [Fintype Y] [LinearOrder Y]

noncomputable def resSt (f : Y ↪ X) (T : Pattern X) (s : IntNode T.1 → St) :
    IntNode (T.comap f).1 → St :=
  fun K' i => xor (s (gmap f T.1 (T.comap f).1 K') i) (flipB f T.1 (T.comap f).1 K')

theorem ruleLt_restr (f : Y ↪ X) (T : Pattern X) (u : X → Col) (s : IntNode T.1 → St)
    (j : ℕ) (a b : Y) :
    ruleLt (T.comap f).1 (fun y => u (f y)) (resSt f T s) j a b ↔ ruleLt T.1 u s j (f a) (f b) := by
  unfold ruleLt
  have h := cb_restr f (C := T.1) (C' := (T.comap f).1) (fun _ _ _ => rfl) T.2
    (fun v => s v (j, (u (f a) j).2)) a b
  simp only [resSt]
  rw [h]

theorem psi_restr (f : Y ↪ X) (T : Pattern X) (u : X → Col) (s : IntNode T.1 → St) (a b c : Y) :
    psiRel (T.comap f).1 (fun y => u (f y)) (resSt f T s) a b c ↔
      psiRel T.1 u s (f a) (f b) (f c) := by
  unfold psiRel Between
  simp only [ruleLt_restr, f.injective.ne_iff]

theorem mp_comp {ι κ β : Type} [Fintype ι] [Fintype κ] [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (g : κ → ι) (hg : Function.Injective g) :
    MeasurePreserving (fun (u : ι → β) (k : κ) => u (g k))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have hm : Measurable (fun (u : ι → β) (k : κ) => u (g k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (g k))
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t : ι → Set β := fun i => if h : ∃ k, g k = i then s h.choose else Set.univ
  have tg : ∀ k, t (g k) = s k := by
    intro k
    have h : ∃ k', g k' = g k := ⟨k, rfl⟩
    simp only [t, dif_pos h]
    rw [hg h.choose_spec]
  have hpre : (fun (u : ι → β) (k : κ) => u (g k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : ∃ k, g k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [tg]; exact h k
      · simp only [t, dif_neg hi, Set.mem_univ]
    · intro h k
      have := h (g k)
      rwa [tg] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  symm
  apply Fintype.prod_of_injective g hg
  · intro i hi
    have hi' : ¬ ∃ k, g k = i := fun ⟨k, hk⟩ => hi ⟨k, hk⟩
    simp only [t, dif_neg hi', measure_univ]
  · intro k; rw [tg]

theorem mp_flip (ν : Measure St) (hν : ν.map (fun s i => !s i) = ν) (b : Bool) :
    MeasurePreserving (fun (x : St) (i : ℕ × ℕ) => xor (x i) b) ν ν := by
  cases b
  · simp only [Bool.xor_false]; exact MeasurePreserving.id ν
  · simp only [Bool.xor_true]
    refine ⟨?_, hν⟩
    exact measurable_pi_lambda _ (fun i => (measurable_of_countable not).comp (measurable_pi_apply i))

theorem restr_mp (α : Measure Col) (ν : Measure St) [IsProbabilityMeasure α]
    [IsProbabilityMeasure ν] (hν : ν.map (fun s i => !s i) = ν) (f : Y ↪ X) (T : Pattern X) :
    MeasurePreserving (fun us : (X → Col) × (IntNode T.1 → St) =>
      ((fun y => us.1 (f y)), resSt f T us.2)) (PT α ν T) (PT α ν (T.comap f)) := by
  have h1 := mp_comp α f f.injective
  have h2 := mp_comp ν (gmap f T.1 (T.comap f).1) (gmap_inj f (fun _ _ _ => rfl))
  have h3 := measurePreserving_pi (fun _ : IntNode (T.comap f).1 => ν) (fun _ => ν)
    (fun K' => mp_flip ν hν (flipB f T.1 (T.comap f).1 K'))
  exact h1.prod (h3.comp h2)

theorem H_gen (α : Measure Col) (ν : Measure St) [IsProbabilityMeasure α]
    [IsProbabilityMeasure ν] (hν : ν.map (fun s i => !s i) = ν)
    (H : ∀ (n : ℕ) (T : Pattern (Fin n)),
      ∀ᵐ us ∂((Measure.pi fun _ : Fin n => α).prod (Measure.pi fun _ : IntNode T.1 => ν)),
        IsTreeRel (fun a b c => decide (psiRel T.1 us.1 us.2 a b c))) :
    HGen α ν := by
  intro Y _ _ T
  let e : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let f : Fin (Fintype.card Y) ↪ Y := e.symm.toEmbedding
  have hH : ∀ᵐ us ∂PT α ν (T.comap f),
      IsTreeRel (fun a b c => decide (psiRel (T.comap f).1 us.1 us.2 a b c)) := by
    unfold PT
    convert H _ (T.comap f) using 4
  have hmp := restr_mp α ν hν f T
  filter_upwards [hmp.quasiMeasurePreserving.ae hH] with us hus
  have h1 : IsTreeRel (fun a b c => psiB T.1 us.1 us.2 (f a) (f b) (f c)) := by
    have : (fun a b c => psiB T.1 us.1 us.2 (f a) (f b) (f c)) =
        (fun a b c => decide (psiRel (T.comap f).1 (fun y => us.1 (f y)) (resSt f T us.2) a b c)) := by
      funext a b c
      simp only [psiB, psi_restr]
    rw [this]; exact hus
  have h2 := h1.comap e.toEmbedding
  have : (fun a b c => psiB T.1 us.1 us.2 (f (e.toEmbedding a)) (f (e.toEmbedding b))
      (f (e.toEmbedding c))) = psiB T.1 us.1 us.2 := by
    funext a b c
    simp [f]
  rw [this] at h2
  exact h2

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP PhyloCSP.Template

variable {X : Type} [Fintype X] [LinearOrder X]

def prj (p : X) (a : WithTop X) : X := WithTop.untopD p a

def sibRel (C : X → X → X → Bool) (p : X) (a b c : WithTop X) : Bool :=
  if a = b ∨ a = c ∨ b = c then false
  else if (b = ⊤ ∧ c = (p : WithTop X)) ∨ (b = (p : WithTop X) ∧ c = ⊤) then true
  else if (a = ⊤ ∨ a = (p : WithTop X)) ∧
      (b = ⊤ ∨ b = (p : WithTop X) ∨ c = ⊤ ∨ c = (p : WithTop X)) then false
  else C (prj p a) (prj p b) (prj p c)

def sxIP (p : X) (a : WithTop X) : Prop := a = ⊤ ∨ a = (p : WithTop X)

theorem sx_ip_top {p : X} : sxIP p ⊤ := Or.inl rfl
theorem sx_ip_p {p : X} : sxIP p (p : WithTop X) := Or.inr rfl

theorem sx_ip3 {p : X} {a b c : WithTop X} (ha : sxIP p a) (hb : sxIP p b) (hc : sxIP p c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  unfold sxIP at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

theorem sx_ip_coe {p x : X} : sxIP p (x : WithTop X) ↔ x = p := by
  simp [sxIP]

theorem sx_prj_ip {p : X} {a : WithTop X} (h : sxIP p a) : prj p a = p := by
  rcases h with rfl | rfl <;> rfl

theorem sx_prj_coe {p : X} (x : X) : prj p (x : WithTop X) = x := rfl

theorem sx_not_ip {p : X} {a : WithTop X} (h : ¬ sxIP p a) : ∃ x : X, a = ↑x ∧ x ≠ p := by
  induction a using WithTop.recTopCoe with
  | top => exact absurd sx_ip_top h
  | coe x => exact ⟨x, rfl, fun hx => h (Or.inr (by rw [hx]))⟩

theorem sx_prj_ne {p : X} {a b : WithTop X} (hab : a ≠ b) (h : ¬(sxIP p a ∧ sxIP p b)) :
    prj p a ≠ prj p b := by
  by_cases ha : sxIP p a
  · have hb : ¬sxIP p b := fun hb => h ⟨ha, hb⟩
    obtain ⟨y, rfl, hy⟩ := sx_not_ip hb
    rw [sx_prj_ip ha, sx_prj_coe]; exact fun e => hy e.symm
  · obtain ⟨x, rfl, hx⟩ := sx_not_ip ha
    by_cases hb : sxIP p b
    · rw [sx_prj_coe, sx_prj_ip hb]; exact hx
    · obtain ⟨y, rfl, hy⟩ := sx_not_ip hb
      rw [sx_prj_coe, sx_prj_coe]; exact fun e => hab (by rw [e])

theorem sx_C {C : X → X → X → Bool} {p : X} {a b c : WithTop X} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (h1 : ¬(sxIP p a ∧ sxIP p b)) (h2 : ¬(sxIP p a ∧ sxIP p c)) (h3 : ¬(sxIP p b ∧ sxIP p c)) :
    sibRel C p a b c = C (prj p a) (prj p b) (prj p c) := by
  unfold sxIP at h1 h2 h3
  unfold sibRel
  rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]

theorem sx_T {C : X → X → X → Bool} {p : X} {a b c : WithTop X} (ha : ¬sxIP p a)
    (hb : sxIP p b) (hc : sxIP p c) (hbc : b ≠ c) : sibRel C p a b c = true := by
  unfold sxIP at ha hb hc
  have hab : a ≠ b := by rintro rfl; exact ha hb
  have hac : a ≠ c := by rintro rfl; exact ha hc
  unfold sibRel
  rw [if_neg (by tauto), if_pos]
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact absurd rfl hbc
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hbc

theorem sx_F {C : X → X → X → Bool} {p : X} {a b c : WithTop X} (ha : sxIP p a)
    (hbc : sxIP p b ∨ sxIP p c) : sibRel C p a b c = false := by
  unfold sibRel
  split_ifs with H1 H2 H3
  · rfl
  · exfalso
    rcases H2 with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact sx_ip3 ha (Or.inl hb) (Or.inr hc) (by tauto) (by tauto)
        (by rw [hb, hc]; exact WithTop.top_ne_coe)
    · exact sx_ip3 ha (Or.inr hb) (Or.inl hc) (by tauto) (by tauto)
        (by rw [hb, hc]; exact WithTop.coe_ne_top)
  · rfl
  · exact absurd ⟨ha, by unfold sxIP at hbc; tauto⟩ H3

theorem sx_or3 {P Q R : Prop} (h : ¬(¬P ∧ ¬Q ∧ ¬R)) : P ∨ Q ∨ R := by
  by_contra hn
  exact h ⟨fun hp => hn (Or.inl hp), fun hq => hn (Or.inr (Or.inl hq)),
    fun hr => hn (Or.inr (Or.inr hr))⟩

theorem sx_or6 {P Q R S U V : Prop} (h : ¬(¬P ∧ ¬Q ∧ ¬R ∧ ¬S ∧ ¬U ∧ ¬V)) :
    P ∨ Q ∨ R ∨ S ∨ U ∨ V := by
  by_contra hn
  exact h ⟨fun hp => hn (Or.inl hp), fun hq => hn (Or.inr (Or.inl hq)),
    fun hr => hn (Or.inr (Or.inr (Or.inl hr))), fun hs => hn (Or.inr (Or.inr (Or.inr (Or.inl hs)))),
    fun hu => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))),
    fun hv => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv)))))⟩

theorem sibRel_tree {C : X → X → X → Bool} (hC : IsTreeRel C) (p : X) : IsTreeRel (sibRel C p) := by
  obtain ⟨A1, A2, A3, A4⟩ := hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hd
    obtain ⟨hxy, hxz, hyz⟩ := hd
    by_cases h : ¬(sxIP p x ∧ sxIP p y) ∧ ¬(sxIP p x ∧ sxIP p z) ∧ ¬(sxIP p y ∧ sxIP p z)
    · obtain ⟨h1, h2, h3⟩ := h
      rw [sx_C ⟨hxy, hxz, hyz⟩ h1 h2 h3, sx_C ⟨hxz, hxy, hyz.symm⟩ h2 h1 (fun h => h3 ⟨h.2, h.1⟩)]
      exact A1 _ _ _ ⟨sx_prj_ne hxy h1, sx_prj_ne hxz h2, sx_prj_ne hyz h3⟩
    · rcases (sx_or3 h)
        with ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · rw [sx_F hx (Or.inl hy), sx_F hx (Or.inr hy)]
      · rw [sx_F hx (Or.inr hz), sx_F hx (Or.inl hz)]
      · have hx : ¬ sxIP p x := fun hx => sx_ip3 hx hy hz hxy hxz hyz
        rw [sx_T hx hy hz hyz, sx_T hx hz hy hyz.symm]
  · intro x y z hd
    obtain ⟨hxy, hxz, hyz⟩ := hd
    by_cases h : ¬(sxIP p x ∧ sxIP p y) ∧ ¬(sxIP p x ∧ sxIP p z) ∧ ¬(sxIP p y ∧ sxIP p z)
    · obtain ⟨h1, h2, h3⟩ := h
      rw [sx_C ⟨hxy, hxz, hyz⟩ h1 h2 h3,
        sx_C ⟨hxy.symm, hyz, hxz⟩ (fun h => h1 ⟨h.2, h.1⟩) h3 h2,
        sx_C ⟨hxz.symm, hyz.symm, hxy⟩ (fun h => h2 ⟨h.2, h.1⟩) (fun h => h3 ⟨h.2, h.1⟩) h1]
      exact A2 _ _ _ ⟨sx_prj_ne hxy h1, sx_prj_ne hxz h2, sx_prj_ne hyz h3⟩
    · rcases (sx_or3 h)
        with ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · have hz : ¬sxIP p z := fun hz => sx_ip3 hx hy hz hxy hxz hyz
        rw [sx_F hx (Or.inl hy), sx_F hy (Or.inl hx), sx_T hz hx hy hxy]; simp
      · have hy : ¬sxIP p y := fun hy => sx_ip3 hx hz hy hxz hxy hyz.symm
        rw [sx_F hx (Or.inr hz), sx_F hz (Or.inl hx), sx_T hy hx hz hxz]; simp
      · have hx : ¬sxIP p x := fun hx => sx_ip3 hy hz hx hyz hxy.symm hxz.symm
        rw [sx_F hy (Or.inr hz), sx_F hz (Or.inr hy), sx_T hx hy hz hyz]; simp
  · intro x y z w hd hxyz
    obtain ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ := hd
    by_cases h : ¬(sxIP p x ∧ sxIP p y) ∧ ¬(sxIP p x ∧ sxIP p z) ∧ ¬(sxIP p x ∧ sxIP p w) ∧
        ¬(sxIP p y ∧ sxIP p z) ∧ ¬(sxIP p y ∧ sxIP p w) ∧ ¬(sxIP p z ∧ sxIP p w)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      rw [sx_C ⟨hxy, hxz, hyz⟩ h1 h2 h4] at hxyz
      rw [sx_C ⟨hxw, hxz, hzw.symm⟩ h3 h2 (fun h => h6 ⟨h.2, h.1⟩),
        sx_C ⟨hyw.symm, hzw.symm, hyz⟩ (fun h => h5 ⟨h.2, h.1⟩) (fun h => h6 ⟨h.2, h.1⟩) h4]
      exact A3 _ _ _ _ ⟨sx_prj_ne hxy h1, sx_prj_ne hxz h2, sx_prj_ne hxw h3, sx_prj_ne hyz h4,
        sx_prj_ne hyw h5, sx_prj_ne hzw h6⟩ hxyz
    · rcases (sx_or6 h) with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hx, hw⟩ | ⟨hy, hz⟩ | ⟨hy, hw⟩ | ⟨hz, hw⟩
      · rw [sx_F hx (Or.inl hy)] at hxyz; exact absurd hxyz (by simp)
      · rw [sx_F hx (Or.inr hz)] at hxyz; exact absurd hxyz (by simp)
      · have hy : ¬sxIP p y := fun hy => sx_ip3 hx hw hy hxw hxy hyw.symm
        have hz : ¬sxIP p z := fun hz => sx_ip3 hx hw hz hxw hxz hzw.symm
        right
        rw [sx_C ⟨hxy, hxz, hyz⟩ (fun h => hy h.2) (fun h => hz h.2) (fun h => hy h.1)] at hxyz
        rw [sx_C ⟨hyw.symm, hzw.symm, hyz⟩ (fun h => hy h.2) (fun h => hz h.2) (fun h => hy h.1),
          sx_prj_ip hw]
        rwa [sx_prj_ip hx] at hxyz
      · have hx : ¬sxIP p x := fun hx => sx_ip3 hy hz hx hyz hxy.symm hxz.symm
        have hw : ¬sxIP p w := fun hw => sx_ip3 hy hz hw hyz hyw hzw
        right
        exact sx_T hw hy hz hyz
      · have hx : ¬sxIP p x := fun hx => sx_ip3 hy hw hx hyw hxy.symm hxw.symm
        have hz : ¬sxIP p z := fun hz => sx_ip3 hy hw hz hyw hyz hzw.symm
        left
        rw [sx_C ⟨hxy, hxz, hyz⟩ (fun h => hx h.1) (fun h => hx h.1) (fun h => hz h.2)] at hxyz
        rw [sx_C ⟨hxw, hxz, hzw.symm⟩ (fun h => hx h.1) (fun h => hx h.1) (fun h => hz h.2),
          sx_prj_ip hw]
        rwa [sx_prj_ip hy] at hxyz
      · have hx : ¬sxIP p x := fun hx => sx_ip3 hz hw hx hzw hxz.symm hxw.symm
        left
        exact sx_T hx hw hz hzw.symm
  · intro x y z h
    unfold sibRel
    rw [if_pos h]

def addSib (T : Pattern X) (p : X) : Pattern (WithTop X) := ⟨sibRel T.1 p, sibRel_tree T.2 p⟩

def emb : X ↪ WithTop X := ⟨fun x => (x : WithTop X), WithTop.coe_injective⟩

theorem addSib_old (T : Pattern X) (p : X) (a b c : X) :
    T.1 a b c = (addSib T p).1 (emb a) (emb b) (emb c) := by
  show T.1 a b c = sibRel T.1 p a b c
  have hn : ∀ {u v : X}, u ≠ v → ¬(sxIP p (u : WithTop X) ∧ sxIP p (v : WithTop X)) :=
    fun huv h => huv ((sx_ip_coe.1 h.1).trans (sx_ip_coe.1 h.2).symm)
  by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [sx_C ⟨WithTop.coe_injective.ne hd.1, WithTop.coe_injective.ne hd.2.1,
      WithTop.coe_injective.ne hd.2.2⟩ (hn hd.1) (hn hd.2.1) (hn hd.2.2)]
    rfl
  · have h3 : a = b ∨ a = c ∨ b = c := by tauto
    rw [T.2.2.2.2 a b c h3]
    unfold sibRel
    rw [if_pos]
    rcases h3 with h | h | h <;> simp [h]

noncomputable def gm (T : Pattern X) (p : X) : IntNode T.1 → IntNode (addSib T p).1 :=
  gmap emb (addSib T p).1 T.1

def fresh (T : Pattern X) (p : X) : IntNode (addSib T p).1 :=
  ⟨clusterOf (addSib T p).1 (p : WithTop X) ⊤, (p : WithTop X), ⊤, WithTop.coe_ne_top, rfl⟩

theorem gm_inj (T : Pattern X) (p : X) : Function.Injective (gm T p) :=
  gmap_inj emb (addSib_old T p)

theorem sx_fresh_cl (T : Pattern X) (p : X) (z : WithTop X) :
    z ∈ (fresh T p).1 ↔ sxIP p z := by
  show z ∈ clusterOf (addSib T p).1 (p : WithTop X) ⊤ ↔ _
  rw [mem_cl]
  constructor
  · rintro (h | h | h)
    · exact Or.inr h
    · exact Or.inl h
    · by_contra hz
      have h' : sibRel T.1 p z (p : WithTop X) ⊤ = false := h
      rw [sx_T hz sx_ip_p sx_ip_top WithTop.coe_ne_top] at h'
      exact absurd h' (by simp)
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

theorem gm_ne_fresh (T : Pattern X) (p : X) (K : IntNode T.1) : gm T p K ≠ fresh T p := by
  intro h
  have hab := K.2.choose_spec.choose_spec.1
  have h1 : ((K.2.choose : X) : WithTop X) ∈ (gm T p K).1 := mem_clusterOf_left _ _ _
  have h2 : ((K.2.choose_spec.choose : X) : WithTop X) ∈ (gm T p K).1 := mem_cl_right _ _
  rw [h, sx_fresh_cl] at h1 h2
  exact hab ((sx_ip_coe.1 h1).trans (sx_ip_coe.1 h2).symm)

theorem sx_cl_top (T : Pattern X) (p : X) {b : X} (hb : b ≠ p) :
    clusterOf (addSib T p).1 ⊤ (b : WithTop X) = clusterOf (addSib T p).1 (p : WithTop X) b := by
  have hbI : ¬sxIP p (b : WithTop X) := fun h => hb (sx_ip_coe.1 h)
  ext z
  rw [mem_cl, mem_cl]
  show (z = ⊤ ∨ z = ↑b ∨ sibRel T.1 p z ⊤ ↑b = false) ↔
    (z = ↑p ∨ z = ↑b ∨ sibRel T.1 p z ↑p ↑b = false)
  by_cases hz : sxIP p z
  · rcases hz with rfl | rfl
    · rw [sx_F sx_ip_top (Or.inl sx_ip_p)]; simp
    · rw [sx_F sx_ip_p (Or.inl sx_ip_top)]; simp
  · by_cases hzb : z = ↑b
    · simp [hzb]
    · have hzt : z ≠ ⊤ := fun h => hz (Or.inl h)
      have hzp : z ≠ ↑p := fun h => hz (Or.inr h)
      rw [sx_C ⟨hzt, hzb, WithTop.top_ne_coe⟩ (fun h => hz h.1) (fun h => hz h.1)
          (fun h => hbI h.2),
        sx_C ⟨hzp, hzb, fun h => hb (WithTop.coe_injective h).symm⟩ (fun h => hz h.1)
          (fun h => hz h.1) (fun h => hbI h.2),
        sx_prj_ip sx_ip_top, sx_prj_ip sx_ip_p]
      simp only [hzt, hzp, hzb, false_or]

theorem node_cases (T : Pattern X) (p : X) (w : IntNode (addSib T p).1) :
    w = fresh T p ∨ ∃ K, gm T p K = w := by
  have hT := (addSib T p).2
  obtain ⟨Kw, a, b, hab, hK⟩ := w
  subst hK
  have key : ∀ (a' b' : X) (h : a' ≠ b'),
      clusterOf (addSib T p).1 (a' : WithTop X) (b' : WithTop X) = clusterOf (addSib T p).1 a b →
      ∃ K, gm T p K = ⟨clusterOf (addSib T p).1 a b, a, b, hab, rfl⟩ := by
    intro a' b' h e
    refine ⟨⟨clusterOf T.1 a' b', a', b', h, rfl⟩, ?_⟩
    unfold gm
    rw [gmap_spec emb (addSib_old T p) hT h]
    exact Subtype.ext e
  have hfr : clusterOf (addSib T p).1 a b = clusterOf (addSib T p).1 (p : WithTop X) ⊤ →
      (⟨clusterOf (addSib T p).1 a b, a, b, hab, rfl⟩ : IntNode (addSib T p).1) = fresh T p :=
    fun e => Subtype.ext e
  induction a using WithTop.recTopCoe with
  | top =>
    induction b using WithTop.recTopCoe with
    | top => exact absurd rfl hab
    | coe b' =>
      by_cases hb : b' = p
      · subst hb; exact Or.inl (hfr (cl_symm hT _ _))
      · exact Or.inr (key p b' (Ne.symm hb) (sx_cl_top T p hb).symm)
  | coe a' =>
    induction b using WithTop.recTopCoe with
    | top =>
      by_cases ha : a' = p
      · subst ha; exact Or.inl (hfr rfl)
      · exact Or.inr (key p a' (Ne.symm ha) (by rw [cl_symm hT _ ⊤, sx_cl_top T p ha]))
    | coe b' => exact Or.inr (key a' b' (fun h => hab (by rw [h])) rfl)

theorem sx_min_gm (T : Pattern X) (p : X) (K : IntNode T.1) :
    minOf (gm T p K) = ((minOf K : X) : WithTop X) := by
  unfold minOf
  apply le_antisymm
  · apply Finset.min'_le
    exact (mem_gmap emb (addSib_old T p) K _).1 (Finset.min'_mem _ _)
  · apply Finset.le_min'
    intro z hz
    induction z using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      have := (mem_gmap emb (addSib_old T p) K z).2 hz
      exact WithTop.coe_le_coe.2 (Finset.min'_le _ _ this)

theorem flipB_addSib (T : Pattern X) (p : X) (K : IntNode T.1) :
    flipB emb (addSib T p).1 T.1 K = false := by
  unfold flipB
  rw [decide_eq_false_iff_not, not_not]
  have := sx_min_gm T p K
  unfold gm at this
  rw [this]
  exact Or.inl rfl

section Rel
variable (T : Pattern X) (p : X)

theorem om_old (S : IntNode (addSib T p).1 → St) (ρ : ℕ × ℕ) (a b : X) :
    Om (addSib T p).1 S ρ (a : WithTop X) (b : WithTop X) ↔
      Om T.1 (fun K => S (gm T p K)) ρ a b := by
  unfold Om
  have h := cb_restr emb (C := (addSib T p).1) (C' := T.1) (addSib_old T p) (addSib T p).2
    (fun w => S w ρ) a b
  simp only [flipB_addSib, Bool.xor_false] at h
  exact h.symm

theorem sx_ruleLt_old (u : WithTop X → Col) (S : IntNode (addSib T p).1 → St) (j : ℕ) (a b : X) :
    ruleLt (addSib T p).1 u S j (a : WithTop X) (b : WithTop X) ↔
      ruleLt T.1 (fun x => u (x : WithTop X)) (fun K => S (gm T p K)) j a b := by
  unfold ruleLt
  have := om_old T p S (j, (u a j).2) a b
  unfold Om at this
  exact or_congr Iff.rfl (and_congr Iff.rfl this)

theorem psi_old (u : WithTop X → Col) (S : IntNode (addSib T p).1 → St) (a b c : X) :
    psiRel (addSib T p).1 u S (a : WithTop X) (b : WithTop X) (c : WithTop X) ↔
      psiRel T.1 (fun x => u (x : WithTop X)) (fun K => S (gm T p K)) a b c := by
  unfold psiRel Between
  simp only [sx_ruleLt_old, WithTop.coe_injective.ne_iff]

theorem sx_cb_congr {Z : Type} [Fintype Z] [LinearOrder Z] {C : Z → Z → Z → Bool}
    (s : IntNode C → Bool) {x y x' y' : Z} (h : x ≠ y) (h' : x' ≠ y')
    (hcl : clusterOf C x y = clusterOf C x' y') (ho : OnMinSide C x y ↔ OnMinSide C x' y') :
    CatBefore C s x y ↔ CatBefore C s x' y' := by
  have hs : s ⟨clusterOf C x y, x, y, h, rfl⟩ = s ⟨clusterOf C x' y', x', y', h', rfl⟩ :=
    congrArg s (Subtype.ext hcl)
  unfold CatBefore
  constructor
  · rintro ⟨_, hh⟩; exact ⟨h', by rw [← ho, ← hs]; exact hh⟩
  · rintro ⟨_, hh⟩; exact ⟨h, by rw [ho, hs]; exact hh⟩

theorem sx_oms_top_left {a : X} (ha : a ≠ p) :
    OnMinSide (addSib T p).1 ⊤ (a : WithTop X) ↔ OnMinSide (addSib T p).1 (p : WithTop X) a := by
  have hT := (addSib T p).2
  obtain ⟨K, hKdef⟩ : ∃ K, K = clusterOf (addSib T p).1 (p : WithTop X) a := ⟨_, rfl⟩
  have hne : K.Nonempty := ⟨_, hKdef ▸ mem_clusterOf_left _ _ _⟩
  have hpa : (p : WithTop X) ≠ a := fun h => ha (WithTop.coe_injective h).symm
  rw [oms_iff' hT WithTop.top_ne_coe K ((sx_cl_top T p ha).trans hKdef.symm) hne,
    oms_iff' hT hpa K hKdef.symm hne]
  have hK : ∃ x y, x ≠ y ∧ K = clusterOf (addSib T p).1 x y := ⟨_, _, hpa, hKdef⟩
  have htop : (⊤ : WithTop X) ∈ K := by
    rw [hKdef, ← sx_cl_top T p ha]; exact mem_clusterOf_left _ _ _
  have hp : (p : WithTop X) ∈ K := by rw [hKdef]; exact mem_clusterOf_left _ _ _
  rw [ss_xor hT hK htop hp (Finset.min'_mem K hne)]
  have hss : SS (addSib T p).1 K ⊤ (p : WithTop X) := by
    right
    intro h
    have h2 : (a : WithTop X) ∈ (fresh T p).1 := by
      show (a : WithTop X) ∈ clusterOf (addSib T p).1 (p : WithTop X) ⊤
      rw [cl_symm hT, h, hKdef]
      exact mem_cl_right _ _
    exact ha (sx_ip_coe.1 ((sx_fresh_cl T p _).1 h2))
  simp only [hss, true_iff]

theorem om_top_left (S : IntNode (addSib T p).1 → St) (ρ : ℕ × ℕ) {a : X} (ha : a ≠ p) :
    Om (addSib T p).1 S ρ ⊤ (a : WithTop X) ↔ Om (addSib T p).1 S ρ (p : WithTop X) a := by
  have hpa : (p : WithTop X) ≠ a := fun h => ha (WithTop.coe_injective h).symm
  unfold Om
  exact sx_cb_congr _ WithTop.top_ne_coe hpa (sx_cl_top T p ha) (sx_oms_top_left T p ha)

theorem om_top_right (S : IntNode (addSib T p).1 → St) (ρ : ℕ × ℕ) {a : X} (ha : a ≠ p) :
    Om (addSib T p).1 S ρ (a : WithTop X) ⊤ ↔ Om (addSib T p).1 S ρ a (p : WithTop X) := by
  have hT := (addSib T p).2
  have hpa : (p : WithTop X) ≠ a := fun h => ha (WithTop.coe_injective h).symm
  rw [om_swap hT (WithTop.top_ne_coe : (⊤ : WithTop X) ≠ a), om_swap hT hpa,
    om_top_left T p S ρ ha]

theorem sx_fresh_min :
    (clusterOf (addSib T p).1 (p : WithTop X) ⊤).min' ⟨_, mem_clusterOf_left _ _ _⟩ =
      (p : WithTop X) := by
  apply le_antisymm (Finset.min'_le _ _ (mem_clusterOf_left _ _ _))
  apply Finset.le_min'
  intro z hz
  have : sxIP p z := (sx_fresh_cl T p z).1 hz
  rcases this with rfl | rfl
  · exact le_top
  · exact le_rfl

theorem om_p_top (S : IntNode (addSib T p).1 → St) (ρ : ℕ × ℕ) :
    Om (addSib T p).1 S ρ (p : WithTop X) ⊤ ↔ S (fresh T p) ρ = true := by
  unfold Om CatBefore
  have hO : OnMinSide (addSib T p).1 (p : WithTop X) ⊤ := Or.inl (sx_fresh_min T p).symm
  constructor
  · rintro ⟨_, hh⟩; exact hh.1 hO
  · intro h; exact ⟨WithTop.coe_ne_top, iff_of_true hO h⟩

theorem om_top_p (S : IntNode (addSib T p).1 → St) (ρ : ℕ × ℕ) :
    Om (addSib T p).1 S ρ ⊤ (p : WithTop X) ↔ S (fresh T p) ρ = false := by
  have hT := (addSib T p).2
  rw [om_swap hT (WithTop.coe_ne_top : (p : WithTop X) ≠ ⊤), om_p_top, Bool.not_eq_true]

end Rel

def asmCol (u : X → Col) (c : Col) (a : WithTop X) : Col := Option.elim a c u

@[simp] theorem asmCol_coe (u : X → Col) (c : Col) (a : X) : asmCol u c (a : WithTop X) = u a := rfl
@[simp] theorem asmCol_top (u : X → Col) (c : Col) : asmCol u c ⊤ = c := rfl

noncomputable def asmSt (T : Pattern X) (p : X) (s : IntNode T.1 → St) (e : St) :
    IntNode (addSib T p).1 → St :=
  fun w => if h : ∃ K, gm T p K = w then s h.choose else e

@[simp] theorem asmSt_gm (T : Pattern X) (p : X) (s : IntNode T.1 → St) (e : St) (K : IntNode T.1) :
    asmSt T p s e (gm T p K) = s K := by
  have h : ∃ K', gm T p K' = gm T p K := ⟨K, rfl⟩
  simp only [asmSt, dif_pos h]
  exact congrArg s (gm_inj T p h.choose_spec)

@[simp] theorem asmSt_fresh (T : Pattern X) (p : X) (s : IntNode T.1 → St) (e : St) :
    asmSt T p s e (fresh T p) = e := by
  have h : ¬ ∃ K, gm T p K = fresh T p := fun ⟨K, hK⟩ => gm_ne_fresh T p K hK
  simp only [asmSt, dif_neg h]

noncomputable def asm (T : Pattern X) (p : X) (us : (X → Col) × (IntNode T.1 → St))
    (ce : Col × St) : (WithTop X → Col) × (IntNode (addSib T p).1 → St) :=
  (asmCol us.1 ce.1, asmSt T p us.2 ce.2)

noncomputable def sxNodeEquiv (T : Pattern X) (p : X) :
    Option (IntNode T.1) ≃ IntNode (addSib T p).1 :=
  Equiv.ofBijective (fun o => Option.elim o (fresh T p) (gm T p)) (by
    constructor
    · intro o1 o2 h
      cases o1 with
      | none =>
        cases o2 with
        | none => rfl
        | some K => exact absurd h.symm (gm_ne_fresh T p K)
      | some K =>
        cases o2 with
        | none => exact absurd h (gm_ne_fresh T p K)
        | some K' => exact congrArg some (gm_inj T p h)
    · intro w
      rcases node_cases T p w with h | ⟨K, h⟩
      · exact ⟨none, h.symm⟩
      · exact ⟨some K, h⟩)

theorem sx_asmSt_eq (T : Pattern X) (p : X) (s : IntNode T.1 → St) (e : St) :
    asmSt T p s e = fun w => Option.elim ((sxNodeEquiv T p).symm w) e s := by
  funext w
  obtain ⟨o, rfl⟩ := (sxNodeEquiv T p).surjective w
  rw [Equiv.symm_apply_apply]
  cases o with
  | none => exact asmSt_fresh T p s e
  | some K => exact asmSt_gm T p s e K

theorem sx_opt_mp {ι κ β : Type} [Fintype ι] [Fintype κ] [MeasurableSpace β] (μ : Measure β)
    [SigmaFinite μ] (E : Option ι ≃ κ) :
    MeasurePreserving (fun z : (ι → β) × β => fun k : κ => Option.elim (E.symm k) z.2 z.1)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : κ => μ) := by
  have hm : Measurable (fun z : (ι → β) × β => fun k : κ => Option.elim (E.symm k) z.2 z.1) := by
    apply measurable_pi_lambda
    intro k
    cases E.symm k with
    | none => exact measurable_snd
    | some i => exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : (ι → β) × β => fun k : κ => Option.elim (E.symm k) z.2 z.1) ⁻¹'
      Set.univ.pi s = (Set.univ.pi fun i => s (E (some i))) ×ˢ s (E none) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · have := h (E (some i)); simpa using this
      · have := h (E none); simpa using this
    · rintro ⟨h1, h2⟩ k
      obtain ⟨o, rfl⟩ := E.surjective k
      cases o with
      | none => simpa using h2
      | some i => simpa using h1 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, ← E.prod_comp (fun k => μ (s k)),
    Fintype.prod_option, mul_comm]

theorem sx_rearr_mp {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μb μc μd)
  have h3 := (Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd)
  have h4 := measurePreserving_prodAssoc μc μb μd
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μa μc (μb.prod μd))
  have h := (h5.comp ((MeasurePreserving.id μa).prod (h4.comp (h3.comp h2)))).comp h1
  convert h using 1
  funext z
  rfl

variable (α : Measure Col) (ν : Measure St) [IsProbabilityMeasure α] [IsProbabilityMeasure ν]

theorem asm_mp (T : Pattern X) (p : X) :
    MeasurePreserving (fun z : ((X → Col) × (IntNode T.1 → St)) × (Col × St) => asm T p z.1 z.2)
      ((PT α ν T).prod (α.prod ν)) (PT α ν (addSib T p)) := by
  have hR := sx_rearr_mp (Measure.pi fun _ : X => α) (Measure.pi fun _ : IntNode T.1 => ν) α ν
  have h1 := sx_opt_mp (κ := WithTop X) α (Equiv.refl (Option X))
  have h2 := sx_opt_mp ν (sxNodeEquiv T p)
  have h3 := (h1.prod h2).comp hR
  unfold PT
  convert h3 using 1
  funext z
  simp only [asm, Function.comp_apply, Prod.map_apply, sx_asmSt_eq]
  rfl

theorem ext_ae (T : Pattern X) (p : X)
    {R : (WithTop X → Col) × (IntNode (addSib T p).1 → St) → Prop}
    (h : ∀ᵐ x ∂PT α ν (addSib T p), R x) :
    ∀ᵐ us ∂PT α ν T, ∀ᵐ ce ∂α.prod ν, R (asm T p us ce) := by
  have hmp := asm_mp α ν T p
  have h2 : ∀ᵐ y ∂((PT α ν T).prod (α.prod ν)).map
      (fun z : ((X → Col) × (IntNode T.1 → St)) × (Col × St) => asm T p z.1 z.2), R y := by
    rwa [hmp.map_eq]
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map hmp.measurable.aemeasurable h2)

theorem ext_contra1 (T : Pattern X) (p : X)
    {R : (WithTop X → Col) × (IntNode (addSib T p).1 → St) → Prop}
    (hR : ∀ᵐ x ∂PT α ν (addSib T p), R x)
    {Bad : (X → Col) × (IntNode T.1 → St) → Prop} {G1 : Set (Col × St)}
    (h1 : 0 < (α.prod ν) G1)
    (himp : ∀ us ce1, R (asm T p us ce1) → Bad us → ce1 ∈ G1 → False) :
    ∀ᵐ us ∂PT α ν T, ¬ Bad us := by
  filter_upwards [ext_ae α ν T p hR] with us hus hbad
  have : ∀ᵐ ce ∂α.prod ν, ce ∉ G1 := hus.mono fun ce hce hmem => himp us ce hce hbad hmem
  exact h1.ne' (measure_eq_zero_iff_ae_notMem.2 this)

theorem ext_contra2 (T : Pattern X) (p : X) (q : WithTop X)
    {R : (WithTop (WithTop X) → Col) × (IntNode (addSib (addSib T p) q).1 → St) → Prop}
    (hR : ∀ᵐ x ∂PT α ν (addSib (addSib T p) q), R x)
    {Bad : (X → Col) × (IntNode T.1 → St) → Prop} {G1 G2 : Set (Col × St)}
    (h1 : 0 < (α.prod ν) G1) (h2 : 0 < (α.prod ν) G2)
    (himp : ∀ us ce1 ce2, R (asm (addSib T p) q (asm T p us ce1) ce2) → Bad us → ce1 ∈ G1 →
      ce2 ∈ G2 → False) :
    ∀ᵐ us ∂PT α ν T, ¬ Bad us := by
  filter_upwards [ext_ae α ν T p (ext_ae α ν (addSib T p) q hR)] with us hus hbad
  have : ∀ᵐ ce1 ∂α.prod ν, ce1 ∉ G1 := hus.mono fun ce1 hce1 hmem1 =>
    h2.ne' (measure_eq_zero_iff_ae_notMem.2
      (hce1.mono fun ce2 hce2 hmem2 => himp us ce1 ce2 hce2 hbad hmem1 hmem2))
  exact h1.ne' (measure_eq_zero_iff_ae_notMem.2 this)

theorem ext_contra3 (T : Pattern X) (p : X) (q : WithTop X) (r : WithTop (WithTop X))
    {R : (WithTop (WithTop (WithTop X)) → Col) ×
      (IntNode (addSib (addSib (addSib T p) q) r).1 → St) → Prop}
    (hR : ∀ᵐ x ∂PT α ν (addSib (addSib (addSib T p) q) r), R x)
    {Bad : (X → Col) × (IntNode T.1 → St) → Prop} {G1 G2 G3 : Set (Col × St)}
    (h1 : 0 < (α.prod ν) G1) (h2 : 0 < (α.prod ν) G2) (h3 : 0 < (α.prod ν) G3)
    (himp : ∀ us ce1 ce2 ce3,
      R (asm (addSib (addSib T p) q) r (asm (addSib T p) q (asm T p us ce1) ce2) ce3) →
      Bad us → ce1 ∈ G1 → ce2 ∈ G2 → ce3 ∈ G3 → False) :
    ∀ᵐ us ∂PT α ν T, ¬ Bad us := by
  filter_upwards [ext_ae α ν T p (ext_ae α ν (addSib T p) q
    (ext_ae α ν (addSib (addSib T p) q) r hR))] with us hus hbad
  have : ∀ᵐ ce1 ∂α.prod ν, ce1 ∉ G1 := hus.mono fun ce1 hce1 hmem1 =>
    h2.ne' (measure_eq_zero_iff_ae_notMem.2 (hce1.mono fun ce2 hce2 hmem2 =>
      h3.ne' (measure_eq_zero_iff_ae_notMem.2 (hce2.mono fun ce3 hce3 hmem3 =>
        himp us ce1 ce2 ce3 hce3 hbad hmem1 hmem2 hmem3))))
  exact h1.ne' (measure_eq_zero_iff_ae_notMem.2 this)

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP

def ASet (j : ℕ) (a : ℝ × ℕ) : Set Col := {c | c j = a}

theorem measurableSet_ASet (j : ℕ) (a : ℝ × ℕ) : MeasurableSet (ASet j a) := by
  exact (measurableSet_singleton a).preimage (measurable_pi_apply j)

section Defs
variable (α : Measure Col)

def IsAtom (t : ℕ × (ℝ × ℕ)) : Prop := 0 < α (ASet t.1 t.2)

abbrev AtomV : Type := {t : ℕ × (ℝ × ℕ) // IsAtom α t}

def aG : SimpleGraph (AtomV α) :=
  SimpleGraph.fromRel fun t t' => t.1.1 ≠ t'.1.1 ∧ 0 < α (ASet t.1.1 t.1.2 ∩ ASet t'.1.1 t'.1.2)

abbrev Comp : Type := (aG α).ConnectedComponent

open Classical in

noncomputable def locOf (c : Col) : Comp α ⊕ Col :=
  if h : ∃ j, IsAtom α (j, c j) then
    Sum.inl ((aG α).connectedComponentMk ⟨(Nat.find h, c (Nat.find h)), Nat.find_spec h⟩)
  else Sum.inr c

def IsSplit (t : AtomV α) (j : ℕ) (b0 b1 : ℝ × ℕ) : Prop :=
  toLex b0 < toLex b1 ∧ 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b0) ∧
    0 < α (ASet t.1.1 t.1.2 ∩ ASet j b1)

def IsEdge (κ : Comp α) : Prop :=
  ∃ t j b0 b1, (aG α).connectedComponentMk t = κ ∧ IsSplit α t j b0 b1

open Classical in

noncomputable def rho (κ : Comp α) : ℕ × ℕ :=
  if h : IsEdge α κ then (h.choose_spec.choose, h.choose_spec.choose_spec.choose.2) else (0, 0)

open Classical in

noncomputable def belowE (κ : Comp α) (c : Col) : Prop :=
  if h : IsEdge α κ then
    toLex h.choose_spec.choose_spec.choose < toLex (c h.choose_spec.choose) ∧
      toLex (c h.choose_spec.choose) < toLex h.choose_spec.choose_spec.choose_spec.choose
  else False

theorem split_spec (κ : Comp α) (h : IsEdge α κ) :
    ∃ t j b0 b1, (aG α).connectedComponentMk t = κ ∧ IsSplit α t j b0 b1 ∧
      rho α κ = (j, b0.2) ∧
      ∀ c, belowE α κ c ↔ (toLex b0 < toLex (c j) ∧ toLex (c j) < toLex b1) := by
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2, ?_, ?_⟩
  · rw [rho, dif_pos h]
  · intro c
    rw [belowE, dif_pos h]

def OneComp (c : Col) : Prop :=
  ∀ j (h : IsAtom α (j, c j)), locOf α c = Sum.inl ((aG α).connectedComponentMk ⟨(j, c j), h⟩)

theorem locOf_inl {c : Col} {κ : Comp α} (h : locOf α c = Sum.inl κ) :
    ∃ j, ∃ h : IsAtom α (j, c j), (aG α).connectedComponentMk ⟨(j, c j), h⟩ = κ := by
  unfold locOf at h
  split_ifs at h with hh
  · exact ⟨_, _, Sum.inl_injective h⟩

theorem locOf_inr {c d : Col} (h : locOf α c = Sum.inr d) : d = c ∧ ∀ j, ¬ IsAtom α (j, c j) := by
  unfold locOf at h
  split_ifs at h with hh
  · exact ⟨(Sum.inr_injective h).symm, fun j hj => hh ⟨j, hj⟩⟩

theorem loc_eq_of_tie {c d : Col} (hc : OneComp α c) (hd : OneComp α d) {j : ℕ}
    (h : c j = d j) (ha : IsAtom α (j, c j)) : locOf α c = locOf α d := by
  have ha' : IsAtom α (j, d j) := h ▸ ha
  have e : (⟨(j, c j), ha⟩ : AtomV α) = ⟨(j, d j), ha'⟩ := Subtype.ext (by simp [h])
  rw [hc j ha, hd j ha', e]

theorem loc_of_split {c : Col} (hc : OneComp α c) {t : AtomV α} {j : ℕ} {b0 b1 : ℝ × ℕ}
    (hs : IsSplit α t j b0 b1) (h : c j = b0 ∨ c j = b1) :
    locOf α c = Sum.inl ((aG α).connectedComponentMk t) := by
  have hb : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j (c j)) := by
    rcases h with h | h <;> rw [h]
    · exact hs.2.1
    · exact hs.2.2
  have ha : IsAtom α (j, c j) := lt_of_lt_of_le hb (measure_mono Set.inter_subset_right)
  rw [hc j ha]
  congr 1
  by_cases hj : j = t.1.1
  · by_cases hv : c j = t.1.2
    · congr 1
      exact Subtype.ext (Prod.ext hj hv)
    · exfalso
      have : ASet t.1.1 t.1.2 ∩ ASet j (c j) = ∅ := by
        ext d
        simp only [ASet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2
        subst hj
        exact hv (h2 ▸ h1)
      rw [this, measure_empty] at hb
      exact lt_irrefl _ hb
  · apply SimpleGraph.ConnectedComponent.eq.mpr
    apply SimpleGraph.Adj.reachable
    rw [aG, SimpleGraph.fromRel_adj]
    refine ⟨fun e => hj (congrArg (fun x : AtomV α => x.1.1) e), Or.inr ⟨fun e => hj e.symm, ?_⟩⟩
    exact hb

theorem loc_of_atom {c : Col} (hc : OneComp α c) (t : AtomV α) (h : c ∈ ASet t.1.1 t.1.2) :
    locOf α c = Sum.inl ((aG α).connectedComponentMk t) := by
  have h' : c t.1.1 = t.1.2 := h
  have ha : IsAtom α (t.1.1, c t.1.1) := by rw [h']; exact t.2
  rw [hc t.1.1 ha]
  have e : (⟨(t.1.1, c t.1.1), ha⟩ : AtomV α) = t := Subtype.ext (Prod.ext rfl h')
  rw [e]

end Defs

section Measure
variable (α : Measure Col) [IsProbabilityMeasure α]

theorem countable_atoms (j : ℕ) : {a : ℝ × ℕ | IsAtom α (j, a)}.Countable := by
  exact Measure.countable_meas_level_set_pos (measurable_pi_apply (X := fun _ : ℕ => ℝ × ℕ) j)

instance countable_atomV : Countable (AtomV α) := by
  have hc : {t : ℕ × (ℝ × ℕ) | IsAtom α t}.Countable := by
    have : {t : ℕ × (ℝ × ℕ) | IsAtom α t} =
        ⋃ j : ℕ, (fun a => (j, a)) '' {a : ℝ × ℕ | IsAtom α (j, a)} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun h => ⟨t.1, t.2, h, rfl⟩, fun ⟨j, a, h, e⟩ => e ▸ h⟩
    rw [this]
    exact Set.countable_iUnion fun j => (countable_atoms α j).image _
  exact hc.to_subtype

instance countable_comp : Countable (Comp α) := by
  apply Function.Surjective.countable (f := (aG α).connectedComponentMk)
  intro κ
  exact κ.ind (fun v => ⟨v, rfl⟩)

theorem ae_oneComp : ∀ᵐ c ∂α, OneComp α c := by
  have key : ∀ᵐ c ∂α, ∀ t t' : AtomV α, c ∈ ASet t.1.1 t.1.2 → c ∈ ASet t'.1.1 t'.1.2 →
      (aG α).connectedComponentMk t = (aG α).connectedComponentMk t' := by
    rw [ae_all_iff]; intro t
    rw [ae_all_iff]; intro t'
    by_cases hm : (aG α).connectedComponentMk t = (aG α).connectedComponentMk t'
    · exact Filter.Eventually.of_forall fun _ _ _ => hm
    · have h0 : α (ASet t.1.1 t.1.2 ∩ ASet t'.1.1 t'.1.2) = 0 := by
        by_contra hne
        have hpos := pos_iff_ne_zero.mpr hne
        apply hm
        by_cases hj : t.1.1 = t'.1.1
        · by_cases hv : t.1.2 = t'.1.2
          · rw [Subtype.ext (Prod.ext hj hv)]
          · have : ASet t.1.1 t.1.2 ∩ ASet t'.1.1 t'.1.2 = ∅ := by
              ext d
              simp only [ASet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and]
              intro h1 h2
              rw [hj] at h1
              exact hv (h1.symm.trans h2)
            rw [this, measure_empty] at hpos
            exact absurd hpos (lt_irrefl _)
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          rw [aG, SimpleGraph.fromRel_adj]
          exact ⟨fun e => hj (congrArg (fun x : AtomV α => x.1.1) e), Or.inl ⟨hj, hpos⟩⟩
      rw [ae_iff]
      refine measure_mono_null ?_ h0
      intro c hc
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at hc
      exact ⟨hc.1, hc.2.1⟩
  filter_upwards [key] with c hc
  intro j h
  have hex : ∃ j, IsAtom α (j, c j) := ⟨j, h⟩
  unfold locOf
  rw [dif_pos hex]
  congr 1
  exact hc _ _ rfl rfl

theorem ae_tie_atom : ∀ᵐ cd ∂α.prod α, ∀ j, cd.1 j = cd.2 j → IsAtom α (j, cd.1 j) := by
  rw [ae_all_iff]
  intro j
  have hA : MeasurableSet {a : ℝ × ℕ | IsAtom α (j, a)} := (countable_atoms α j).measurableSet
  have hB : MeasurableSet {cd : Col × Col | cd.1 j = cd.2 j ∧ ¬ IsAtom α (j, cd.1 j)} := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)
    · exact (hA.preimage ((measurable_pi_apply j).comp measurable_fst)).compl
  rw [ae_iff]
  refine measure_mono_null ?_ ((Measure.measure_prod_null hB).mpr
    (Filter.Eventually.of_forall fun c => ?_))
  · intro cd hcd
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hcd
    exact hcd
  · show α {d | c j = d j ∧ ¬ IsAtom α (j, c j)} = 0
    by_cases ha : IsAtom α (j, c j)
    · simp [ha]
    · have h0 : α (ASet j (c j)) = 0 := by
        unfold IsAtom at ha
        exact le_antisymm (not_lt.mp ha) zero_le
      refine measure_mono_null ?_ h0
      intro d hd
      exact hd.1.symm

theorem ae_diffuse_ne : ∀ᵐ cd ∂α.prod α, (∀ j, ¬ IsAtom α (j, cd.1 j)) → cd.1 ≠ cd.2 := by
  filter_upwards [ae_tie_atom α] with cd h hna heq
  exact hna 0 (h 0 (by rw [heq]))

theorem ae_pi_one {Y : Type} [Fintype Y] {P : Col → Prop} (h : ∀ᵐ c ∂α, P c) :
    ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ∀ y, P (u y) := by
  rw [ae_all_iff]
  intro y
  exact Measure.tendsto_eval_ae_ae.eventually h

theorem ae_pi_two {Y : Type} [Fintype Y] {P : Col → Col → Prop}
    (h : ∀ᵐ cd ∂α.prod α, P cd.1 cd.2) :
    ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ∀ x y, x ≠ y → P (u x) (u y) := by
  classical
  rw [ae_all_iff]; intro x
  rw [ae_all_iff]; intro y
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ h => absurd hxy h
  have hF : Measurable (fun u : Y → Col => (u x, u y)) :=
    (measurable_pi_apply x).prodMk (measurable_pi_apply y)
  have hmap : (Measure.pi (fun _ : Y => α)).map (fun u : Y → Col => (u x, u y)) = α.prod α := by
    symm
    apply Measure.prod_eq
    intro s t hs ht
    rw [Measure.map_apply hF (hs.prod ht)]
    have hset : (fun u : Y → Col => (u x, u y)) ⁻¹' (s ×ˢ t) =
        Set.pi Set.univ (fun i => (if i = x then s else Set.univ) ∩
          (if i = y then t else Set.univ)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩ i
        constructor
        · split_ifs with hi
          · exact hi ▸ h1
          · trivial
        · split_ifs with hi
          · exact hi ▸ h2
          · trivial
      · intro h
        refine ⟨?_, ?_⟩
        · have := (h x).1
          simpa using this
        · have := (h y).2
          simpa using this
    rw [hset, Measure.pi_pi]
    rw [Finset.prod_eq_mul x y hxy]
    · simp [hxy, Ne.symm hxy]
    · intro c _ hc
      simp [hc.1, hc.2]
    · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have h' : ∀ᵐ cd ∂(Measure.pi (fun _ : Y => α)).map (fun u : Y → Col => (u x, u y)),
      P cd.1 cd.2 := by
    rw [hmap]; exact h
  filter_upwards [ae_of_ae_map hF.aemeasurable h'] with u hu _
  exact hu

theorem measurableSet_lexLt (t : ℝ × ℕ) : MeasurableSet {q : ℝ × ℕ | toLex q < toLex t} := by
  have : {q : ℝ × ℕ | toLex q < toLex t} =
      {q : ℝ × ℕ | q.1 < t.1} ∪ (Prod.fst ⁻¹' {t.1} ∩ Prod.snd ⁻¹' {n : ℕ | n < t.2}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Prod.Lex.toLex_lt_toLex, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [this]
  refine MeasurableSet.union (measurableSet_lt measurable_fst measurable_const) ?_
  exact ((measurableSet_singleton _).preimage measurable_fst).inter
    ((MeasurableSet.of_discrete).preimage measurable_snd)

theorem measurableSet_lexGe (t : ℝ × ℕ) : MeasurableSet {q : ℝ × ℕ | toLex t ≤ toLex q} := by
  have : {q : ℝ × ℕ | toLex t ≤ toLex q} = {q : ℝ × ℕ | toLex q < toLex t}ᶜ := by
    ext q; simp
  rw [this]; exact (measurableSet_lexLt t).compl

theorem pos_mono' {ν : Measure (ℝ × ℕ)} {A B : Set (ℝ × ℕ)} (h : 0 < ν A) (hAB : A ⊆ B) :
    0 < ν B := lt_of_lt_of_le h (measure_mono hAB)

theorem restr_pos {ν : Measure (ℝ × ℕ)} {L S : Set (ℝ × ℕ)} (hL : MeasurableSet L)
    (h : 0 < ν.restrict L S) : 0 < ν (S ∩ L) := by
  rwa [Measure.restrict_apply' hL] at h

theorem nonempty_of_pos {ν : Measure (ℝ × ℕ)} {S : Set (ℝ × ℕ)} (h : 0 < ν S) : S.Nonempty :=
  nonempty_of_measure_ne_zero h.ne'

theorem one_point (ν : Measure (ℝ × ℕ)) [IsFiniteMeasure ν]
    (hns : ∀ t : ℝ × ℕ, ν {q | toLex q < toLex t} = 0 ∨ ν {q | toLex t ≤ toLex q} = 0) :
    ∃ p, ν {p}ᶜ = 0 := by
  by_cases h0 : ν Set.univ = 0
  · exact ⟨0, measure_mono_null (Set.subset_univ _) h0⟩
  set f : ℝ → ENNReal := fun x => ν {q : ℝ × ℕ | q.1 < x} with hf
  set g : ℝ → ENNReal := fun x => ν {q : ℝ × ℕ | x ≤ q.1} with hg
  have hdich : ∀ x, f x = 0 ∨ g x = 0 := by
    intro x
    have e1 : {q : ℝ × ℕ | toLex q < toLex ((x, 0) : ℝ × ℕ)} = {q : ℝ × ℕ | q.1 < x} := by
      ext q; simp [Prod.Lex.toLex_lt_toLex]
    have e2 : {q : ℝ × ℕ | toLex ((x, 0) : ℝ × ℕ) ≤ toLex q} = {q : ℝ × ℕ | x ≤ q.1} := by
      ext q; simp only [Set.mem_ofPred_eq, Prod.Lex.toLex_le_toLex, zero_le, and_true]
      constructor
      · rintro (h | h)
        · exact h.le
        · exact h.le
      · intro h; rcases h.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h
    have := hns (x, 0)
    rw [e1, e2] at this
    exact this
  have fmono : Monotone f := fun x y hxy =>
    measure_mono fun q (hq : q.1 < x) => (lt_of_lt_of_le hq hxy : q.1 < y)
  have hexU : ∃ n : ℕ, 0 < f n := by
    by_contra hc
    push Not at hc
    apply h0
    refine measure_mono_null ?_ (measure_iUnion_null fun n : ℕ => nonpos_iff_eq_zero.mp (hc n))
    intro q _
    obtain ⟨n, hn⟩ := exists_nat_gt q.1
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hexL : ∃ n : ℕ, 0 < g (-(n : ℝ)) := by
    by_contra hc
    push Not at hc
    apply h0
    refine measure_mono_null ?_ (measure_iUnion_null fun n : ℕ => nonpos_iff_eq_zero.mp (hc n))
    intro q _
    obtain ⟨n, hn⟩ := exists_nat_ge (-q.1)
    exact Set.mem_iUnion.mpr ⟨n, by show -(n : ℝ) ≤ q.1; linarith⟩
  obtain ⟨n1, hn1⟩ := hexU
  obtain ⟨n2, hn2⟩ := hexL
  set S : Set ℝ := {x | f x = 0} with hS
  have hSne : S.Nonempty := ⟨-(n2 : ℝ), (hdich _).resolve_right hn2.ne'⟩
  have hSbdd : BddAbove S := by
    refine ⟨n1, fun x (hx : f x = 0) => ?_⟩
    by_contra hlt
    push Not at hlt
    have := fmono hlt.le
    rw [hx] at this
    exact absurd (le_antisymm this zero_le) hn1.ne'
  set x0 := sSup S with hx0
  have hlow : ν {q : ℝ × ℕ | q.1 < x0} = 0 := by
    have hk : ∀ k : ℕ, f (x0 - 1 / ((k : ℝ) + 1)) = 0 := by
      intro k
      have hlt : x0 - 1 / ((k : ℝ) + 1) < sSup S := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨s, hs, hlt'⟩ := exists_lt_of_lt_csSup hSne hlt
      exact le_antisymm ((fmono hlt'.le).trans (le_of_eq hs)) zero_le
    refine measure_mono_null ?_ (measure_iUnion_null hk)
    intro q (hq : q.1 < x0)
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (sub_pos.mpr hq)
    exact Set.mem_iUnion.mpr ⟨k, show q.1 < x0 - 1 / ((k : ℝ) + 1) by linarith⟩
  have hhigh : ν {q : ℝ × ℕ | x0 < q.1} = 0 := by
    have hk : ∀ k : ℕ, g (x0 + 1 / ((k : ℝ) + 1)) = 0 := by
      intro k
      refine (hdich _).resolve_left ?_
      intro hS'
      have := le_csSup hSbdd (show x0 + 1 / ((k : ℝ) + 1) ∈ S from hS')
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    refine measure_mono_null ?_ (measure_iUnion_null hk)
    intro q (hq : x0 < q.1)
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (sub_pos.mpr hq)
    exact Set.mem_iUnion.mpr ⟨k, show x0 + 1 / ((k : ℝ) + 1) ≤ q.1 by linarith⟩
  have hpt : ∃ n : ℕ, 0 < ν {((x0, n) : ℝ × ℕ)} := by
    by_contra hc
    push Not at hc
    apply h0
    refine measure_mono_null ?_ (measure_union_null (measure_union_null hlow hhigh)
      (measure_iUnion_null fun n : ℕ => nonpos_iff_eq_zero.mp (hc n)))
    intro q _
    rcases lt_trichotomy q.1 x0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨q.2, by simp [← h]⟩)
    · exact Or.inl (Or.inr h)
  obtain ⟨n, hn⟩ := hpt
  refine ⟨(x0, n), ?_⟩
  have hA : ν {q : ℝ × ℕ | toLex q < toLex ((x0, n) : ℝ × ℕ)} = 0 := by
    refine (hns _).resolve_right ?_
    refine (pos_mono' hn ?_).ne'
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    rw [hq]; exact le_refl (toLex ((x0, n) : ℝ × ℕ))
  have hB : ν {q : ℝ × ℕ | toLex ((x0, n + 1) : ℝ × ℕ) ≤ toLex q} = 0 := by
    refine (hns _).resolve_left ?_
    refine (pos_mono' hn ?_).ne'
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    rw [hq]
    simp [Prod.Lex.toLex_lt_toLex]
  refine measure_mono_null ?_ (measure_union_null hA hB)
  intro q hq
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
  rcases lt_or_ge (toLex q) (toLex ((x0, n) : ℝ × ℕ)) with h | h
  · exact Or.inl h
  · right
    have h' : toLex ((x0, n) : ℝ × ℕ) < toLex q :=
      lt_of_le_of_ne h (fun e => hq (toLex.injective e).symm)
    show toLex ((x0, n + 1) : ℝ × ℕ) ≤ toLex q
    rw [Prod.Lex.toLex_lt_toLex] at h'
    rw [Prod.Lex.toLex_le_toLex]
    rcases h' with h' | ⟨h1, h2⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h1, h2⟩

theorem split_or_point (ν : Measure (ℝ × ℕ)) [IsFiniteMeasure ν] :
    (∃ V : Finset (ℝ × ℕ), V.card ≤ 1 ∧ ν (↑V)ᶜ = 0) ∨
    ∃ t : ℝ × ℕ, 0 < ν {q | toLex q < toLex t} ∧ 0 < ν {q | toLex t ≤ toLex q} := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨p, hp⟩ := one_point ν (fun t => by
    by_cases ht : 0 < ν {q | toLex q < toLex t}
    · exact Or.inr (nonpos_iff_eq_zero.mp (h2 t ht))
    · exact Or.inl (nonpos_iff_eq_zero.mp (not_lt.mp ht)))
  exact h1 {p} (by simp) (by simpa using hp)

theorem carrier_union (ν : Measure (ℝ × ℕ)) (t : ℝ × ℕ) (V1 V2 : Finset (ℝ × ℕ))
    (h1 : ν.restrict {q | toLex q < toLex t} (↑V1)ᶜ = 0)
    (h2 : ν.restrict {q | toLex t ≤ toLex q} (↑V2)ᶜ = 0) : ν (↑(V1 ∪ V2))ᶜ = 0 := by
  rw [Measure.restrict_apply' (measurableSet_lexLt t)] at h1
  rw [Measure.restrict_apply' (measurableSet_lexGe t)] at h2
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro q hq
  simp only [Finset.coe_union, Set.mem_compl_iff, Set.mem_union, not_or] at hq
  rcases lt_or_ge (toLex q) (toLex t) with h | h
  · exact Or.inl ⟨hq.1, h⟩
  · exact Or.inr ⟨hq.2, h⟩

theorem three_pieces (ν : Measure (ℝ × ℕ)) [IsFiniteMeasure ν] :
    (∃ V : Finset (ℝ × ℕ), V.card ≤ 2 ∧ ν (↑V)ᶜ = 0) ∨
    ∃ t1 t2 : ℝ × ℕ, toLex t1 < toLex t2 ∧
      0 < ν {q | toLex q < toLex t1} ∧ 0 < ν {q | toLex t1 ≤ toLex q ∧ toLex q < toLex t2} ∧
      0 < ν {q | toLex t2 ≤ toLex q} := by
  rcases split_or_point ν with ⟨V, hV, hV0⟩ | ⟨t, hL, hR⟩
  · exact Or.inl ⟨V, hV.trans (by norm_num), hV0⟩
  have mL := measurableSet_lexLt t
  have mR := measurableSet_lexGe t
  rcases split_or_point (ν.restrict {q | toLex q < toLex t}) with ⟨VL, hVL, hVL0⟩ | ⟨s, hs1, hs2⟩
  · rcases split_or_point (ν.restrict {q | toLex t ≤ toLex q}) with
      ⟨VR, hVR, hVR0⟩ | ⟨s, hs1, hs2⟩
    · refine Or.inl ⟨VL ∪ VR, ?_, carrier_union ν t VL VR hVL0 hVR0⟩
      exact (Finset.card_union_le _ _).trans (by omega)
    · have a1 := restr_pos mR hs1
      have a2 := restr_pos mR hs2
      obtain ⟨q, hq1, hq2⟩ := nonempty_of_pos a1
      refine Or.inr ⟨t, s, lt_of_le_of_lt hq2 hq1, hL, pos_mono' a1 ?_, pos_mono' a2 ?_⟩
      · intro q hq; exact ⟨hq.2, hq.1⟩
      · intro q hq; exact hq.1
  · have a1 := restr_pos mL hs1
    have a2 := restr_pos mL hs2
    obtain ⟨q, hq1, hq2⟩ := nonempty_of_pos a2
    refine Or.inr ⟨s, t, lt_of_le_of_lt hq1 hq2, pos_mono' a1 ?_, pos_mono' a2 ?_, hR⟩
    · intro q hq; exact hq.1
    · intro q hq; exact ⟨hq.1, hq.2⟩

theorem four_pieces (μ : Measure (ℝ × ℕ)) [IsFiniteMeasure μ] :
    (∃ V : Finset (ℝ × ℕ), V.card ≤ 3 ∧ μ (↑V)ᶜ = 0) ∨
    ∃ t1 t2 t3 : ℝ × ℕ, toLex t1 < toLex t2 ∧ toLex t2 < toLex t3 ∧
      0 < μ {q | toLex q < toLex t1} ∧ 0 < μ {q | toLex t1 ≤ toLex q ∧ toLex q < toLex t2} ∧
      0 < μ {q | toLex t2 ≤ toLex q ∧ toLex q < toLex t3} ∧ 0 < μ {q | toLex t3 ≤ toLex q} := by
  rcases split_or_point μ with ⟨V, hV, hV0⟩ | ⟨t, hL, hR⟩
  · exact Or.inl ⟨V, hV.trans (by norm_num), hV0⟩
  have mL := measurableSet_lexLt t
  have mR := measurableSet_lexGe t
  rcases three_pieces (μ.restrict {q | toLex q < toLex t}) with
    ⟨VL, hVL, hVL0⟩ | ⟨s1, s2, h12, a1, a2, a3⟩
  swap
  · have b1 := restr_pos mL a1
    have b2 := restr_pos mL a2
    have b3 := restr_pos mL a3
    obtain ⟨q, hq1, hq2⟩ := nonempty_of_pos b3
    refine Or.inr ⟨s1, s2, t, h12, lt_of_le_of_lt hq1 hq2, pos_mono' b1 ?_, pos_mono' b2 ?_,
      pos_mono' b3 ?_, hR⟩
    · intro q hq; exact hq.1
    · intro q hq; exact hq.1
    · intro q hq; exact ⟨hq.1, hq.2⟩
  rcases three_pieces (μ.restrict {q | toLex t ≤ toLex q}) with
    ⟨VR, hVR, hVR0⟩ | ⟨s1, s2, h12, a1, a2, a3⟩
  swap
  · have b1 := restr_pos mR a1
    have b2 := restr_pos mR a2
    have b3 := restr_pos mR a3
    obtain ⟨q, hq1, hq2⟩ := nonempty_of_pos b1
    refine Or.inr ⟨t, s1, s2, lt_of_le_of_lt hq2 hq1, h12, hL, pos_mono' b1 ?_, pos_mono' b2 ?_,
      pos_mono' b3 ?_⟩
    · intro q hq; exact ⟨hq.2, hq.1⟩
    · intro q hq; exact hq.1
    · intro q hq; exact hq.1
  rcases split_or_point (μ.restrict {q | toLex q < toLex t}) with ⟨WL, hWL, hWL0⟩ | ⟨s, hs1, hs2⟩
  · refine Or.inl ⟨WL ∪ VR, ?_, carrier_union μ t WL VR hWL0 hVR0⟩
    exact (Finset.card_union_le _ _).trans (by omega)
  rcases split_or_point (μ.restrict {q | toLex t ≤ toLex q}) with ⟨WR, hWR, hWR0⟩ | ⟨s', hs1', hs2'⟩
  · refine Or.inl ⟨VL ∪ WR, ?_, carrier_union μ t VL WR hVL0 hWR0⟩
    exact (Finset.card_union_le _ _).trans (by omega)
  have b1 := restr_pos mL hs1
  have b2 := restr_pos mL hs2
  have b3 := restr_pos mR hs1'
  have b4 := restr_pos mR hs2'
  obtain ⟨q, hq1, hq2⟩ := nonempty_of_pos b2
  obtain ⟨q', hq1', hq2'⟩ := nonempty_of_pos b3
  refine Or.inr ⟨s, t, s', lt_of_le_of_lt hq1 hq2, lt_of_le_of_lt hq2' hq1', pos_mono' b1 ?_,
    pos_mono' b2 ?_, pos_mono' b3 ?_, pos_mono' b4 ?_⟩
  · intro q hq; exact hq.1
  · intro q hq; exact ⟨hq.1, hq.2⟩
  · intro q hq; exact ⟨hq.2, hq.1⟩
  · intro q hq; exact hq.1

end Measure

section Sym
variable (ν : Measure St) [IsProbabilityMeasure ν]

theorem nu_flip (hν : ν.map (fun s i => !s i) = ν) {S : Set St} (hS : MeasurableSet S) :
    ν ((fun s i => !s i) ⁻¹' S) = ν S := by
  have hm : Measurable (fun (s : St) (i : ℕ × ℕ) => !s i) := by fun_prop
  rw [← Measure.map_apply hm hS, hν]

theorem nu_coord_pos (hν : ν.map (fun s i => !s i) = ν) (k : ℕ × ℕ) (b : Bool) :
    0 < ν {s | s k = b} := by
  have hA : ∀ b' : Bool, MeasurableSet {s : St | s k = b'} := fun b' =>
    (measurableSet_singleton b').preimage (measurable_pi_apply (X := fun _ : ℕ × ℕ => Bool) k)
  have hpre : (fun (s : St) (i : ℕ × ℕ) => !s i) ⁻¹' {s : St | s k = b} = {s | s k = !b} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    cases s k <;> cases b <;> simp
  have he : ν {s : St | s k = !b} = ν {s | s k = b} := by
    rw [← hpre]; exact nu_flip ν hν (hA b)
  apply pos_iff_ne_zero.mpr
  intro h0
  have h1 : ν (Set.univ : Set St) = 0 := by
    refine measure_mono_null ?_ (measure_union_null h0 (he.trans h0))
    intro s _
    cases hs : s k <;> cases b <;> simp [hs]
  simp at h1

theorem nu_inv_pos (hν : ν.map (fun s i => !s i) = ν) {S : Set St} (hS : MeasurableSet S)
    (hinv : ∀ s, (fun i => !s i) ∈ S ↔ s ∈ S) (hpos : 0 < ν S) (k : ℕ × ℕ) (b : Bool) :
    0 < ν (S ∩ {s | s k = b}) := by
  have hA : ∀ b' : Bool, MeasurableSet {s : St | s k = b'} := fun b' =>
    (measurableSet_singleton b').preimage (measurable_pi_apply (X := fun _ : ℕ × ℕ => Bool) k)
  have hpre : (fun (s : St) (i : ℕ × ℕ) => !s i) ⁻¹' (S ∩ {s : St | s k = b}) =
      S ∩ {s | s k = !b} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hinv]
    cases s k <;> cases b <;> simp
  have he : ν (S ∩ {s : St | s k = !b}) = ν (S ∩ {s | s k = b}) := by
    rw [← hpre]; exact nu_flip ν hν (hS.inter (hA b))
  apply pos_iff_ne_zero.mpr
  intro h0
  have h1 : ν S = 0 := by
    refine measure_mono_null ?_ (measure_union_null h0 (he.trans h0))
    intro s hs
    cases hk : s k <;> cases b <;> simp [hk, hs]
  exact absurd h1 hpos.ne'

end Sym

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP

abbrev q4_U1 : Type := WithTop Unit
abbrev q4_U2 : Type := WithTop q4_U1
abbrev q4_U3 : Type := WithTop q4_U2

abbrev q4_P0 : Pattern Unit := catPat Unit
abbrev q4_P1 : Pattern q4_U1 := addSib q4_P0 ()
abbrev q4_P2 : Pattern q4_U2 := addSib q4_P1 ((() : q4_U1))
abbrev q4_qB : q4_U2 := ((⊤ : q4_U1) : q4_U2)
abbrev q4_qC : q4_U2 := (⊤ : q4_U2)
abbrev q4_P3 (q : q4_U2) : Pattern q4_U3 := addSib q4_P2 q

abbrev q4_l0 : q4_U3 := (((() : q4_U1) : q4_U2) : q4_U3)
abbrev q4_l1 : q4_U3 := (((⊤ : q4_U1) : q4_U2) : q4_U3)
abbrev q4_l2 : q4_U3 := ((⊤ : q4_U2) : q4_U3)
abbrev q4_l3 : q4_U3 := ⊤

noncomputable abbrev q4_S3 (q : q4_U2) (s0 : IntNode q4_P0.1 → St) (e1 e2 e3 : St) : IntNode (q4_P3 q).1 → St :=
  asmSt q4_P2 q (asmSt q4_P1 ((() : q4_U1)) (asmSt q4_P0 () s0 e1) e2) e3

section
variable (s0 : IntNode q4_P0.1 → St) (e1 e2 e3 : St) (ρ : ℕ × ℕ)

theorem q4_om2_01 : Om q4_P2.1 (asmSt q4_P1 ((() : q4_U1)) (asmSt q4_P0 () s0 e1) e2) ρ
    (((() : q4_U1) : q4_U2)) (((⊤ : q4_U1) : q4_U2)) ↔ e1 ρ = true := by
  rw [om_old]; simp only [asmSt_gm]; rw [om_p_top]; simp

theorem q4_om2_02 : Om q4_P2.1 (asmSt q4_P1 ((() : q4_U1)) (asmSt q4_P0 () s0 e1) e2) ρ
    (((() : q4_U1) : q4_U2)) ⊤ ↔ e2 ρ = true := by
  rw [om_p_top]; simp

theorem q4_om2_21 : Om q4_P2.1 (asmSt q4_P1 ((() : q4_U1)) (asmSt q4_P0 () s0 e1) e2) ρ
    ⊤ (((⊤ : q4_U1) : q4_U2)) ↔ e1 ρ = true := by
  rw [om_top_left _ _ _ _ (by simp)]; exact q4_om2_01 s0 e1 e2 ρ

theorem q4_B02 : Om (q4_P3 q4_qB).1 (q4_S3 q4_qB s0 e1 e2 e3) ρ q4_l0 q4_l2 ↔ e2 ρ = true := by
  rw [om_old]; simp only [asmSt_gm]; exact q4_om2_02 s0 e1 e2 ρ

theorem q4_B21 : Om (q4_P3 q4_qB).1 (q4_S3 q4_qB s0 e1 e2 e3) ρ q4_l2 q4_l1 ↔ e1 ρ = true := by
  rw [om_old]; simp only [asmSt_gm]; exact q4_om2_21 s0 e1 e2 ρ

theorem q4_B01 : Om (q4_P3 q4_qB).1 (q4_S3 q4_qB s0 e1 e2 e3) ρ q4_l0 q4_l1 ↔ e1 ρ = true := by
  rw [om_old]; simp only [asmSt_gm]; exact q4_om2_01 s0 e1 e2 ρ

theorem q4_B13 : Om (q4_P3 q4_qB).1 (q4_S3 q4_qB s0 e1 e2 e3) ρ q4_l1 q4_l3 ↔ e3 ρ = true := by
  rw [om_p_top]; simp

theorem q4_B03 : Om (q4_P3 q4_qB).1 (q4_S3 q4_qB s0 e1 e2 e3) ρ q4_l0 q4_l3 ↔ e1 ρ = true := by
  rw [om_top_right _ _ _ _ (by simp)]; exact q4_B01 s0 e1 e2 e3 ρ

theorem q4_B23 : Om (q4_P3 q4_qB).1 (q4_S3 q4_qB s0 e1 e2 e3) ρ q4_l2 q4_l3 ↔ e1 ρ = true := by
  rw [om_top_right _ _ _ _ (by simp)]
  rw [om_old]; simp only [asmSt_gm]; exact q4_om2_21 s0 e1 e2 ρ

theorem q4_C10 : Om (q4_P3 q4_qC).1 (q4_S3 q4_qC s0 e1 e2 e3) ρ q4_l1 q4_l0 ↔ e1 ρ = false := by
  rw [om_old]; simp only [asmSt_gm]
  rw [om_swap q4_P2.2 (by simp), q4_om2_01]; simp

theorem q4_C02 : Om (q4_P3 q4_qC).1 (q4_S3 q4_qC s0 e1 e2 e3) ρ q4_l0 q4_l2 ↔ e2 ρ = true := by
  rw [om_old]; simp only [asmSt_gm]; exact q4_om2_02 s0 e1 e2 ρ

theorem q4_C23 : Om (q4_P3 q4_qC).1 (q4_S3 q4_qC s0 e1 e2 e3) ρ q4_l2 q4_l3 ↔ e3 ρ = true := by
  rw [om_p_top]; simp

theorem q4_C03 : Om (q4_P3 q4_qC).1 (q4_S3 q4_qC s0 e1 e2 e3) ρ q4_l0 q4_l3 ↔ e2 ρ = true := by
  rw [om_top_right _ _ _ _ (by simp)]; exact q4_C02 s0 e1 e2 e3 ρ

theorem q4_C13 : Om (q4_P3 q4_qC).1 (q4_S3 q4_qC s0 e1 e2 e3) ρ q4_l1 q4_l3 ↔ e1 ρ = false := by
  rw [om_top_right _ _ _ _ (by simp)]
  rw [om_old]; simp only [asmSt_gm]
  rw [om_swap q4_P2.2 (by simp), q4_om2_21]; simp

end

variable {α : Measure Col} {ν : Measure St} [IsProbabilityMeasure α] [IsProbabilityMeasure ν]

theorem q4_PT0_apply (G0 : Set Col) :
    PT α ν q4_P0 {us | us.1 () ∈ G0} = α G0 := by
  have : {us : (Unit → Col) × (IntNode q4_P0.1 → St) | us.1 () ∈ G0} =
      (Set.univ.pi fun _ : Unit => G0) ×ˢ Set.univ := by
    ext us; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ_pi, Set.mem_univ, and_true]; exact ⟨fun h i => h, fun h => h ()⟩
  rw [this, PT, Measure.prod_prod, Measure.pi_pi]; simp

theorem q4_quartet (HG : HGen α ν) (q : q4_U2) {G0 : Set Col} {G1 G2 G3 : Set (Col × St)}
    (h1 : 0 < (α.prod ν) G1) (h2 : 0 < (α.prod ν) G2) (h3 : 0 < (α.prod ν) G3)
    (himp : ∀ (u0 : Unit → Col) (s0 : IntNode q4_P0.1 → St) (c1 c2 c3 : Col) (e1 e2 e3 : St),
      u0 () ∈ G0 → (c1, e1) ∈ G1 → (c2, e2) ∈ G2 → (c3, e3) ∈ G3 →
      IsTreeRel (psiB (q4_P3 q).1 (asmCol (asmCol (asmCol u0 c1) c2) c3) (q4_S3 q s0 e1 e2 e3)) →
      False) : α G0 = 0 := by
  have hR := HG q4_U3 (q4_P3 q)
  have := ext_contra3 α ν q4_P0 () ((() : q4_U1)) q hR (Bad := fun us => us.1 () ∈ G0) h1 h2 h3
    (fun us ce1 ce2 ce3 hR hb g1 g2 g3 =>
      himp us.1 us.2 ce1.1 ce2.1 ce3.1 ce1.2 ce2.2 ce3.2 hb g1 g2 g3 hR)
  rw [ae_iff] at this
  simp only [not_not] at this
  rw [← q4_PT0_apply (ν := ν) G0]; exact this

theorem q4_prod_pos {A : Set Col} {E : Set St} (hA : 0 < α A) (hE : 0 < ν E) :
    0 < (α.prod ν) (A ×ˢ E) := by
  rw [Measure.prod_prod]; exact ENNReal.mul_pos hA.ne' hE.ne'

theorem q4_ntwo {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool} {u : X → Col}
    {S : IntNode C → St} (hR : IsTreeRel (psiB C u S)) (i j : ℕ) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (o1 : ruleLt C u S i a b) (o2 : ruleLt C u S i b c) (o3 : ruleLt C u S i c d)
    (o4 : ruleLt C u S i b d)
    (p1 : ruleLt C u S j b d) (p2 : ruleLt C u S j d a) (p3 : ruleLt C u S j a c)
    (p4 : ruleLt C u S j d c) : False :=
  no_two_orders hR (ruleLt C u S i) (ruleLt C u S j)
    (fun x y z h => psi_not_between (psiB_iff.1 h) i)
    (fun x y z h => psi_not_between (psiB_iff.1 h) j) hab hac had hbc hbd hcd o1 o2 o3 o4
    p1 p2 p3 p4

theorem q4_ntwo_rev {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool} {u : X → Col}
    {S : IntNode C → St} (hR : IsTreeRel (psiB C u S)) (i j : ℕ) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (o1 : ruleLt C u S i a b) (o2 : ruleLt C u S i b c) (o3 : ruleLt C u S i c d)
    (o4 : ruleLt C u S i b d)
    (p1 : ruleLt C u S j d b) (p2 : ruleLt C u S j a d) (p3 : ruleLt C u S j c a)
    (p4 : ruleLt C u S j c d) : False :=
  no_two_orders hR (ruleLt C u S i) (fun x y => ruleLt C u S j y x)
    (fun x y z h => psi_not_between (psiB_iff.1 h) i)
    (fun x y z h hb => psi_not_between (psiB_iff.1 h) j (by unfold Between at hb ⊢; tauto))
    hab hac had hbc hbd hcd o1 o2 o3 o4 p1 p2 p3 p4

theorem q4_measurableSet_slices {S : Set (ℝ × ℕ)} (h : ∀ n, MeasurableSet {x : ℝ | (x, n) ∈ S}) :
    MeasurableSet S := by
  have : S = ⋃ n : ℕ, {x : ℝ | (x, n) ∈ S} ×ˢ {n} := by
    ext ⟨x, n⟩; simp
  rw [this]
  exact MeasurableSet.iUnion fun n => (h n).prod (measurableSet_singleton n)

theorem q4_ms_lt (t : ℝ × ℕ) : MeasurableSet {q : ℝ × ℕ | toLex q < toLex t} := by
  apply q4_measurableSet_slices; intro n
  have : {x : ℝ | (x, n) ∈ {q : ℝ × ℕ | toLex q < toLex t}} =
      {x | x < t.1} ∪ ({x | x = t.1} ∩ {_x | n < t.2}) := by
    ext x; simp [Prod.Lex.toLex_lt_toLex]
  rw [this]
  exact measurableSet_Iio.union ((measurableSet_singleton _).inter (MeasurableSet.const _))

theorem q4_ms_le (t : ℝ × ℕ) : MeasurableSet {q : ℝ × ℕ | toLex t ≤ toLex q} := by
  have : {q : ℝ × ℕ | toLex t ≤ toLex q} = {q | toLex q < toLex t}ᶜ := by
    ext q; simp
  rw [this]; exact (q4_ms_lt t).compl

theorem q4_tieOm {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool} {u : X → Col}
    {S : IntNode C → St} {i : ℕ} {a : ℝ × ℕ} {x y : X} (hx : u x i = a) (hy : u y i = a)
    (h : Om C S (i, a.2) x y) : ruleLt C u S i x y :=
  Or.inr ⟨hx.trans hy.symm, by rw [hx]; exact h⟩

theorem q4_lexOf {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool} {u : X → Col}
    {S : IntNode C → St} {j : ℕ} {b b' : ℝ × ℕ} {x y : X} (hx : u x j = b) (hy : u y j = b')
    (h : toLex b < toLex b') : ruleLt C u S j x y :=
  Or.inl (by rw [hx, hy]; exact h)

theorem T1 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (t : AtomV α) (j : ℕ) :
    ∃ V : Finset (ℝ × ℕ), V.card ≤ 3 ∧ α (ASet t.1.1 t.1.2 \ {c | c j ∈ V}) = 0 := by
  have hmj : Measurable (fun c : Col => c j) := measurable_pi_apply j
  have hμ : ∀ I : Set (ℝ × ℕ), MeasurableSet I →
      ((α.restrict (ASet t.1.1 t.1.2)).map (fun c : Col => c j)) I =
        α ({c | c j ∈ I} ∩ ASet t.1.1 t.1.2) := by
    intro I hI; rw [Measure.map_apply hmj hI, Measure.restrict_apply (hmj hI)]; rfl
  rcases four_pieces ((α.restrict (ASet t.1.1 t.1.2)).map (fun c : Col => c j)) with
    ⟨V, hV, h0⟩ | ⟨t1, t2, t3, h12, h23, q1, q2, q3, q4⟩
  · refine ⟨V, hV, ?_⟩
    rw [hμ _ V.finite_toSet.measurableSet.compl] at h0
    convert h0 using 2
    ext c; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      Finset.mem_coe]; tauto
  exfalso
  rw [hμ _ (q4_ms_lt _)] at q1
  rw [hμ {q | toLex t1 ≤ toLex q ∧ toLex q < toLex t2} ((q4_ms_le _).inter (q4_ms_lt _))] at q2
  rw [hμ {q | toLex t2 ≤ toLex q ∧ toLex q < toLex t3} ((q4_ms_le _).inter (q4_ms_lt _))] at q3
  rw [hμ _ (q4_ms_le _)] at q4
  have hE : 0 < ν {s : St | s (t.1.1, t.1.2.2) = true} := nu_coord_pos ν hν _ true
  have := q4_quartet HG q4_qB (G0 := {c | c j ∈ {q | toLex t2 ≤ toLex q ∧ toLex q < toLex t3}} ∩
      ASet t.1.1 t.1.2) (q4_prod_pos q4 hE) (q4_prod_pos q1 hE) (q4_prod_pos q2 hE)
    (fun u0 s0 c1 c2 c3 e1 e2 e3 g0 g1 g2 g3 hR => by
      obtain ⟨hj0, hA0⟩ := g0
      obtain ⟨⟨hj1, hA1⟩, he1⟩ := g1
      obtain ⟨⟨hj2, hA2⟩, he2⟩ := g2
      obtain ⟨⟨hj3, hA3⟩, he3⟩ := g3
      simp only [Set.mem_ofPred_eq] at hj0 hj1 hj2 hj3 he1 he2 he3
      exact q4_ntwo hR t.1.1 j (a := q4_l0) (b := q4_l2) (c := q4_l1) (d := q4_l3)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (q4_tieOm hA0 hA2 ((q4_B02 s0 e1 e2 e3 _).2 he2))
        (q4_tieOm hA2 hA1 ((q4_B21 s0 e1 e2 e3 _).2 he1))
        (q4_tieOm hA1 hA3 ((q4_B13 s0 e1 e2 e3 _).2 he3))
        (q4_tieOm hA2 hA3 ((q4_B23 s0 e1 e2 e3 _).2 he1))
        (Or.inl (lt_of_lt_of_le hj2 hj3.1))
        (Or.inl (lt_of_lt_of_le hj3.2 hj0.1))
        (Or.inl (lt_of_lt_of_le hj0.2 hj1))
        (Or.inl (lt_of_lt_of_le (hj3.2.trans h23) hj1)))
  rw [this] at q3; exact lt_irrefl _ q3

theorem T2 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {t : AtomV α} {j : ℕ}
    {b0 b1 : ℝ × ℕ} (h : IsSplit α t j b0 b1) : ν {s | s (j, b0.2) = s (j, b1.2)} = 0 := by
  by_contra hne
  have hS : MeasurableSet {s : St | s (j, b0.2) = s (j, b1.2)} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  have hpos := nu_inv_pos ν hν hS (fun s => by simp) (pos_iff_ne_zero.2 hne) (t.1.1, t.1.2.2) true
  have hE : 0 < ν {s : St | s (t.1.1, t.1.2.2) = true} := nu_coord_pos ν hν _ true
  have key : ∀ b : Bool, ν {s : St | s (t.1.1, t.1.2.2) = true ∧ s (j, b0.2) = b ∧
      s (j, b1.2) = b} = 0 := by
    intro b
    by_contra hb
    have hb' := pos_iff_ne_zero.2 hb
    cases b
    · 
      have := q4_quartet HG q4_qB (G0 := ASet t.1.1 t.1.2 ∩ ASet j b0) (q4_prod_pos h.2.1 hb') (q4_prod_pos h.2.2 hE) (q4_prod_pos h.2.2 hE)
        (fun u0 s0 c1 c2 c3 e1 e2 e3 g0 g1 g2 g3 hR => by
          obtain ⟨hA0, hB0⟩ := g0
          obtain ⟨⟨hA1, hB1⟩, he1, he1a, he1b⟩ := g1
          obtain ⟨⟨hA2, hB2⟩, he2⟩ := g2
          obtain ⟨⟨hA3, hB3⟩, he3⟩ := g3
          simp only [Set.mem_ofPred_eq] at he2 he3
          exact q4_ntwo_rev hR t.1.1 j (a := q4_l0) (b := q4_l2) (c := q4_l1) (d := q4_l3)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (q4_tieOm hA0 hA2 ((q4_B02 s0 e1 e2 e3 _).2 he2))
            (q4_tieOm hA2 hA1 ((q4_B21 s0 e1 e2 e3 _).2 he1))
            (q4_tieOm hA1 hA3 ((q4_B13 s0 e1 e2 e3 _).2 he3))
            (q4_tieOm hA2 hA3 ((q4_B23 s0 e1 e2 e3 _).2 he1))
            (q4_tieOm hB3 hB2 ((om_swap (q4_P3 q4_qB).2 (by simp)).2
              (by rw [q4_B23]; simpa using he1b)))
            (q4_lexOf hB0 hB3 h.1)
            (q4_tieOm hB1 hB0 ((om_swap (q4_P3 q4_qB).2 (by simp)).2
              (by rw [q4_B01]; simpa using he1a)))
            (q4_lexOf hB1 hB3 h.1))
      exact (pos_iff_ne_zero.1 h.2.1) this
    · 
      have := q4_quartet HG q4_qB (G0 := ASet t.1.1 t.1.2 ∩ ASet j b1) (q4_prod_pos h.2.2 hb') (q4_prod_pos h.2.1 hE) (q4_prod_pos h.2.1 hE)
        (fun u0 s0 c1 c2 c3 e1 e2 e3 g0 g1 g2 g3 hR => by
          obtain ⟨hA0, hB0⟩ := g0
          obtain ⟨⟨hA1, hB1⟩, he1, he1a, he1b⟩ := g1
          obtain ⟨⟨hA2, hB2⟩, he2⟩ := g2
          obtain ⟨⟨hA3, hB3⟩, he3⟩ := g3
          simp only [Set.mem_ofPred_eq] at he2 he3
          exact q4_ntwo hR t.1.1 j (a := q4_l0) (b := q4_l2) (c := q4_l1) (d := q4_l3)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (q4_tieOm hA0 hA2 ((q4_B02 s0 e1 e2 e3 _).2 he2))
            (q4_tieOm hA2 hA1 ((q4_B21 s0 e1 e2 e3 _).2 he1))
            (q4_tieOm hA1 hA3 ((q4_B13 s0 e1 e2 e3 _).2 he3))
            (q4_tieOm hA2 hA3 ((q4_B23 s0 e1 e2 e3 _).2 he1))
            (q4_tieOm hB2 hB3 ((q4_B23 s0 e1 e2 e3 _).2 he1a))
            (q4_lexOf hB3 hB0 h.1)
            (q4_tieOm hB0 hB1 ((q4_B01 s0 e1 e2 e3 _).2 he1b))
            (q4_lexOf hB3 hB1 h.1))
      exact (pos_iff_ne_zero.1 h.2.2) this
  have hle : ν ({s : St | s (j, b0.2) = s (j, b1.2)} ∩ {s | s (t.1.1, t.1.2.2) = true}) ≤
      ν {s : St | s (t.1.1, t.1.2.2) = true ∧ s (j, b0.2) = true ∧ s (j, b1.2) = true} +
      ν {s : St | s (t.1.1, t.1.2.2) = true ∧ s (j, b0.2) = false ∧ s (j, b1.2) = false} := by
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    rintro s ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq, h2, h1, true_and]
    cases s (j, b1.2) <;> simp
  rw [key true, key false, add_zero] at hle
  exact (pos_iff_ne_zero.1 hpos) (le_antisymm hle bot_le)

theorem T3 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {t : AtomV α} {j : ℕ}
    {b0 b1 : ℝ × ℕ} (h : IsSplit α t j b0 b1) :
    ν {s | s (t.1.1, t.1.2.2) ≠ s (j, b0.2)} = 0 ∨ ν {s | s (t.1.1, t.1.2.2) = s (j, b0.2)} = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hn1, hn2⟩ := hne
  have hS2 : MeasurableSet {s : St | s (t.1.1, t.1.2.2) = s (j, b0.2)} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  have hp1 := nu_inv_pos ν hν hS2.compl (fun s => by simp) (pos_iff_ne_zero.2 hn1) (j, b0.2) true
  have hp2 := nu_inv_pos ν hν hS2 (fun s => by simp) (pos_iff_ne_zero.2 hn2) (j, b0.2) true
  have hE : 0 < ν {s : St | s (t.1.1, t.1.2.2) = true} := nu_coord_pos ν hν _ true
  have := q4_quartet HG q4_qC (G0 := ASet t.1.1 t.1.2 ∩ ASet j b0) (q4_prod_pos h.2.1 hp1) (q4_prod_pos h.2.2 hp2) (q4_prod_pos h.2.1 hE)
    (fun u0 s0 c1 c2 c3 e1 e2 e3 g0 g1 g2 g3 hR => by
      obtain ⟨hA0, hB0⟩ := g0
      obtain ⟨⟨hA1, hB1⟩, he1, he1a⟩ := g1
      obtain ⟨⟨hA2, hB2⟩, he2, he2a⟩ := g2
      obtain ⟨⟨hA3, hB3⟩, he3⟩ := g3
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at he1 he1a he2 he2a he3
      rw [he1a] at he1
      rw [he2a] at he2
      have he1' : e1 (t.1.1, t.1.2.2) = false := by simpa using he1
      exact q4_ntwo hR t.1.1 j (a := q4_l1) (b := q4_l0) (c := q4_l2) (d := q4_l3)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (q4_tieOm hA1 hA0 ((q4_C10 s0 e1 e2 e3 _).2 he1'))
        (q4_tieOm hA0 hA2 ((q4_C02 s0 e1 e2 e3 _).2 he2))
        (q4_tieOm hA2 hA3 ((q4_C23 s0 e1 e2 e3 _).2 he3))
        (q4_tieOm hA0 hA3 ((q4_C03 s0 e1 e2 e3 _).2 he2))
        (q4_tieOm hB0 hB3 ((q4_C03 s0 e1 e2 e3 _).2 he2a))
        (q4_tieOm hB3 hB1 ((om_swap (q4_P3 q4_qC).2 (by simp)).2 (by rw [q4_C13]; simp [he1a])))
        (q4_lexOf hB1 hB2 h.1)
        (q4_lexOf hB3 hB2 h.1))
  exact (pos_iff_ne_zero.1 h.2.1) this

theorem q4_pair_zero (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {t : AtomV α} {j : ℕ}
    {b b' : ℝ × ℕ} (hne : b ≠ b') (hb : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b))
    (hb' : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b')) : ν {s | s (j, b.2) = s (j, b'.2)} = 0 := by
  rcases lt_or_gt_of_ne (toLex.injective.ne hne) with hlt | hgt
  · exact T2 hν HG ⟨hlt, hb, hb'⟩
  · have := T2 hν HG ⟨hgt, hb', hb⟩
    rw [← this]; congr 1; ext s; exact eq_comm

theorem q4_three_false (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {t : AtomV α} {j : ℕ}
    {b0 b1 b2 : ℝ × ℕ} (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h12 : b1 ≠ b2)
    (p0 : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b0)) (p1 : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b1))
    (p2 : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b2)) : False := by
  have z01 := q4_pair_zero hν HG h01 p0 p1
  have z02 := q4_pair_zero hν HG h02 p0 p2
  have z12 := q4_pair_zero hν HG h12 p1 p2
  have hle : ν Set.univ ≤ 0 := by
    calc ν Set.univ ≤ ν ({s : St | s (j, b0.2) = s (j, b1.2)} ∪ {s | s (j, b0.2) = s (j, b2.2)} ∪
          {s | s (j, b1.2) = s (j, b2.2)}) := by
          apply measure_mono
          intro s _
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          cases s (j, b0.2) <;> cases s (j, b1.2) <;> cases s (j, b2.2) <;> simp
      _ ≤ 0 := by
          refine le_trans (measure_union_le _ _) ?_
          rw [z12, add_zero]
          refine le_trans (measure_union_le _ _) ?_
          rw [z01, z02, add_zero]
  rw [measure_univ] at hle
  exact absurd hle (by simp)

theorem q4_cover {t : AtomV α} {j : ℕ} {V : Finset (ℝ × ℕ)}
    (hV : α (ASet t.1.1 t.1.2 \ {c | c j ∈ V}) = 0) (W : Set (ℝ × ℕ))
    (hz : ∀ v ∈ V, v ∉ W → α (ASet t.1.1 t.1.2 ∩ ASet j v) = 0) :
    α (ASet t.1.1 t.1.2 \ {c | c j ∈ W}) = 0 := by
  apply measure_mono_null (t := (ASet t.1.1 t.1.2 \ {c | c j ∈ V}) ∪
    ⋃ v ∈ ({v | v ∈ V ∧ v ∉ W} : Set (ℝ × ℕ)), ASet t.1.1 t.1.2 ∩ ASet j v)
  · rintro c ⟨hcA, hcW⟩
    by_cases hcV : c j ∈ V
    · right
      simp only [Set.mem_iUnion]
      exact ⟨c j, ⟨hcV, hcW⟩, hcA, rfl⟩
    · exact Or.inl ⟨hcA, hcV⟩
  · refine measure_union_null hV ?_
    refine (measure_biUnion_null_iff
      (V.finite_toSet.subset (fun v hv => hv.1)).countable).2 ?_
    rintro v ⟨hv, hvW⟩
    exact hz v hv hvW

theorem T12_split (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {t : AtomV α} {j : ℕ}
    {b0 b1 : ℝ × ℕ} (h : IsSplit α t j b0 b1) :
    α (ASet t.1.1 t.1.2 \ (ASet j b0 ∪ ASet j b1)) = 0 := by
  obtain ⟨V, -, hV⟩ := T1 hν HG t j
  have h01 : b0 ≠ b1 := fun e => lt_irrefl _ (e ▸ h.1)
  have := q4_cover hV {b0, b1} (fun v hv hvW => by
    by_contra hpos
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvW
    exact q4_three_false hν HG h01 (Ne.symm hvW.1) (Ne.symm hvW.2) h.2.1 h.2.2
      (pos_iff_ne_zero.2 hpos))
  rw [← this]; congr 1

theorem T12_nosplit (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (t : AtomV α) (j : ℕ)
    (hns : ∀ b0 b1, ¬ IsSplit α t j b0 b1) : ∃ b, α (ASet t.1.1 t.1.2 \ ASet j b) = 0 := by
  obtain ⟨V, -, hV⟩ := T1 hν HG t j
  by_cases hex : ∃ b ∈ V, 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b)
  · obtain ⟨b, -, hb⟩ := hex
    refine ⟨b, ?_⟩
    have := q4_cover hV {b} (fun v hv hvW => by
      by_contra hpos
      have hvb : v ≠ b := hvW
      rcases lt_or_gt_of_ne (toLex.injective.ne hvb) with hlt | hgt
      · exact hns v b ⟨hlt, pos_iff_ne_zero.2 hpos, hb⟩
      · exact hns b v ⟨hgt, hb, pos_iff_ne_zero.2 hpos⟩)
    rw [← this]; congr 1
  · push Not at hex
    refine ⟨t.1.2, ?_⟩
    have := q4_cover hV {t.1.2} (fun v hv _ => le_antisymm (hex v hv) bot_le)
    rw [← this]; congr 1

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP

def Cat (α : Measure Col) (ν : Measure St) (U : Set Col) (ρ : ℕ × ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y), ∀ᵐ us ∂PT α ν T,
    ∀ x y z : Y, x ≠ y → x ≠ z → y ≠ z → us.1 x ∈ U → us.1 y ∈ U → us.1 z ∈ U →
      Om T.1 us.2 ρ x y → Om T.1 us.2 ρ x z → psiRel T.1 us.1 us.2 x y z

variable {α : Measure Col} {ν : Measure St} [IsProbabilityMeasure α] [IsProbabilityMeasure ν]

section CkHelpers
variable {Y : Type} [Fintype Y] [LinearOrder Y]

def ck_CP (U : Set Col) (ρ : ℕ × ℕ) (T : Pattern Y) (us : (Y → Col) × (IntNode T.1 → St)) :
    Prop :=
  ∀ x y z : Y, x ≠ y → x ≠ z → y ≠ z → us.1 x ∈ U → us.1 y ∈ U → us.1 z ∈ U →
    Om T.1 us.2 ρ x y → Om T.1 us.2 ρ x z → psiRel T.1 us.1 us.2 x y z

theorem ck_ae_fst (T : Pattern Y) {P : Col → Prop} (h : ∀ᵐ c ∂α, P c) :
    ∀ᵐ us ∂PT α ν T, ∀ y, P (us.1 y) := by
  unfold PT
  exact Measure.quasiMeasurePreserving_fst.ae (ae_pi_one α h)

theorem ck_ae_snd (T : Pattern Y) {P : St → Prop} (h : ∀ᵐ s ∂ν, P s) :
    ∀ᵐ us ∂PT α ν T, ∀ w, P (us.2 w) := by
  have h2 : ∀ᵐ S ∂Measure.pi (fun _ : IntNode T.1 => ν), ∀ w, P (S w) := by
    rw [ae_all_iff]
    intro w
    exact ae_iff.2 (Measure.pi_eval_preimage_null (fun _ => ν) (ae_iff.1 h))
  unfold PT
  exact Measure.quasiMeasurePreserving_snd.ae h2

theorem ck_om_congr {C : Y → Y → Y → Bool} {s : IntNode C → St} {ρ1 ρ2 : ℕ × ℕ}
    (h : ∀ w, s w ρ1 = s w ρ2) (x y : Y) : Om C s ρ1 x y ↔ Om C s ρ2 x y := by
  unfold Om; simp only [h]

theorem ck_om_neg {C : Y → Y → Y → Bool} (hC : IsTreeRel C) {s : IntNode C → St}
    {ρ1 ρ2 : ℕ × ℕ} (h : ∀ w, s w ρ1 = !s w ρ2) {x y : Y} (hxy : x ≠ y) :
    Om C s ρ1 x y ↔ Om C s ρ2 y x := by
  rw [om_swap hC hxy]
  unfold Om CatBefore
  simp only [h]
  constructor
  · rintro ⟨h0, h1⟩ ⟨h0', h2⟩
    revert h1 h2
    generalize s ⟨clusterOf C x y, x, y, h0, rfl⟩ ρ2 = b
    cases b <;> simp
  · intro hn
    refine ⟨hxy, ?_⟩
    have : ¬ (OnMinSide C x y ↔ s ⟨clusterOf C x y, x, y, hxy, rfl⟩ ρ2 = true) :=
      fun hh => hn ⟨hxy, hh⟩
    revert this
    generalize s ⟨clusterOf C x y, x, y, hxy, rfl⟩ ρ2 = b
    cases b <;> simp

theorem ck_agree (T : Pattern Y) (us : (Y → Col) × (IntNode T.1 → St))
    (hR : IsTreeRel (psiB T.1 us.1 us.2)) {V : Set Col} {ρ' : ℕ × ℕ} (PV : ck_CP V ρ' T us)
    {x y z : Y} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : us.1 x ∈ V) (hy : us.1 y ∈ V)
    (hz : us.1 z ∈ V) (hpsi : psiRel T.1 us.1 us.2 x y z) :
    Om T.1 us.2 ρ' x y ∧ Om T.1 us.2 ρ' x z := by
  have key : ∀ y z : Y, x ≠ y → x ≠ z → y ≠ z → us.1 y ∈ V → us.1 z ∈ V →
      psiB T.1 us.1 us.2 x y z = true → Om T.1 us.2 ρ' x y := by
    intro y z hxy hxz hyz hy hz hb
    by_contra hn
    have h1 : Om T.1 us.2 ρ' y x := (om_swap T.2 hxy).2 hn
    rcases om_total T.2 hyz with h2 | h2
    · have hp := PV y x z (Ne.symm hxy) hyz hxz hy hx hz h1 h2
      have := tl_ex12 hR hb
      rw [psiB_iff.2 hp] at this
      exact absurd this (by simp)
    · have h3 : Om T.1 us.2 ρ' z x := om_trans T.2 h2 h1
      have hp := PV z y x (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hz hy hx h2 h3
      have := tl_ex13 hR hb
      rw [psiB_iff.2 (psi_symm.1 hp)] at this
      exact absurd this (by simp)
  have hb : psiB T.1 us.1 us.2 x y z = true := psiB_iff.2 hpsi
  refine ⟨key y z hxy hxz hyz hy hz hb, key z y hxz hxy (Ne.symm hyz) hz hy ?_⟩
  rw [← tl_symm hR]; exact hb

end CkHelpers

def ck_good (i j : ℕ) (a b0 b1 : ℝ × ℕ) (e : Bool) {Y : Type} [Fintype Y] [LinearOrder Y]
    (T : Pattern Y) (us : (Y → Col) × (IntNode T.1 → St)) : Prop :=
  IsTreeRel (psiB T.1 us.1 us.2) ∧ (∀ w, us.2 w (j, b1.2) = !us.2 w (j, b0.2)) ∧
    (∀ w, us.2 w (i, a.2) = xor e (us.2 w (j, b0.2))) ∧
    ∀ y, us.1 y i = a → (us.1 y j = b0 ∨ us.1 y j = b1)

theorem ck_good_ae (HG : HGen α ν) {i j : ℕ} {a b0 b1 : ℝ × ℕ} {e : Bool}
    (h2 : ν {s | s (j, b0.2) = s (j, b1.2)} = 0)
    (h3 : ∀ᵐ s ∂ν, s (i, a.2) = xor e (s (j, b0.2)))
    (h12 : α (ASet i a \ (ASet j b0 ∪ ASet j b1)) = 0)
    {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) :
    ∀ᵐ us ∂PT α ν T, ck_good i j a b0 b1 e T us := by
  have e2 : ∀ᵐ s ∂ν, s (j, b1.2) = !s (j, b0.2) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with s hs
    have : s (j, b0.2) ≠ s (j, b1.2) := hs
    cases hb0 : s (j, b0.2) <;> cases hb1 : s (j, b1.2) <;> simp_all
  have e12 : ∀ᵐ c ∂α, c i = a → (c j = b0 ∨ c j = b1) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h12] with c hc h
    by_contra hn; exact hc (Set.mem_sdiff_of_mem h hn)
  filter_upwards [HG Y T, ck_ae_snd T e2, ck_ae_snd T h3, ck_ae_fst T e12] with us g1 g2 g3 g4
  exact ⟨g1, g2, g3, g4⟩

theorem ck_sub {i j : ℕ} {a b0 b1 : ℝ × ℕ} {e : Bool} (hb : toLex b0 < toLex b1)
    {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {us : (Y → Col) × (IntNode T.1 → St)}
    (hg : ck_good i j a b0 b1 e T us) {x y z : Y} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : us.1 x i = a) (hy : us.1 y i = a) (hz : us.1 z i = a)
    (oxy : Om T.1 us.2 (j, b0.2) x y) (oyz : Om T.1 us.2 (j, b0.2) y z)
    (hcl : us.1 x j ≠ us.1 y j) : psiRel T.1 us.1 us.2 x y z := by
  obtain ⟨hR, g2, g3, g4⟩ := hg
  have oxz := om_trans T.2 oxy oyz
  have hb01 : b0 ≠ b1 := by rintro rfl; exact lt_irrefl _ hb
  have ni : ¬ psiRel T.1 us.1 us.2 y x z := by
    intro hp
    apply psi_not_between hp i
    have t1 : ∀ p q : Y, us.1 p i = a → us.1 q i = a →
        (ruleLt T.1 us.1 us.2 i p q ↔ Om T.1 us.2 (i, a.2) p q) := by
      intro p q hp hq
      rw [ruleLt_tie (by rw [hp, hq]), hp]
    unfold Between
    rw [t1 x y hx hy, t1 y z hy hz, t1 z y hz hy, t1 y x hy hx]
    cases e
    · have g3' : ∀ w, us.2 w (i, a.2) = us.2 w (j, b0.2) := fun w => by simpa using g3 w
      left; exact ⟨(ck_om_congr g3' x y).2 oxy, (ck_om_congr g3' y z).2 oyz⟩
    · have g3' : ∀ w, us.2 w (i, a.2) = !us.2 w (j, b0.2) := fun w => by simpa using g3 w
      right
      exact ⟨(ck_om_neg T.2 g3' (Ne.symm hyz)).2 oyz, (ck_om_neg T.2 g3' (Ne.symm hxy)).2 oxy⟩
  have nj : ¬ psiRel T.1 us.1 us.2 z x y := by
    intro hp
    apply psi_not_between hp j
    have lex : ∀ p q : Y, us.1 p j = b0 → us.1 q j = b1 → ruleLt T.1 us.1 us.2 j p q := by
      intro p q hp hq
      rw [ruleLt_lex (by rw [hp, hq]; exact hb01), hp, hq]; exact hb
    have tie0 : ∀ p q : Y, us.1 p j = b0 → us.1 q j = b0 → Om T.1 us.2 (j, b0.2) p q →
        ruleLt T.1 us.1 us.2 j p q := by
      intro p q hp hq o
      rw [ruleLt_tie (by rw [hp, hq]), hp]; exact o
    have tie1 : ∀ p q : Y, us.1 p j = b1 → us.1 q j = b1 → Om T.1 us.2 (j, b0.2) q p →
        ruleLt T.1 us.1 us.2 j p q := by
      intro p q hp hq o
      rw [ruleLt_tie (by rw [hp, hq]), hp]
      exact (ck_om_neg T.2 g2 (om_ne o).symm).2 o
    unfold Between
    rcases g4 x hx with cx | cx <;> rcases g4 y hy with cy | cy
    · exact absurd (cx.trans cy.symm) hcl
    · rcases g4 z hz with cz | cz
      · left; exact ⟨tie0 x z cx cz oxz, lex z y cz cy⟩
      · left; exact ⟨lex x z cx cz, tie1 z y cz cy oyz⟩
    · rcases g4 z hz with cz | cz
      · right; exact ⟨tie0 y z cy cz oyz, lex z x cz cx⟩
      · right; exact ⟨lex y z cy cz, tie1 z x cz cx oxz⟩
    · exact absurd (cx.trans cy.symm) hcl
  rcases tl_out hR ⟨hxy, hxz, hyz⟩ with r | r | r
  · exact psiB_iff.1 r
  · exact absurd (psiB_iff.1 r) ni
  · exact absurd (psiB_iff.1 r) nj

theorem ck_same (hν : ν.map (fun s i => !s i) = ν) {i j : ℕ} {a b0 b1 : ℝ × ℕ} {e : Bool}
    (hb : toLex b0 < toLex b1)
    (hgood : ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y),
      ∀ᵐ us ∂PT α ν T, ck_good i j a b0 b1 e T us)
    {c c' : ℝ × ℕ} (hcc : c ≠ c') (hpos : 0 < α (ASet i a ∩ ASet j c'))
    {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {x y z : Y} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ᵐ us ∂PT α ν T, ¬ (us.1 x i = a ∧ us.1 y i = a ∧ us.1 z i = a ∧
      Om T.1 us.2 (j, b0.2) x y ∧ Om T.1 us.2 (j, b0.2) y z ∧ us.1 x j = c ∧
      ¬ psiRel T.1 us.1 us.2 x y z) := by
  refine ext_contra1 α ν T y (hgood _ (addSib T y))
    (G1 := (ASet i a ∩ ASet j c') ×ˢ {s : St | s (j, b0.2) = false}) ?_ ?_
  · rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos.ne' (nu_coord_pos ν hν _ false).ne'
  intro us ce1 hg hbad hc1
  rw [Set.mem_prod] at hc1
  obtain ⟨hx, hy, hz, oxy, oyz, hcx, hn⟩ := hbad
  have hca : ce1.1 i = a := hc1.1.1
  have hcb : ce1.1 j = c' := hc1.1.2
  have hcs : ce1.2 (j, b0.2) = false := hc1.2
  generalize hw : asm T y us ce1 = w at hg
  have oxw : Om (addSib T y).1 w.2 (j, b0.2) (x : WithTop Y) ⊤ := by
    rw [← hw, om_top_right _ _ _ _ hxy, om_old]
    simp only [asm, asmSt_gm]; exact oxy
  have owy : Om (addSib T y).1 w.2 (j, b0.2) ⊤ (y : WithTop Y) := by
    rw [← hw, om_top_p]
    simp only [asm, asmSt_fresh]; exact hcs
  have owz : Om (addSib T y).1 w.2 (j, b0.2) ⊤ (z : WithTop Y) := by
    rw [← hw, om_top_left _ _ _ _ (Ne.symm hyz), om_old]
    simp only [asm, asmSt_gm]; exact oyz
  have cx : w.1 (x : WithTop Y) i = a := by rw [← hw]; exact hx
  have cy : w.1 (y : WithTop Y) i = a := by rw [← hw]; exact hy
  have cz : w.1 (z : WithTop Y) i = a := by rw [← hw]; exact hz
  have cw : w.1 ⊤ i = a := by rw [← hw]; exact hca
  have hcl : w.1 (x : WithTop Y) j ≠ w.1 ⊤ j := by
    rw [← hw]
    show us.1 x j ≠ ce1.1 j
    rw [hcx, hcb]; exact hcc
  have r1 := ck_sub hb (addSib T y) hg (by simp) (by simpa using hxy) (by simp) cx cw cy oxw owy
    hcl
  have r2 := ck_sub hb (addSib T y) hg (by simp) (by simpa using hxz) (by simp) cx cw cz oxw owz
    hcl
  have fin := two_out hg.1 (psiB_iff.2 r1) (psiB_iff.2 r2) (by simpa using hyz)
  have fin' := psiB_iff.1 fin
  rw [← hw, psi_old] at fin'
  simp only [asm, asmCol_coe, asmSt_gm] at fin'
  exact hn fin'

theorem T4 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {t : AtomV α} {j : ℕ}
    {b0 b1 : ℝ × ℕ} (h : IsSplit α t j b0 b1) : Cat α ν (ASet t.1.1 t.1.2) (j, b0.2) := by
  have hb : toLex b0 < toLex b1 := h.1
  have hp0 : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b0) := h.2.1
  have hp1 : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b1) := h.2.2
  have hb01 : b0 ≠ b1 := by rintro rfl; exact lt_irrefl _ hb
  obtain ⟨e, he⟩ : ∃ e : Bool, ∀ᵐ s ∂ν, s (t.1.1, t.1.2.2) = xor e (s (j, b0.2)) := by
    rcases T3 hν HG h with h3 | h3
    · refine ⟨false, ?_⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with s hs
      simpa using hs
    · refine ⟨true, ?_⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with s hs
      have : s (t.1.1, t.1.2.2) ≠ s (j, b0.2) := hs
      cases hb0 : s (j, b0.2) <;> simp_all
  have hgood : ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y),
      ∀ᵐ us ∂PT α ν T, ck_good t.1.1 j t.1.2 b0 b1 e T us :=
    fun Y _ _ T => ck_good_ae HG (T2 hν HG h) he (T12_split hν HG h) T
  intro Y _ _ T
  have key : ∀ x y z : Y, ∀ᵐ us ∂PT α ν T, x ≠ y → x ≠ z → y ≠ z →
      ¬ (us.1 x t.1.1 = t.1.2 ∧ us.1 y t.1.1 = t.1.2 ∧ us.1 z t.1.1 = t.1.2 ∧
        Om T.1 us.2 (j, b0.2) x y ∧ Om T.1 us.2 (j, b0.2) y z ∧ us.1 x j = b0 ∧
        ¬ psiRel T.1 us.1 us.2 x y z) ∧
      ¬ (us.1 x t.1.1 = t.1.2 ∧ us.1 y t.1.1 = t.1.2 ∧ us.1 z t.1.1 = t.1.2 ∧
        Om T.1 us.2 (j, b0.2) x y ∧ Om T.1 us.2 (j, b0.2) y z ∧ us.1 x j = b1 ∧
        ¬ psiRel T.1 us.1 us.2 x y z) := by
    intro x y z
    by_cases hd : x ≠ y ∧ x ≠ z ∧ y ≠ z
    · filter_upwards [ck_same hν hb hgood hb01 hp1 T hd.1 hd.2.1 hd.2.2,
        ck_same hν hb hgood hb01.symm hp0 T hd.1 hd.2.1 hd.2.2] with us k1 k2 _ _ _
      exact ⟨k1, k2⟩
    · exact Filter.Eventually.of_forall fun us h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd
  have key' := ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun z => key x y z
  filter_upwards [key', hgood Y T] with us k g
  have main : ∀ x y z : Y, x ≠ y → x ≠ z → y ≠ z → us.1 x t.1.1 = t.1.2 →
      us.1 y t.1.1 = t.1.2 → us.1 z t.1.1 = t.1.2 → Om T.1 us.2 (j, b0.2) x y →
      Om T.1 us.2 (j, b0.2) y z → psiRel T.1 us.1 us.2 x y z := by
    intro x y z hxy hxz hyz hx hy hz oxy oyz
    by_cases hcl : us.1 x j = us.1 y j
    · rcases g.2.2.2 x hx with cx | cx
      · by_contra hn; exact (k x y z hxy hxz hyz).1 ⟨hx, hy, hz, oxy, oyz, cx, hn⟩
      · by_contra hn; exact (k x y z hxy hxz hyz).2 ⟨hx, hy, hz, oxy, oyz, cx, hn⟩
    · exact ck_sub hb T g hxy hxz hyz hx hy hz oxy oyz hcl
  intro x y z hxy hxz hyz hx hy hz oxy oxz
  rcases om_total T.2 hyz with o | o
  · exact main x y z hxy hxz hyz hx hy hz oxy o
  · exact psi_symm.1 (main x z y hxz hxy (Ne.symm hyz) hx hz hy oxz o)

theorem cat_congr {U : Set Col} {ρ ρ' : ℕ × ℕ} (h : Cat α ν U ρ)
    (h' : ν {s | s ρ ≠ s ρ'} = 0) : Cat α ν U ρ' := by
  intro Y _ _ T
  have hs : ∀ᵐ s ∂ν, s ρ = s ρ' := ae_iff.2 h'
  filter_upwards [h Y T, ck_ae_snd T hs] with us h1 h2
  intro x y z hxy hxz hyz hx hy hz o1 o2
  exact h1 x y z hxy hxz hyz hx hy hz ((ck_om_congr h2 x y).2 o1) ((ck_om_congr h2 x z).2 o2)

theorem cat_mono {U U' : Set Col} {ρ : ℕ × ℕ} (h : Cat α ν U ρ) (h' : α (U' \ U) = 0) :
    Cat α ν U' ρ := by
  intro Y _ _ T
  have hc : ∀ᵐ c ∂α, c ∉ U' \ U := measure_eq_zero_iff_ae_notMem.1 h'
  filter_upwards [h Y T, ck_ae_fst T hc] with us h1 h2
  intro x y z hxy hxz hyz hx hy hz o1 o2
  have g : ∀ w, us.1 w ∈ U' → us.1 w ∈ U := fun w hw => by
    by_contra hn; exact h2 w ⟨hw, hn⟩
  exact h1 x y z hxy hxz hyz (g x hx) (g y hy) (g z hz) o1 o2

theorem ck_join1 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {U V : Set Col}
    {ρ ρ' : ℕ × ℕ} (hU : Cat α ν U ρ) (hV : Cat α ν V ρ') (mU : MeasurableSet U)
    (mV : MeasurableSet V) (hpos : 0 < α (U ∩ V)) : ν {s | s ρ ≠ s ρ'} = 0 := by
  by_contra hne
  have hR : ∀ᵐ x ∂PT α ν (addSib (addSib (catPat Unit) ()) ((() : Unit) : WithTop Unit)),
      ck_CP U ρ _ x ∧ ck_CP V ρ' _ x ∧ IsTreeRel (psiB _ x.1 x.2) :=
    (hU _ _).and ((hV _ _).and (HG _ _))
  have hbad : ∀ᵐ us ∂PT α ν (catPat Unit), ¬ us.1 () ∈ U ∩ V := by
    refine ext_contra2 α ν (catPat Unit) () ((() : Unit) : WithTop Unit) hR
      (G1 := (U ∩ V) ×ˢ {s : St | s ρ ≠ s ρ'}) (G2 := (U ∩ V) ×ˢ (Set.univ : Set St)) ?_ ?_ ?_
    · rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos.ne' hne
    · rw [Measure.prod_prod, measure_univ, mul_one]; exact hpos
    intro us ce1 ce2 hRx hb hc1 hc2
    rw [Set.mem_prod] at hc1 hc2
    obtain ⟨PU, PV, htree⟩ := hRx
    set a : WithTop (WithTop Unit) := (((() : Unit) : WithTop Unit) : WithTop (WithTop Unit))
      with ha
    set b : WithTop (WithTop Unit) := ((⊤ : WithTop Unit) : WithTop (WithTop Unit)) with hb'
    set c : WithTop (WithTop Unit) := ⊤ with hc
    set T2 := addSib (addSib (catPat Unit) ()) ((() : Unit) : WithTop Unit) with hT2
    set z := asm (addSib (catPat Unit) ()) ((() : Unit) : WithTop Unit)
      (asm (catPat Unit) () us ce1) ce2 with hz
    have hab : a ≠ b := by simp [ha, hb']
    have hac : a ≠ c := by simp [ha, hc]
    have hbc : b ≠ c := by simp [hb', hc]
    have cola : z.1 a ∈ U ∩ V := hb
    have colb : z.1 b ∈ U ∩ V := hc1.1
    have colc : z.1 c ∈ U ∩ V := hc2.1
    have e_ab : ∀ r, Om T2.1 z.2 r a b ↔ ce1.2 r = true := by
      intro r
      rw [om_old]
      simp only [hz, asm, asmSt_gm]
      rw [om_p_top, asmSt_fresh]
    have e_ba : ∀ r, Om T2.1 z.2 r b a ↔ ce1.2 r = false := by
      intro r
      rw [om_old]
      simp only [hz, asm, asmSt_gm]
      rw [om_top_p, asmSt_fresh]
    have e_cb : ∀ r, Om T2.1 z.2 r c b ↔ Om T2.1 z.2 r a b := by
      intro r
      rw [om_top_left _ _ _ _ (by simp)]
    have e_bc : ∀ r, Om T2.1 z.2 r b c ↔ Om T2.1 z.2 r b a := by
      intro r
      rw [om_top_right _ _ _ _ (by simp)]
    have hne' : ce1.2 ρ ≠ ce1.2 ρ' := hc1.2
    cases h1 : ce1.2 ρ <;> cases h2 : ce1.2 ρ'
    · exact hne' (h1.trans h2.symm)
    · 
      have o1 : Om T2.1 z.2 ρ b a := (e_ba ρ).2 h1
      have o2 : Om T2.1 z.2 ρ b c := (e_bc ρ).2 o1
      have hp := PU b a c (Ne.symm hab) hbc hac colb.1 cola.1 colc.1 o1 o2
      have := (ck_agree T2 z htree PV (Ne.symm hab) hbc hac colb.2 cola.2 colc.2 hp).1
      rw [e_ba, h2] at this; exact absurd this (by simp)
    · have o1 : Om T2.1 z.2 ρ a b := (e_ab ρ).2 h1
      have o2 : Om T2.1 z.2 ρ c b := (e_cb ρ).2 o1
      rcases om_total T2.2 hac with o | o
      · have hp := PU a b c hab hac hbc cola.1 colb.1 colc.1 o1 o
        have := (ck_agree T2 z htree PV hab hac hbc cola.2 colb.2 colc.2 hp).1
        rw [e_ab, h2] at this; exact absurd this (by simp)
      · have hp := PU c a b (Ne.symm hac) (Ne.symm hbc) hab colc.1 cola.1 colb.1 o o2
        have := (ck_agree T2 z htree PV (Ne.symm hac) (Ne.symm hbc) hab colc.2 cola.2
          colb.2 hp).2
        rw [e_cb, e_ab, h2] at this; exact absurd this (by simp)
    · exact hne' (h1.trans h2.symm)
  have mp : MeasurePreserving (fun us : (Unit → Col) × (IntNode (catPat Unit).1 → St) => us.1 ())
      (PT α ν (catPat Unit)) α :=
    (measurePreserving_eval (fun _ : Unit => α) ()).comp measurePreserving_fst
  have h0 : PT α ν (catPat Unit) ((fun us : (Unit → Col) × (IntNode (catPat Unit).1 → St) =>
      us.1 ()) ⁻¹' (U ∩ V)) = 0 := measure_eq_zero_iff_ae_notMem.2 hbad
  rw [mp.measure_preimage (mU.inter mV).nullMeasurableSet] at h0
  exact hpos.ne' h0

theorem ck_five {W : Type} {R : W → W → W → Bool} (hR : IsTreeRel R) {X H1 H3 Yy Z : W}
    (dXH1 : X ≠ H1) (dXH3 : X ≠ H3) (dXY : X ≠ Yy) (dXZ : X ≠ Z) (dH1H3 : H1 ≠ H3)
    (dH1Y : H1 ≠ Yy) (dH1Z : H1 ≠ Z) (dYH3 : Yy ≠ H3) (dZH3 : Z ≠ H3) (dYZ : Yy ≠ Z)
    (r1 : R X H1 H3 = true) (r2 : R H1 Yy H3 = true) (r3 : R H1 Z H3 = true) :
    R X Yy Z = true := by
  have s2 : R X Yy H3 = true := by
    rcases hR.2.2.1 X H1 H3 Yy ⟨dXH1, dXH3, dXY, dH1H3, dH1Y, dYH3.symm⟩ r1 with h | h
    · exact h
    · rw [tl_ex12 hR r2] at h; exact absurd h (by simp)
  have s3 : R X Z H3 = true := by
    rcases hR.2.2.1 X H1 H3 Z ⟨dXH1, dXH3, dXZ, dH1H3, dH1Z, dZH3.symm⟩ r1 with h | h
    · exact h
    · rw [tl_ex12 hR r3] at h; exact absurd h (by simp)
  exact two_out hR (by rw [← tl_symm hR]; exact s2) (by rw [← tl_symm hR]; exact s3) dYZ

theorem ck_join_tri (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {U V : Set Col}
    {ρ : ℕ × ℕ} (hU : Cat α ν U ρ) (hV : Cat α ν V ρ) (hpos : 0 < α (U ∩ V))
    {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {x y z : Y} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ᵐ us ∂PT α ν T, ¬ (us.1 x ∈ U ∪ V ∧ us.1 y ∈ U ∪ V ∧ us.1 z ∈ U ∪ V ∧
      Om T.1 us.2 ρ x y ∧ Om T.1 us.2 ρ y z ∧ ¬ psiRel T.1 us.1 us.2 x y z) := by
  have hR : ∀ᵐ w ∂PT α ν (addSib (addSib T y) ((z : Y) : WithTop Y)),
      ck_CP U ρ _ w ∧ ck_CP V ρ _ w ∧ IsTreeRel (psiB _ w.1 w.2) :=
    (hU _ _).and ((hV _ _).and (HG _ _))
  refine ext_contra2 α ν T y ((z : Y) : WithTop Y) hR
    (G1 := (U ∩ V) ×ˢ {s : St | s ρ = false}) (G2 := (U ∩ V) ×ˢ {s : St | s ρ = true}) ?_ ?_ ?_
  · rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos.ne' (nu_coord_pos ν hν _ _).ne'
  · rw [Measure.prod_prod]; exact ENNReal.mul_pos hpos.ne' (nu_coord_pos ν hν _ _).ne'
  intro us ce1 ce2 hRx hb hc1 hc2
  rw [Set.mem_prod] at hc1 hc2
  obtain ⟨PU, PV, htree⟩ := hRx
  obtain ⟨hx, hy, hz, oxy, oyz, hn⟩ := hb
  generalize hw : asm (addSib T y) ((z : Y) : WithTop Y) (asm T y us ce1) ce2 = w at PU PV htree
  obtain ⟨X, hX⟩ : ∃ X : WithTop (WithTop Y), X = (((x : Y) : WithTop Y) : WithTop (WithTop Y)) :=
    ⟨_, rfl⟩
  obtain ⟨Yy, hYy⟩ : ∃ X : WithTop (WithTop Y), X = (((y : Y) : WithTop Y) : WithTop (WithTop Y)) :=
    ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ X : WithTop (WithTop Y), X = (((z : Y) : WithTop Y) : WithTop (WithTop Y)) :=
    ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ X : WithTop (WithTop Y), X = ((⊤ : WithTop Y) : WithTop (WithTop Y)) :=
    ⟨_, rfl⟩
  obtain ⟨H3, hH3⟩ : ∃ X : WithTop (WithTop Y), X = ⊤ := ⟨_, rfl⟩
  have hold : ∀ a b : Y, Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ
      (((a : Y) : WithTop Y) : WithTop (WithTop Y))
      (((b : Y) : WithTop Y) : WithTop (WithTop Y)) ↔ Om T.1 us.2 ρ a b := by
    intro a b
    rw [← hw, om_old, om_old]
    simp only [asm, asmSt_gm]
  have oxz : Om T.1 us.2 ρ x z := om_trans T.2 oxy oyz
  have oXH1 : Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ X H1 := by
    rw [hX, hH1, ← hw, om_old, om_top_right _ _ _ _ hxy, om_old]
    simp only [asm, asmSt_gm]; exact oxy
  have oH1Y : Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ H1 Yy := by
    rw [hYy, hH1, ← hw, om_old]
    simp only [asm, asmSt_gm]
    rw [om_top_p, asmSt_fresh]; exact hc1.2
  have oH1Z : Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ H1 Z := by
    rw [hZ, hH1, ← hw, om_old, om_top_left _ _ _ _ (Ne.symm hyz), om_old]
    simp only [asm, asmSt_gm]; exact oyz
  have oXH3 : Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ X H3 := by
    rw [hX, hH3, om_top_right _ _ _ _ (by simpa using hxz)]
    exact (hold x z).2 oxz
  have oH1H3 : Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ H1 H3 := by
    rw [hH3, hH1, om_top_right _ _ _ _ (by simp)]
    rw [hZ, hH1] at oH1Z; exact oH1Z
  have oYH3 : Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ Yy H3 := by
    rw [hYy, hH3, om_top_right _ _ _ _ (by simpa using hyz)]
    exact (hold y z).2 oyz
  have cX : w.1 X ∈ U ∪ V := by rw [hX, ← hw]; exact hx
  have cY : w.1 Yy ∈ U ∪ V := by rw [hYy, ← hw]; exact hy
  have cZ : w.1 Z ∈ U ∪ V := by rw [hZ, ← hw]; exact hz
  have cH1 : w.1 H1 ∈ U ∩ V := by rw [hH1, ← hw]; exact hc1.1
  have cH3 : w.1 H3 ∈ U ∩ V := by rw [hH3, ← hw]; exact hc2.1
  have P3 : ∀ a b c : WithTop (WithTop Y), a ≠ b → a ≠ c → b ≠ c →
      ((w.1 a ∈ U ∧ w.1 b ∈ U ∧ w.1 c ∈ U) ∨ (w.1 a ∈ V ∧ w.1 b ∈ V ∧ w.1 c ∈ V)) →
      Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ a b →
      Om (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.2 ρ a c →
      psiB (addSib (addSib T y) ((z : Y) : WithTop Y)).1 w.1 w.2 a b c = true := by
    intro a b c hab hac hbc hcol o1 o2
    rcases hcol with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact psiB_iff.2 (PU a b c hab hac hbc h1 h2 h3 o1 o2)
    · exact psiB_iff.2 (PV a b c hab hac hbc h1 h2 h3 o1 o2)
  have dXH1 : X ≠ H1 := by simp [hX, hH1]
  have dXH3 : X ≠ H3 := by simp [hX, hH3]
  have dH1H3 : H1 ≠ H3 := by simp [hH1, hH3]
  have dH1Y : H1 ≠ Yy := by simp [hH1, hYy]
  have dH1Z : H1 ≠ Z := by simp [hH1, hZ]
  have dYH3 : Yy ≠ H3 := by simp [hYy, hH3]
  have dZH3 : Z ≠ H3 := by simp [hZ, hH3]
  have dXY : X ≠ Yy := by simpa [hX, hYy] using hxy
  have dXZ : X ≠ Z := by simpa [hX, hZ] using hxz
  have dYZ : Yy ≠ Z := by simpa [hYy, hZ] using hyz
  have r1 := P3 X H1 H3 dXH1 dXH3 dH1H3 (by
    rcases cX with h | h
    · exact Or.inl ⟨h, cH1.1, cH3.1⟩
    · exact Or.inr ⟨h, cH1.2, cH3.2⟩) oXH1 oXH3
  have r2 := P3 H1 Yy H3 dH1Y dH1H3 dYH3 (by
    rcases cY with h | h
    · exact Or.inl ⟨cH1.1, h, cH3.1⟩
    · exact Or.inr ⟨cH1.2, h, cH3.2⟩) oH1Y oH1H3
  have r3 := P3 H1 Z H3 dH1Z dH1H3 dZH3 (by
    rcases cZ with h | h
    · exact Or.inl ⟨cH1.1, h, cH3.1⟩
    · exact Or.inr ⟨cH1.2, h, cH3.2⟩) oH1Z oH1H3
  have fin := ck_five htree dXH1 dXH3 dXY dXZ dH1H3 dH1Y dH1Z dYH3 dZH3 dYZ r1 r2 r3
  have fin' := psiB_iff.1 fin
  rw [hX, hYy, hZ, ← hw, psi_old, psi_old] at fin'
  simp only [asm, asmCol_coe, asmSt_gm] at fin'
  exact hn fin'

theorem ck_join2 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {U V : Set Col}
    {ρ : ℕ × ℕ} (hU : Cat α ν U ρ) (hV : Cat α ν V ρ) (hpos : 0 < α (U ∩ V)) :
    Cat α ν (U ∪ V) ρ := by
  intro Y _ _ T
  have key : ∀ x y z : Y, ∀ᵐ us ∂PT α ν T, x ≠ y → x ≠ z → y ≠ z →
      ¬ (us.1 x ∈ U ∪ V ∧ us.1 y ∈ U ∪ V ∧ us.1 z ∈ U ∪ V ∧
        Om T.1 us.2 ρ x y ∧ Om T.1 us.2 ρ y z ∧ ¬ psiRel T.1 us.1 us.2 x y z) := by
    intro x y z
    by_cases hd : x ≠ y ∧ x ≠ z ∧ y ≠ z
    · filter_upwards [ck_join_tri hν HG hU hV hpos T hd.1 hd.2.1 hd.2.2] with us h _ _ _
      exact h
    · exact Filter.Eventually.of_forall fun us h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd
  have key' := ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun z => key x y z
  filter_upwards [key'] with us k
  intro x y z hxy hxz hyz hx hy hz o1 o2
  rcases om_total T.2 hyz with o | o
  · by_contra hn; exact k x y z hxy hxz hyz ⟨hx, hy, hz, o1, o, hn⟩
  · refine psi_symm.1 ?_
    by_contra hn; exact k x z y hxz hxy (Ne.symm hyz) ⟨hx, hz, hy, o2, o, hn⟩

theorem join (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {U V : Set Col}
    {ρ ρ' : ℕ × ℕ} (hU : Cat α ν U ρ) (hV : Cat α ν V ρ') (mU : MeasurableSet U)
    (mV : MeasurableSet V) (hpos : 0 < α (U ∩ V)) :
    ν {s | s ρ ≠ s ρ'} = 0 ∧ Cat α ν (U ∪ V) ρ := by
  have h1 : ν {s | s ρ ≠ s ρ'} = 0 := ck_join1 hν HG hU hV mU mV hpos
  refine ⟨h1, ?_⟩
  have h1' : ν {s | s ρ' ≠ s ρ} = 0 := by
    have e : {s : St | s ρ' ≠ s ρ} = {s | s ρ ≠ s ρ'} := by ext s; exact ne_comm
    rw [e]; exact h1
  exact ck_join2 hν HG hU (cat_congr hV h1') hpos

theorem cat_iUnion {ι : Type} [Countable ι] (U : ι → Set Col) {ρ : ℕ × ℕ}
    (h : ∀ i j k, Cat α ν (U i ∪ U j ∪ U k) ρ) : Cat α ν (⋃ i, U i) ρ := by
  intro Y _ _ T
  have hall : ∀ᵐ us ∂PT α ν T, ∀ i j k, ck_CP (U i ∪ U j ∪ U k) ρ T us :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k => h i j k Y T
  filter_upwards [hall] with us h1
  intro x y z hxy hxz hyz hx hy hz o1 o2
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
  exact h1 i j k x y z hxy hxz hyz (Or.inl (Or.inl hi)) (Or.inl (Or.inr hj)) (Or.inr hk) o1 o2

theorem ck_adj_pos {t t' : AtomV α} (h : (aG α).Adj t t') :
    0 < α (ASet t.1.1 t.1.2 ∩ ASet t'.1.1 t'.1.2) := by
  unfold aG at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact h.2
  · rw [Set.inter_comm]; exact h.2

theorem ck_step (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) {ρ : ℕ × ℕ} {A0 : Set Col}
    (mA0 : MeasurableSet A0) {t t' : AtomV α} (had : (aG α).Adj t t')
    (hc : Cat α ν (A0 ∪ ASet t.1.1 t.1.2) ρ) : Cat α ν (A0 ∪ ASet t'.1.1 t'.1.2) ρ := by
  have hov := ck_adj_pos had
  by_cases hsp : ∃ c0 c1, IsSplit α t' t.1.1 c0 c1
  · obtain ⟨c0, c1, hsp⟩ := hsp
    have hj := join hν HG hc (T4 hν HG hsp) (mA0.union (measurableSet_ASet _ _))
      (measurableSet_ASet _ _) (lt_of_lt_of_le hov (measure_mono (fun c hc => ⟨Or.inr hc.1, hc.2⟩)))
    refine cat_mono hj.2 ?_
    rw [Set.sdiff_eq_empty.2 ?_, measure_empty]
    rintro c (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · push Not at hsp
    obtain ⟨b, hb⟩ := T12_nosplit hν HG t' t.1.1 hsp
    have hbt : b = t.1.2 := by
      by_contra hne
      apply hov.ne'
      refine measure_mono_null (fun c hc => ?_) hb
      refine ⟨hc.2, fun h' => hne ?_⟩
      have e1 : c t.1.1 = b := h'
      have e2 : c t.1.1 = t.1.2 := hc.1
      exact e1.symm.trans e2
    subst hbt
    refine cat_mono hc (measure_mono_null (fun c hc' => ?_) hb)
    obtain ⟨h1, h2⟩ := hc'
    refine ⟨?_, fun h => h2 (Or.inr h)⟩
    rcases h1 with h | h
    · exact absurd (Or.inl h) h2
    · exact h

theorem F1 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (κ : Comp α) (hE : IsEdge α κ) :
    Cat α ν {c | locOf α c = Sum.inl κ} (rho α κ) := by
  obtain ⟨t0, j, b0, b1, hk, hs, hrho, -⟩ := split_spec α κ hE
  have mA0 : MeasurableSet (ASet t0.1.1 t0.1.2) := measurableSet_ASet _ _
  have h0 : Cat α ν (ASet t0.1.1 t0.1.2) (rho α κ) := hrho ▸ T4 hν HG hs
  have prop : ∀ u w : AtomV α, (aG α).Walk u w →
      Cat α ν (ASet t0.1.1 t0.1.2 ∪ ASet u.1.1 u.1.2) (rho α κ) →
      Cat α ν (ASet t0.1.1 t0.1.2 ∪ ASet w.1.1 w.1.2) (rho α κ) := by
    intro u w p
    induction p with
    | nil => exact id
    | cons had p ih => exact fun hc => ih (ck_step hν HG mA0 had hc)
  have hall : ∀ t : {t : AtomV α // (aG α).connectedComponentMk t = κ},
      Cat α ν (ASet t0.1.1 t0.1.2 ∪ ASet t.1.1.1 t.1.1.2) (rho α κ) := by
    intro t
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hk.trans t.2.symm)
    refine prop t0 t.1 p (cat_mono h0 ?_)
    rw [Set.sdiff_eq_empty.2 (fun c hc => by rcases hc with h | h <;> exact h), measure_empty]
  have hpos0 : 0 < α (ASet t0.1.1 t0.1.2) := t0.2
  have hU := cat_iUnion (fun t : {t : AtomV α // (aG α).connectedComponentMk t = κ} =>
    ASet t.1.1.1 t.1.1.2) (ρ := rho α κ) (fun a b c => by
      have j1 := (join hν HG (hall a) (hall b) (mA0.union (measurableSet_ASet _ _))
        (mA0.union (measurableSet_ASet _ _))
        (lt_of_lt_of_le hpos0 (measure_mono (fun c hc => ⟨Or.inl hc, Or.inl hc⟩)))).2
      have j2 := (join hν HG j1 (hall c)
        ((mA0.union (measurableSet_ASet _ _)).union (mA0.union (measurableSet_ASet _ _)))
        (mA0.union (measurableSet_ASet _ _))
        (lt_of_lt_of_le hpos0 (measure_mono (fun c hc => ⟨Or.inl (Or.inl hc), Or.inl hc⟩)))).2
      refine cat_mono j2 ?_
      rw [Set.sdiff_eq_empty.2 ?_, measure_empty]
      rintro c ((h | h) | h)
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h))
  refine cat_mono hU ?_
  rw [Set.sdiff_eq_empty.2 ?_, measure_empty]
  intro c hc
  obtain ⟨j, hj, hk'⟩ := locOf_inl α hc
  exact Set.mem_iUnion.2 ⟨⟨⟨(j, c j), hj⟩, hk'⟩, rfl⟩

theorem PL (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (κ : Comp α) (hE : ¬ IsEdge α κ) :
    ∃ c0 : Col, ∀ᵐ c ∂α, locOf α c = Sum.inl κ → c = c0 := by
  have hns : ∀ t : AtomV α, (aG α).connectedComponentMk t = κ → ∀ j b0 b1,
      ¬ IsSplit α t j b0 b1 := fun t ht j b0 b1 hs => hE ⟨t, j, b0, b1, ht, hs⟩
  have hc : ∀ t : AtomV α, ∃ c1 : Col, (aG α).connectedComponentMk t = κ →
      ∀ᵐ c ∂α, c ∈ ASet t.1.1 t.1.2 → c = c1 := by
    intro t
    by_cases ht : (aG α).connectedComponentMk t = κ
    · have hb : ∀ j, ∃ b, α (ASet t.1.1 t.1.2 \ ASet j b) = 0 :=
        fun j => T12_nosplit hν HG t j (hns t ht j)
      choose b hb using hb
      refine ⟨b, fun _ => ?_⟩
      have h1 : ∀ᵐ c ∂α, ∀ j, c ∈ ASet t.1.1 t.1.2 → c j = b j := by
        rw [ae_all_iff]; intro j
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hb j)] with c hc h
        by_contra hn; exact hc (Set.mem_sdiff_of_mem h hn)
      filter_upwards [h1] with c hc h
      funext j; exact hc j h
    · exact ⟨0, fun h => absurd h ht⟩
  choose f hf using hc
  obtain ⟨t0, ht0⟩ : ∃ t0 : AtomV α, (aG α).connectedComponentMk t0 = κ :=
    SimpleGraph.ConnectedComponent.ind (β := fun c => ∃ t0, (aG α).connectedComponentMk t0 = c)
      (fun v => ⟨v, rfl⟩) κ
  have agree : ∀ t t' : AtomV α, (aG α).Adj t t' → (aG α).connectedComponentMk t = κ →
      f t = f t' := by
    intro t t' had ht
    have ht' : (aG α).connectedComponentMk t' = κ :=
      (SimpleGraph.ConnectedComponent.sound had.reachable).symm.trans ht
    have hov := ck_adj_pos had
    by_contra hne
    apply hov.ne'
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hf t ht, hf t' ht'] with c h1 h2 hc
    exact hne ((h1 hc.1).symm.trans (h2 hc.2))
  have conn : ∀ u w : AtomV α, (aG α).Walk u w → (aG α).connectedComponentMk u = κ →
      f u = f w := by
    intro u w p
    induction p with
    | nil => exact fun _ => rfl
    | cons had p ih =>
      intro hu
      exact (agree _ _ had hu).trans
        (ih ((SimpleGraph.ConnectedComponent.sound had.reachable).symm.trans hu))
  refine ⟨f t0, ?_⟩
  have hall : ∀ᵐ c ∂α, ∀ t : {t : AtomV α // (aG α).connectedComponentMk t = κ},
      c ∈ ASet t.1.1.1 t.1.1.2 → c = f t.1 := by
    rw [ae_all_iff]; intro t; exact hf t.1 t.2
  filter_upwards [hall] with c hc hl
  obtain ⟨j, hj, hk⟩ := locOf_inl α hl
  rw [hc ⟨⟨(j, c j), hj⟩, hk⟩ rfl]
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (ht0.trans hk.symm)
  exact (conn _ _ p ht0).symm

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP

variable {α : Measure Col} {ν : Measure St} [IsProbabilityMeasure α] [IsProbabilityMeasure ν]

theorem pp_PT_of_pi {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {P : (Y → Col) → Prop}
    (h : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), P u) : ∀ᵐ us ∂PT α ν T, P us.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem pp_PT_of_st {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {Q : St → Prop}
    (h : ∀ᵐ e ∂ν, Q e) : ∀ᵐ us ∂PT α ν T, ∀ K, Q (us.2 K) := by
  have h2 : ∀ᵐ S ∂Measure.pi (fun _ : IntNode T.1 => ν), ∀ K, Q (S K) :=
    ae_all_iff.2 fun K => Measure.tendsto_eval_ae_ae.eventually h
  exact Measure.quasiMeasurePreserving_snd.ae h2

theorem pp_pi_of_PT {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {P : (Y → Col) → Prop}
    (h : ∀ᵐ us ∂PT α ν T, P us.1) : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), P u := by
  have := Measure.ae_ae_of_ae_prod h
  filter_upwards [this] with u hu
  obtain ⟨_, h'⟩ := hu.exists
  exact h'

theorem pp_om1 {X : Type} [Fintype X] [LinearOrder X] (T : Pattern X) (p : X)
    (s : IntNode T.1 → St) (e : St) (ρ : ℕ × ℕ) (a b : X) :
    Om (addSib T p).1 (asmSt T p s e) ρ (a : WithTop X) (b : WithTop X) ↔ Om T.1 s ρ a b := by
  rw [om_old]; simp only [asmSt_gm]

theorem pp_psi1 {X : Type} [Fintype X] [LinearOrder X] (T : Pattern X) (p : X) (u : X → Col)
    (c : Col) (s : IntNode T.1 → St) (e : St) (a b d : X) :
    psiRel (addSib T p).1 (asmCol u c) (asmSt T p s e) (a : WithTop X) (b : WithTop X)
      (d : WithTop X) ↔ psiRel T.1 u s a b d := by
  rw [psi_old]; simp only [asmSt_gm, asmCol_coe]

theorem pp_omtop {X : Type} [Fintype X] [LinearOrder X] (T : Pattern X) (p : X)
    (s : IntNode T.1 → St) (e : St) (ρ : ℕ × ℕ) :
    Om (addSib T p).1 (asmSt T p s e) ρ (p : WithTop X) ⊤ ↔ e ρ = true := by
  rw [om_p_top, asmSt_fresh]

theorem pp_topom {X : Type} [Fintype X] [LinearOrder X] (T : Pattern X) (p : X)
    (s : IntNode T.1 → St) (e : St) (ρ : ℕ × ℕ) :
    Om (addSib T p).1 (asmSt T p s e) ρ ⊤ (p : WithTop X) ↔ e ρ = false := by
  rw [om_top_p, asmSt_fresh]

theorem pp_base_ae (HG : HGen α ν) (Z : Type) [Fintype Z] [LinearOrder Z] (P : Pattern Z) :
    ∀ᵐ us ∂PT α ν P, IsTreeRel (psiB P.1 us.1 us.2) ∧ ∀ w, OneComp α (us.1 w) :=
  (HG Z P).and (pp_PT_of_pi P (ae_pi_one α (ae_oneComp α)))

theorem pp_noties {Y : Type} [Fintype Y] :
    ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ∀ x y, locOf α (u x) ≠ locOf α (u y) →
      ∀ j, u x j ≠ u y j := by
  filter_upwards [ae_pi_one α (ae_oneComp α),
    ae_pi_two α (P := fun c d => ∀ j, c j = d j → IsAtom α (j, c j)) (ae_tie_atom α)]
    with u h1 h2 x y hne j heq
  have hxy : x ≠ y := by rintro rfl; exact hne rfl
  exact hne (loc_eq_of_tie α (h1 x) (h1 y) heq (h2 x y hxy j heq))

section TreeH
variable {X : Type} [Fintype X] [DecidableEq X] {R : X → X → X → Bool}

theorem pp_cl_of {a b w : X} (h : R w a b = false) : w ∈ clusterOf R a b := by
  simp [clusterOf, h]

theorem pp_cl1 (hR : IsTreeRel R) {x y z : X} (h : R x y z = true) : z ∈ clusterOf R x y :=
  pp_cl_of (tl_ex13 hR h)

end TreeH

def pp_CatP {Z : Type} [Fintype Z] [LinearOrder Z] (U : Set Col) (ρ : ℕ × ℕ)
    (C : Z → Z → Z → Bool) (u : Z → Col) (s : IntNode C → St) : Prop :=
  ∀ x y z : Z, x ≠ y → x ≠ z → y ≠ z → u x ∈ U → u y ∈ U → u z ∈ U →
    Om C s ρ x y → Om C s ρ x z → psiRel C u s x y z

def pp_F23P (α : Measure Col) (κ : Comp α) {Z : Type} [Fintype Z] [LinearOrder Z]
    (C : Z → Z → Z → Bool) (u : Z → Col) (s : IntNode C → St) : Prop :=
  ∀ x y z : Z, x ≠ y → x ≠ z → y ≠ z →
    locOf α (u x) = Sum.inl κ → locOf α (u y) = Sum.inl κ →
    locOf α (u z) ≠ Sum.inl κ → Om C s (rho α κ) x y →
    (belowE α κ (u z) → psiRel C u s x y z) ∧ (¬ belowE α κ (u z) → psiRel C u s z x y)

section Core
variable {Z : Type} [Fintype Z] [LinearOrder Z] {C : Z → Z → Z → Bool} {u : Z → Col}
  {s : IntNode C → St}

theorem pp_om_iff {ρ : ℕ × ℕ} {x y : Z} (hxy : x ≠ y) :
    Om C s ρ x y ↔ (OnMinSide C x y ↔ s ⟨clusterOf C x y, x, y, hxy, rfl⟩ ρ = true) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxy, h⟩⟩

theorem pp_om_flip (hC : IsTreeRel C) {k k' : ℕ × ℕ} (h : ∀ K, s K k' = !s K k) {x y : Z} :
    Om C s k' x y ↔ Om C s k y x := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun h => absurd rfl (om_ne h), fun h => absurd rfl (om_ne h)⟩
  rw [om_swap hC hxy, pp_om_iff hxy, pp_om_iff hxy, h]
  cases s ⟨clusterOf C x y, x, y, hxy, rfl⟩ k <;> simp

theorem pp_core_below (hC : IsTreeRel C) (hR : IsTreeRel (psiB C u s)) {U : Set Col}
    {j : ℕ} {b0 b1 : ℝ × ℕ} {ρ : ℕ × ℕ} (hρ : ρ = (j, b0.2)) (hcat : pp_CatP U ρ C u s)
    {x y z p q : Z} (hxy : x ≠ y) (hyz : y ≠ z) (hxp : x ≠ p) (hyp : y ≠ p) (hyq : y ≠ q)
    (hzp : z ≠ p) (hpq : p ≠ q)
    (hx : u x ∈ U) (hy : u y ∈ U) (hp : u p ∈ U) (hq : u q ∈ U)
    (oxy : Om C s ρ x y) (oyp : Om C s ρ y p) (opq : Om C s ρ p q)
    (cp : u p j = b0) (cq : u q j = b1)
    (hz : toLex b0 < toLex (u z j) ∧ toLex (u z j) < toLex b1) : psiRel C u s x y z := by
  subst hρ
  have oxp := om_trans hC oxy oyp
  have oyq := om_trans hC oyp opq
  have h1 : psiB C u s x y p = true := psiB_iff.2 (hcat x y p hxy hxp hyp hx hy hp oxy oxp)
  have h2 : psiB C u s y p q = true := psiB_iff.2 (hcat y p q hyp hyq hpq hy hp hq oyp oyq)
  have hqc := pp_cl1 hR h2
  have hzc : z ∈ clusterOf (psiB C u s) y p := by
    by_contra hn
    have h3 : psiB C u s z y p = true := by
      cases h : psiB C u s z y p
      · exact absurd (pp_cl_of h) hn
      · rfl
    have h4 := psiB_iff.1 (out_of_cl hR h3 (mem_cl_right y p) hqc hpq)
    exact psi_not_between h4 j
      (Or.inl ⟨Or.inl (by rw [cp]; exact hz.1), Or.inl (by rw [cq]; exact hz.2)⟩)
  exact psiB_iff.1 (out_of_cl hR h1 (mem_clusterOf_left _ y p) hzc hyz)

theorem pp_core_lo (hC : IsTreeRel C) (hR : IsTreeRel (psiB C u s)) {U : Set Col}
    {j : ℕ} {b0 : ℝ × ℕ} {ρ : ℕ × ℕ} (hρ : ρ = (j, b0.2)) (hcat : pp_CatP U ρ C u s)
    {x y z p0 p1 : Z} (hxy : x ≠ y) (h0x : p0 ≠ x) (h0y : p0 ≠ y) (hx1 : x ≠ p1)
    (hy1 : y ≠ p1) (hz1 : z ≠ p1)
    (hx : u x ∈ U) (hy : u y ∈ U) (hp0 : u p0 ∈ U) (hp1 : u p1 ∈ U)
    (o0x : Om C s ρ p0 x) (oxy : Om C s ρ x y) (oy1 : Om C s ρ y p1)
    (c0 : u p0 j = b0) (c1 : u p1 j = b0) (hz : toLex (u z j) < toLex b0) :
    psiRel C u s z x y := by
  subst hρ
  have o0y := om_trans hC o0x oxy
  have ox1 := om_trans hC oxy oy1
  have o01 := om_trans hC o0x ox1
  have h1 : psiB C u s p0 x y = true := psiB_iff.2 (hcat p0 x y h0x h0y hxy hp0 hx hy o0x o0y)
  have h2 : psiB C u s x y p1 = true := psiB_iff.2 (hcat x y p1 hxy hx1 hy1 hx hy hp1 oxy ox1)
  have h1c := pp_cl1 hR h2
  by_contra hn
  have hzc : z ∈ clusterOf (psiB C u s) x y := pp_cl_of (by simpa [psiB] using hn)
  have h4 := psiB_iff.1 (out_of_cl hR h1 hzc h1c hz1)
  exact psi_not_between h4 j (Or.inl ⟨Or.inl (by rw [c0]; exact hz),
    (ruleLt_tie (c0.trans c1.symm)).2 (by rw [c0]; exact o01)⟩)

theorem pp_core_hi (hC : IsTreeRel C) (hR : IsTreeRel (psiB C u s)) {U : Set Col}
    {j : ℕ} {b0 b1 : ℝ × ℕ} {ρ : ℕ × ℕ} (hρ : ρ = (j, b0.2)) (hcat : pp_CatP U ρ C u s)
    (hfl : ∀ K, s K (j, b1.2) = !s K (j, b0.2))
    {x y z p0 p1 : Z} (hxy : x ≠ y) (h0x : p0 ≠ x) (h0y : p0 ≠ y) (hx1 : x ≠ p1)
    (hy1 : y ≠ p1) (hz1 : z ≠ p1)
    (hx : u x ∈ U) (hy : u y ∈ U) (hp0 : u p0 ∈ U) (hp1 : u p1 ∈ U)
    (o0x : Om C s ρ p0 x) (oxy : Om C s ρ x y) (oy1 : Om C s ρ y p1)
    (c0 : u p0 j = b1) (c1 : u p1 j = b1) (hz : toLex b1 < toLex (u z j)) :
    psiRel C u s z x y := by
  subst hρ
  have o0y := om_trans hC o0x oxy
  have ox1 := om_trans hC oxy oy1
  have o01 := om_trans hC o0x ox1
  have h1 : psiB C u s p0 x y = true := psiB_iff.2 (hcat p0 x y h0x h0y hxy hp0 hx hy o0x o0y)
  have h2 : psiB C u s x y p1 = true := psiB_iff.2 (hcat x y p1 hxy hx1 hy1 hx hy hp1 oxy ox1)
  have h1c := pp_cl1 hR h2
  by_contra hn
  have hzc : z ∈ clusterOf (psiB C u s) x y := pp_cl_of (by simpa [psiB] using hn)
  have h4 := psiB_iff.1 (out_of_cl hR h1 hzc h1c hz1)
  exact psi_not_between h4 j (Or.inr ⟨(ruleLt_tie (c1.trans c0.symm)).2
    (by rw [c1]; exact (pp_om_flip hC hfl).2 o01), Or.inl (by rw [c0]; exact hz)⟩)

end Core

theorem pp_inst_below {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {U : Set Col}
    {j : ℕ} {b0 b1 : ℝ × ℕ} {ρ : ℕ × ℕ} (hρ : ρ = (j, b0.2)) {x y z : Y}
    (u : Y → Col) (s : IntNode T.1 → St) (c1 c2 : Col) (e1 e2 : St)
    (hT : IsTreeRel (psiB (addSib (addSib T y) ⊤).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T y) ⊤ (asmSt T y s e1) e2)))
    (hcat : pp_CatP U ρ (addSib (addSib T y) ⊤).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T y) ⊤ (asmSt T y s e1) e2))
    (hxy : x ≠ y) (hyz : y ≠ z) (lx : u x ∈ U) (ly : u y ∈ U) (l1 : c1 ∈ U) (l2 : c2 ∈ U)
    (oxy : Om T.1 s ρ x y) (g1e : e1 ρ = true) (g2e : e2 ρ = true) (g1B : c1 j = b0)
    (g2B : c2 j = b1) (hz : toLex b0 < toLex (u z j) ∧ toLex (u z j) < toLex b1) :
    psiRel T.1 u s x y z := by
  have := pp_core_below (addSib (addSib T y) (⊤ : WithTop Y)).2 hT hρ hcat
    (x := ((x : WithTop Y) : WithTop (WithTop Y))) (y := ((y : WithTop Y) : WithTop (WithTop Y)))
    (z := ((z : WithTop Y) : WithTop (WithTop Y)))
    (p := ((⊤ : WithTop Y) : WithTop (WithTop Y))) (q := ⊤)
    (by simpa using hxy) (by simpa using hyz) (by simp) (by simp) (by simp) (by simp) (by simp)
    lx ly l1 l2
    ((pp_om1 (addSib T y) ⊤ (asmSt T y s e1) e2 ρ (x : WithTop Y) (y : WithTop Y)).2
      ((pp_om1 T y s e1 ρ x y).2 oxy))
    ((pp_om1 (addSib T y) ⊤ (asmSt T y s e1) e2 ρ (y : WithTop Y) ⊤).2
      ((pp_omtop T y s e1 ρ).2 g1e))
    ((pp_omtop (addSib T y) ⊤ (asmSt T y s e1) e2 ρ).2 g2e) g1B g2B hz
  exact (pp_psi1 T y u c1 s e1 x y z).1
    ((pp_psi1 (addSib T y) ⊤ (asmCol u c1) c2 (asmSt T y s e1) e2 x y z).1 this)

theorem pp_inst_side {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {U : Set Col}
    {j : ℕ} {b0 b1 b : ℝ × ℕ} {ρ : ℕ × ℕ} (hρ : ρ = (j, b0.2)) {x y z : Y}
    (u : Y → Col) (s : IntNode T.1 → St) (c1 c2 : Col) (e1 e2 : St)
    (hT : IsTreeRel (psiB (addSib (addSib T x) (y : WithTop Y)).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2)))
    (hcat : pp_CatP U ρ (addSib (addSib T x) (y : WithTop Y)).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2))
    (hfl : ∀ K, asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2 K (j, b1.2) =
      !asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2 K (j, b0.2))
    (hb : b = b0 ∨ b = b1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (lx : u x ∈ U) (ly : u y ∈ U) (l1 : c1 ∈ U)
    (l2 : c2 ∈ U) (oxy : Om T.1 s ρ x y) (g1e : e1 ρ = false) (g2e : e2 ρ = true) (g1B : c1 j = b)
    (g2B : c2 j = b) (hz : (b = b0 → toLex (u z j) < toLex b0) ∧ (b = b1 → toLex b1 < toLex (u z j))) :
    psiRel T.1 u s z x y := by
  have o0x := (pp_om1 (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2 ρ ⊤ (x : WithTop Y)).2
      ((pp_topom T x s e1 ρ).2 g1e)
  have oxy' := (pp_om1 (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2 ρ (x : WithTop Y)
      (y : WithTop Y)).2 ((pp_om1 T x s e1 ρ x y).2 oxy)
  have oy1 := (pp_omtop (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2 ρ).2 g2e
  have := fun (h : b = b0) => pp_core_lo (addSib (addSib T x) (y : WithTop Y)).2 hT hρ hcat
    (x := ((x : WithTop Y) : WithTop (WithTop Y))) (y := ((y : WithTop Y) : WithTop (WithTop Y)))
    (z := ((z : WithTop Y) : WithTop (WithTop Y)))
    (p0 := ((⊤ : WithTop Y) : WithTop (WithTop Y))) (p1 := ⊤)
    (by simpa using hxy) (by simp) (by simp) (by simp) (by simp) (by simp)
    lx ly l1 l2 o0x oxy' oy1 (g1B.trans h) (g2B.trans h) (hz.1 h)
  have h2 := fun (h : b = b1) => pp_core_hi (addSib (addSib T x) (y : WithTop Y)).2 hT hρ hcat hfl
    (x := ((x : WithTop Y) : WithTop (WithTop Y))) (y := ((y : WithTop Y) : WithTop (WithTop Y)))
    (z := ((z : WithTop Y) : WithTop (WithTop Y)))
    (p0 := ((⊤ : WithTop Y) : WithTop (WithTop Y))) (p1 := ⊤)
    (by simpa using hxy) (by simp) (by simp) (by simp) (by simp) (by simp)
    lx ly l1 l2 o0x oxy' oy1 (g1B.trans h) (g2B.trans h) (hz.2 h)
  have h3 : psiRel (addSib (addSib T x) (y : WithTop Y)).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2) ((z : WithTop Y) : WithTop (WithTop Y))
      ((x : WithTop Y) : WithTop (WithTop Y)) ((y : WithTop Y) : WithTop (WithTop Y)) := by
    rcases hb with h | h
    · exact this h
    · exact h2 h
  exact (pp_psi1 T x u c1 s e1 z x y).1
    ((pp_psi1 (addSib T x) (y : WithTop Y) (asmCol u c1) c2 (asmSt T x s e1) e2 z x y).1 h3)

section Core2
variable {Z : Type} [Fintype Z] [LinearOrder Z] {C : Z → Z → Z → Bool} {u : Z → Col}
  {s : IntNode C → St}

theorem pp_core_ri (hC : IsTreeRel C) (hR : IsTreeRel (psiB C u s)) {κ l : Comp α}
    (hne : l ≠ κ) (Fk : pp_F23P α κ C u s) (Fl : pp_F23P α l C u s) {z z' k1 k2 m : Z}
    (hzz' : z ≠ z') (hzk1 : z ≠ k1) (hzk2 : z ≠ k2) (hzm : z ≠ m) (hz'k1 : z' ≠ k1)
    (hz'k2 : z' ≠ k2) (hk12 : k1 ≠ k2) (hk1m : k1 ≠ m) (hk2m : k2 ≠ m)
    (lz : locOf α (u z) = Sum.inl l) (lz' : locOf α (u z') = Sum.inl l)
    (lk1 : locOf α (u k1) = Sum.inl κ) (lk2 : locOf α (u k2) = Sum.inl κ)
    (lm : locOf α (u m) = Sum.inl l)
    (ok : Om C s (rho α κ) k1 k2) (om : Om C s (rho α l) z m)
    (bz : belowE α κ (u z)) (bz' : ¬ belowE α κ (u z')) : False := by
  have nzk : locOf α (u z) ≠ Sum.inl κ := by
    rw [lz]; exact fun h => hne (Sum.inl_injective h)
  have nz'k : locOf α (u z') ≠ Sum.inl κ := by
    rw [lz']; exact fun h => hne (Sum.inl_injective h)
  have nk1l : locOf α (u k1) ≠ Sum.inl l := by
    rw [lk1]; exact fun h => hne (Sum.inl_injective h).symm
  have nk2l : locOf α (u k2) ≠ Sum.inl l := by
    rw [lk2]; exact fun h => hne (Sum.inl_injective h).symm
  have a1 : psiB C u s k1 k2 z = true :=
    psiB_iff.2 ((Fk k1 k2 z hk12 hzk1.symm hzk2.symm lk1 lk2 nzk ok).1 bz)
  have a2 : psiB C u s z' k1 k2 = true :=
    psiB_iff.2 ((Fk k1 k2 z' hk12 hz'k1.symm hz'k2.symm lk1 lk2 nz'k ok).2 bz')
  have hzc := pp_cl1 hR a1
  have a3 := out_of_cl hR a2 (mem_clusterOf_left _ k1 k2) hzc hzk1.symm
  have a4 := out_of_cl hR a2 (mem_cl_right k1 k2) hzc hzk2.symm
  have key : ∀ k, k ≠ z → k ≠ z' → locOf α (u k) ≠ Sum.inl l → psiB C u s z' k z = true →
      belowE α l (u k) := by
    intro k hkz hkz' hkl hk
    by_contra hb
    have e1 : psiB C u s k z' z = false := tl_ex12 hR hk
    rcases om_total hC hzz' (s := s) (ρ := rho α l) with o | o
    · have := psiB_iff.2 ((Fl z z' k hzz' hkz.symm hkz'.symm lz lz' hkl o).2 hb)
      rw [tl_symm hR] at this; rw [this] at e1; exact absurd e1 (by simp)
    · have := psiB_iff.2 ((Fl z' z k hzz'.symm hkz'.symm hkz.symm lz' lz hkl o).2 hb)
      rw [this] at e1; exact absurd e1 (by simp)
  have b1 := key k1 hzk1.symm hz'k1.symm nk1l a3
  have b2 := key k2 hzk2.symm hz'k2.symm nk2l a4
  have c1 : psiB C u s z m k1 = true :=
    psiB_iff.2 ((Fl z m k1 hzm hzk1 hk1m.symm lz lm nk1l om).1 b1)
  have c2 : psiB C u s z m k2 = true :=
    psiB_iff.2 ((Fl z m k2 hzm hzk2 hk2m.symm lz lm nk2l om).1 b2)
  have c3 := two_out hR c1 c2 hk12
  have e := tl_ex12 hR (by rw [tl_symm hR]; exact a1 : psiB C u s k1 z k2 = true)
  rw [c3] at e; exact absurd e (by simp)

theorem pp_core_as (hR : IsTreeRel (psiB C u s)) {κ μ : Comp α} (hne : κ ≠ μ)
    (Fk : pp_F23P α κ C u s) (Fm : pp_F23P α μ C u s) {k k' l l' : Z}
    (hkk' : k ≠ k') (hkl : k ≠ l) (hkl' : k ≠ l') (hk'l : k' ≠ l) (hk'l' : k' ≠ l') (hll' : l ≠ l')
    (lk : locOf α (u k) = Sum.inl κ) (lk' : locOf α (u k') = Sum.inl κ)
    (ll : locOf α (u l) = Sum.inl μ) (ll' : locOf α (u l') = Sum.inl μ)
    (ok : Om C s (rho α κ) k k') (ol : Om C s (rho α μ) l l')
    (bk : belowE α μ (u k)) (bk' : belowE α μ (u k')) (bl : belowE α κ (u l)) : False := by
  have nkm : locOf α (u k) ≠ Sum.inl μ := by
    rw [lk]; exact fun h => hne (Sum.inl_injective h)
  have nk'm : locOf α (u k') ≠ Sum.inl μ := by
    rw [lk']; exact fun h => hne (Sum.inl_injective h)
  have nlk : locOf α (u l) ≠ Sum.inl κ := by
    rw [ll]; exact fun h => hne (Sum.inl_injective h).symm
  have a1 : psiB C u s l l' k = true :=
    psiB_iff.2 ((Fm l l' k hll' hkl.symm hkl'.symm ll ll' nkm ol).1 bk)
  have a2 : psiB C u s l l' k' = true :=
    psiB_iff.2 ((Fm l l' k' hll' hk'l.symm hk'l'.symm ll ll' nk'm ol).1 bk')
  have a3 := two_out hR a1 a2 hkk'
  have a4 : psiB C u s k k' l = true :=
    psiB_iff.2 ((Fk k k' l hkk' hkl hk'l lk lk' nlk ok).1 bl)
  have e := tl_ex12 hR (by rw [tl_symm hR]; exact a4 : psiB C u s k l k' = true)
  rw [a3] at e; exact absurd e (by simp)

theorem pp_core_f3 (hR : IsTreeRel (psiB C u s)) {μ : Comp α}
    (Fm : pp_F23P α μ C u s) {z z' x y : Z} (hzz' : z ≠ z') (hzx : z ≠ x) (hzy : z ≠ y)
    (hz'x : z' ≠ x) (hz'y : z' ≠ y) (hxy : x ≠ y)
    (lz : locOf α (u z) = Sum.inl μ) (lz' : locOf α (u z') = Sum.inl μ)
    (lx : locOf α (u x) ≠ Sum.inl μ) (ly : locOf α (u y) ≠ Sum.inl μ)
    (o : Om C s (rho α μ) z z') (bx : belowE α μ (u x)) :
    (belowE α μ (u y) → psiRel C u s z x y) ∧ (¬ belowE α μ (u y) → psiRel C u s y z x) := by
  have a1 : psiB C u s z z' x = true :=
    psiB_iff.2 ((Fm z z' x hzz' hzx hz'x lz lz' lx o).1 bx)
  constructor
  · intro hb
    have a2 : psiB C u s z z' y = true :=
      psiB_iff.2 ((Fm z z' y hzz' hzy hz'y lz lz' ly o).1 hb)
    exact psiB_iff.1 (two_out hR a1 a2 hxy)
  · intro hb
    have a2 : psiB C u s y z z' = true :=
      psiB_iff.2 ((Fm z z' y hzz' hzy hz'y lz lz' ly o).2 hb)
    rcases hR.2.2.1 y z z' x ⟨hzy.symm, hz'y.symm, hxy.symm, hzz', hzx, hz'x⟩ a2 with h | h
    · rw [tl_symm hR] at a2 h
      exact psiB_iff.1 (two_out hR a2 h hzx)
    · have e := tl_ex12 hR (by rw [tl_symm hR]; exact a1 : psiB C u s z x z' = true)
      rw [h] at e; exact absurd e (by simp)

end Core2

theorem pp_inst_ri {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {κ l : Comp α}
    (hne : l ≠ κ) {z z' : Y} (hzz' : z ≠ z') (u : Y → Col) (s : IntNode T.1 → St)
    (c1 c2 c3 : Col) (e1 e2 e3 : St)
    (hT : IsTreeRel (psiB (addSib (addSib (addSib T z) ⊤) ⊤).1
      (asmCol (asmCol (asmCol u c1) c2) c3)
      (asmSt (addSib (addSib T z) ⊤) ⊤ (asmSt (addSib T z) ⊤ (asmSt T z s e1) e2) e3)))
    (Fk : pp_F23P α κ (addSib (addSib (addSib T z) ⊤) ⊤).1
      (asmCol (asmCol (asmCol u c1) c2) c3)
      (asmSt (addSib (addSib T z) ⊤) ⊤ (asmSt (addSib T z) ⊤ (asmSt T z s e1) e2) e3))
    (Fl : pp_F23P α l (addSib (addSib (addSib T z) ⊤) ⊤).1
      (asmCol (asmCol (asmCol u c1) c2) c3)
      (asmSt (addSib (addSib T z) ⊤) ⊤ (asmSt (addSib T z) ⊤ (asmSt T z s e1) e2) e3))
    (lz : locOf α (u z) = Sum.inl l) (lz' : locOf α (u z') = Sum.inl l)
    (l1 : locOf α c1 = Sum.inl l) (l2 : locOf α c2 = Sum.inl κ) (l3 : locOf α c3 = Sum.inl κ)
    (g1e : e1 (rho α l) = true) (g3e : e3 (rho α κ) = true)
    (bz : belowE α κ (u z)) (bz' : ¬ belowE α κ (u z')) : False := by
  have ok := (pp_omtop (addSib (addSib T z) ⊤) ⊤
    (asmSt (addSib T z) ⊤ (asmSt T z s e1) e2) e3 (rho α κ)).2 g3e
  have om := (pp_om1 (addSib (addSib T z) ⊤) ⊤ (asmSt (addSib T z) ⊤ (asmSt T z s e1) e2) e3
    (rho α l) ((z : WithTop Y) : WithTop (WithTop Y)) ((⊤ : WithTop Y) : WithTop (WithTop Y))).2
    ((pp_om1 (addSib T z) ⊤ (asmSt T z s e1) e2 (rho α l) (z : WithTop Y) ⊤).2
      ((pp_omtop T z s e1 (rho α l)).2 g1e))
  exact pp_core_ri (addSib (addSib (addSib T z) ⊤) ⊤).2 hT hne Fk Fl
    (z := (((z : WithTop Y) : WithTop (WithTop Y)) : WithTop (WithTop (WithTop Y))))
    (z' := (((z' : WithTop Y) : WithTop (WithTop Y)) : WithTop (WithTop (WithTop Y))))
    (k1 := ((⊤ : WithTop (WithTop Y)) : WithTop (WithTop (WithTop Y))))
    (k2 := ⊤)
    (m := (((⊤ : WithTop Y) : WithTop (WithTop Y)) : WithTop (WithTop (WithTop Y))))
    (by simpa using hzz') (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) lz lz' l2 l3 l1 ok om bz bz'

theorem pp_inst_as {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y) {κ μ : Comp α}
    (hne : κ ≠ μ) {x y : Y} (hxy : x ≠ y) (u : Y → Col) (s : IntNode T.1 → St)
    (c1 c2 : Col) (e1 e2 : St)
    (hT : IsTreeRel (psiB (addSib (addSib T x) (y : WithTop Y)).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2)))
    (Fk : pp_F23P α κ (addSib (addSib T x) (y : WithTop Y)).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2))
    (Fm : pp_F23P α μ (addSib (addSib T x) (y : WithTop Y)).1 (asmCol (asmCol u c1) c2)
      (asmSt (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2))
    (RI : ∀ a b : WithTop (WithTop Y), locOf α (asmCol (asmCol u c1) c2 a) =
      locOf α (asmCol (asmCol u c1) c2 b) → locOf α (asmCol (asmCol u c1) c2 a) ≠ Sum.inl μ →
      (belowE α μ (asmCol (asmCol u c1) c2 a) ↔ belowE α μ (asmCol (asmCol u c1) c2 b)))
    (lk : locOf α (u x) = Sum.inl κ) (ll : locOf α (u y) = Sum.inl μ)
    (l1 : locOf α c1 = Sum.inl κ) (l2 : locOf α c2 = Sum.inl μ)
    (g1e : e1 (rho α κ) = true) (g2e : e2 (rho α μ) = true)
    (bk : belowE α μ (u x)) (bl : belowE α κ (u y)) : False := by
  have nkm : locOf α (u x) ≠ Sum.inl μ := by
    rw [lk]; exact fun h => hne (Sum.inl_injective h)
  have bk' := (RI ((x : WithTop Y) : WithTop (WithTop Y)) ((⊤ : WithTop Y) : WithTop (WithTop Y))
    (lk.trans l1.symm) nkm).1 bk
  have ok := (pp_om1 (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2 (rho α κ) (x : WithTop Y)
    ⊤).2 ((pp_omtop T x s e1 (rho α κ)).2 g1e)
  have ol := (pp_omtop (addSib T x) (y : WithTop Y) (asmSt T x s e1) e2 (rho α μ)).2 g2e
  exact pp_core_as hT hne Fk Fm
    (k := ((x : WithTop Y) : WithTop (WithTop Y))) (k' := ((⊤ : WithTop Y) : WithTop (WithTop Y)))
    (l := ((y : WithTop Y) : WithTop (WithTop Y))) (l' := ⊤)
    (by simp) (by simpa using hxy) (by simp) (by simp) (by simp) (by simp)
    lk l1 ll l2 ok ol bk bk' bl

theorem F23 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (κ : Comp α) (hE : IsEdge α κ) :
    ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y), ∀ᵐ us ∂PT α ν T,
      ∀ x y z : Y, x ≠ y → x ≠ z → y ≠ z →
        locOf α (us.1 x) = Sum.inl κ → locOf α (us.1 y) = Sum.inl κ →
        locOf α (us.1 z) ≠ Sum.inl κ → Om T.1 us.2 (rho α κ) x y →
        (belowE α κ (us.1 z) → psiRel T.1 us.1 us.2 x y z) ∧
        (¬ belowE α κ (us.1 z) → psiRel T.1 us.1 us.2 z x y) := by
  intro Y _ _ T
  obtain ⟨t, j, b0, b1, ht, hs, hrho, hbel⟩ := split_spec α κ hE
  have hflipst : ∀ᵐ e ∂ν, e (j, b1.2) = !e (j, b0.2) := by
    have h0 := T2 hν HG hs
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro e he
    simp only [Set.mem_ofPred_eq] at he ⊢
    cases h : e (j, b0.2) <;> cases h' : e (j, b1.2) <;> simp_all
  have facts : ∀ (Z : Type) [Fintype Z] [LinearOrder Z] (P : Pattern Z), ∀ᵐ us ∂PT α ν P,
      IsTreeRel (psiB P.1 us.1 us.2) ∧ (∀ w, OneComp α (us.1 w)) ∧
      pp_CatP {c | locOf α c = Sum.inl κ} (rho α κ) P.1 us.1 us.2 ∧
      ∀ K, us.2 K (j, b1.2) = !us.2 K (j, b0.2) := by
    intro Z _ _ P
    filter_upwards [pp_base_ae HG Z P, F1 hν HG κ hE Z P, pp_PT_of_st P hflipst] with us h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  have hpos : ∀ (b : ℝ × ℕ) (e : Bool), 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b) →
      0 < (α.prod ν) ((ASet t.1.1 t.1.2 ∩ ASet j b) ×ˢ {s : St | s (rho α κ) = e}) :=
    fun b e hb => q4_prod_pos hb (nu_coord_pos ν hν _ e)
  have hloc : ∀ c : Col, OneComp α c → c ∈ ASet t.1.1 t.1.2 → locOf α c = Sum.inl κ :=
    fun c hc hA => (loc_of_atom α hc t hA).trans (congrArg Sum.inl ht)

  have key1 : ∀ x y z : Y, ∀ᵐ us ∂PT α ν T, ¬ (x ≠ y ∧ y ≠ z ∧
      locOf α (us.1 x) = Sum.inl κ ∧ locOf α (us.1 y) = Sum.inl κ ∧ Om T.1 us.2 (rho α κ) x y ∧
      (toLex b0 < toLex (us.1 z j) ∧ toLex (us.1 z j) < toLex b1) ∧
      ¬ psiRel T.1 us.1 us.2 x y z) := by
    intro x y z
    refine ext_contra2 α ν T y (⊤ : WithTop Y) (facts _ _) (hpos b0 true hs.2.1)
      (hpos b1 true hs.2.2) ?_
    rintro us ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨hT, hone, hcat, -⟩ ⟨hxy, hyz, lx, ly, oxy, hz, hn⟩
      ⟨⟨g1A, g1B⟩, g1e⟩ ⟨⟨g2A, g2B⟩, g2e⟩
    exact hn (pp_inst_below T hrho us.1 us.2 c1 c2 e1 e2 hT hcat hxy hyz lx ly
      (hloc _ (hone ((⊤ : WithTop Y) : WithTop (WithTop Y))) g1A)
      (hloc _ (hone (⊤ : WithTop (WithTop Y))) g2A) oxy g1e g2e g1B g2B hz)
  have key23 : ∀ (b : ℝ × ℕ), (b = b0 ∨ b = b1) → ∀ x y z : Y, ∀ᵐ us ∂PT α ν T,
      ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      locOf α (us.1 x) = Sum.inl κ ∧ locOf α (us.1 y) = Sum.inl κ ∧ Om T.1 us.2 (rho α κ) x y ∧
      ((b = b0 → toLex (us.1 z j) < toLex b0) ∧ (b = b1 → toLex b1 < toLex (us.1 z j))) ∧
      ¬ psiRel T.1 us.1 us.2 z x y) := by
    intro b hb x y z
    have hb' : 0 < α (ASet t.1.1 t.1.2 ∩ ASet j b) := by
      rcases hb with rfl | rfl
      · exact hs.2.1
      · exact hs.2.2
    refine ext_contra2 α ν T x (y : WithTop Y) (facts _ _) (hpos b false hb')
      (hpos b true hb') ?_
    rintro us ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨hT, hone, hcat, hfl⟩ ⟨hxy, hxz, hyz, lx, ly, oxy, hz, hn⟩
      ⟨⟨g1A, g1B⟩, g1e⟩ ⟨⟨g2A, g2B⟩, g2e⟩
    dsimp only [asm] at hT hcat hfl hone
    exact hn (pp_inst_side T hrho us.1 us.2 c1 c2 e1 e2 hT hcat hfl hb hxy hxz hyz lx ly
      (hloc _ (hone ((⊤ : WithTop Y) : WithTop (WithTop Y))) g1A)
      (hloc _ (hone (⊤ : WithTop (WithTop Y))) g2A) oxy g1e g2e g1B g2B hz)
  have hall : ∀ᵐ us ∂PT α ν T, ∀ x y z : Y, _ ∧ _ ∧ _ :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun z =>
      (key1 x y z).and ((key23 b0 (Or.inl rfl) x y z).and (key23 b1 (Or.inr rfl) x y z))
  filter_upwards [hall, pp_PT_of_pi T (ae_pi_one α (ae_oneComp α))] with us h hone
  intro x y z hxy hxz hyz lx ly lz oxy
  obtain ⟨n1, n2, n3⟩ := h x y z
  rw [hbel]
  have h01 : b0 ≠ b1 := fun e => lt_irrefl _ (e ▸ hs.1)
  refine ⟨fun hb => by_contra fun hn => n1 ⟨hxy, hyz, lx, ly, oxy, hb, hn⟩,
    fun hb => by_contra fun hn => ?_⟩
  have hsplit : us.1 z j ≠ b0 ∧ us.1 z j ≠ b1 := by
    constructor <;> intro he <;> apply lz <;> rw [loc_of_split α (hone z) hs (by simp [he]), ht]
  rcases lt_trichotomy (toLex (us.1 z j)) (toLex b0) with h0 | h0 | h0
  · exact n2 ⟨hxy, hxz, hyz, lx, ly, oxy, ⟨fun _ => h0, fun e => absurd e h01⟩, hn⟩
  · exact hsplit.1 (toLex.injective h0)
  · rcases lt_trichotomy (toLex (us.1 z j)) (toLex b1) with h1 | h1 | h1
    · exact hb ⟨h0, h1⟩
    · exact hsplit.2 (toLex.injective h1)
    · exact n3 ⟨hxy, hxz, hyz, lx, ly, oxy, ⟨fun e => absurd e.symm h01, fun _ => h1⟩, hn⟩

theorem RItest (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (κ : Comp α)
    (hE : IsEdge α κ) :
    ∀ (Y : Type) [Fintype Y] [LinearOrder Y], ∀ᵐ u ∂Measure.pi (fun _ : Y => α),
      ∀ x y : Y, locOf α (u x) = locOf α (u y) → locOf α (u x) ≠ Sum.inl κ →
        (belowE α κ (u x) ↔ belowE α κ (u y)) := by
  intro Y _ _
  obtain ⟨t, -, -, -, ht, -, -, -⟩ := split_spec α κ hE
  have hPL : ∀ l : Comp α, ∃ c0 : Col, ¬ IsEdge α l → ∀ᵐ c ∂α, locOf α c = Sum.inl l → c = c0 := by
    intro l
    by_cases h : IsEdge α l
    · exact ⟨fun _ => (0, 0), fun h' => absurd h h'⟩
    · obtain ⟨c0, hc⟩ := PL hν HG l h
      exact ⟨c0, fun _ => hc⟩
  choose c0 hc0 using hPL
  have hleaf : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ∀ l : Comp α, ¬ IsEdge α l → ∀ y,
      locOf α (u y) = Sum.inl l → u y = c0 l := by
    rw [ae_all_iff]; intro l
    by_cases h : IsEdge α l
    · exact Filter.Eventually.of_forall fun u h' => absurd h h'
    · filter_upwards [ae_pi_one α (hc0 l h)] with u hu _ y; exact hu y
  have hedge : ∀ l : Comp α, IsEdge α l → l ≠ κ → ∀ z z' : Y, ∀ᵐ u ∂Measure.pi (fun _ : Y => α),
      ¬ (locOf α (u z) = Sum.inl l ∧ locOf α (u z') = Sum.inl l ∧ belowE α κ (u z) ∧
        ¬ belowE α κ (u z')) := by
    intro l hl hne z z'
    by_cases hzz : z = z'
    · subst hzz; exact Filter.Eventually.of_forall fun u h => h.2.2.2 h.2.2.1
    obtain ⟨t', ht'⟩ : ∃ t', (aG α).connectedComponentMk t' = l :=
      SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) l
    have facts : ∀ (Z : Type) [Fintype Z] [LinearOrder Z] (P : Pattern Z), ∀ᵐ us ∂PT α ν P,
        IsTreeRel (psiB P.1 us.1 us.2) ∧ (∀ w, OneComp α (us.1 w)) ∧
        pp_F23P α κ P.1 us.1 us.2 ∧ pp_F23P α l P.1 us.1 us.2 := by
      intro Z _ _ P
      filter_upwards [pp_base_ae HG Z P, F23 hν HG κ hE Z P, F23 hν HG l hl Z P] with us h1 h2 h3
      exact ⟨h1.1, h1.2, h2, h3⟩
    refine pp_pi_of_PT (ν := ν) (catPat Y) ?_
    refine ext_contra3 α ν (catPat Y) z (⊤ : WithTop Y) (⊤ : WithTop (WithTop Y)) (facts _ _)
      (G1 := ASet t'.1.1 t'.1.2 ×ˢ {e : St | e (rho α l) = true})
      (G2 := ASet t.1.1 t.1.2 ×ˢ {e : St | e (rho α κ) = true})
      (G3 := ASet t.1.1 t.1.2 ×ˢ {e : St | e (rho α κ) = true})
      (q4_prod_pos t'.2 (nu_coord_pos ν hν _ true)) (q4_prod_pos t.2 (nu_coord_pos ν hν _ true))
      (q4_prod_pos t.2 (nu_coord_pos ν hν _ true)) ?_
    rintro us ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨c3, e3⟩ ⟨hT, hone, Fk, Fl⟩ ⟨lz, lz', bz, bz'⟩ ⟨g1A, g1e⟩
      ⟨g2A, -⟩ ⟨g3A, g3e⟩
    dsimp only [asm] at hT hone Fk Fl
    exact pp_inst_ri (catPat Y) hne hzz us.1 us.2 c1 c2 c3 e1 e2 e3 hT Fk Fl lz lz'
      ((loc_of_atom α (hone (((⊤ : WithTop Y) : WithTop (WithTop Y)) : WithTop (WithTop (WithTop Y))))
        t' g1A).trans (congrArg Sum.inl ht'))
      ((loc_of_atom α (hone ((⊤ : WithTop (WithTop Y)) : WithTop (WithTop (WithTop Y)))) t g2A).trans
        (congrArg Sum.inl ht))
      ((loc_of_atom α (hone (⊤ : WithTop (WithTop (WithTop Y)))) t g3A).trans
        (congrArg Sum.inl ht))
      g1e g3e bz bz'
  have hedge' : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ∀ l : Comp α, IsEdge α l → l ≠ κ →
      ∀ z z' : Y, ¬ (locOf α (u z) = Sum.inl l ∧ locOf α (u z') = Sum.inl l ∧
        belowE α κ (u z) ∧ ¬ belowE α κ (u z')) := by
    rw [ae_all_iff]; intro l
    by_cases hl : IsEdge α l
    · by_cases hne : l = κ
      · exact Filter.Eventually.of_forall fun u _ h => absurd hne h
      · have : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ∀ z z' : Y, _ :=
          ae_all_iff.2 fun z => ae_all_iff.2 fun z' => hedge l hl hne z z'
        filter_upwards [this] with u hu _ _ using hu
    · exact Filter.Eventually.of_forall fun u h => absurd h hl
  filter_upwards [hleaf, hedge'] with u h1 h2
  intro x y hxy hxk
  rcases hx : locOf α (u x) with l | d
  · have hl : l ≠ κ := fun e => hxk (by rw [hx, e])
    have hy : locOf α (u y) = Sum.inl l := hxy.symm.trans hx
    by_cases hE' : IsEdge α l
    · constructor
      · intro hb; by_contra hb'; exact h2 l hE' hl x y ⟨hx, hy, hb, hb'⟩
      · intro hb; by_contra hb'; exact h2 l hE' hl y x ⟨hy, hx, hb, hb'⟩
    · rw [h1 l hE' x hx, h1 l hE' y hy]
  · have e1 := (locOf_inr α hx).1
    have e2 := (locOf_inr α (hxy.symm.trans hx)).1
    rw [← e1, ← e2]

theorem AS (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (κ μ : Comp α)
    (hκ : IsEdge α κ) (hμ : IsEdge α μ) (hne : κ ≠ μ) :
    ∀ (Y : Type) [Fintype Y] [LinearOrder Y], ∀ᵐ u ∂Measure.pi (fun _ : Y => α),
      ∀ x y : Y, locOf α (u x) = Sum.inl κ → locOf α (u y) = Sum.inl μ →
        ¬ (belowE α μ (u x) ∧ belowE α κ (u y)) := by
  intro Y _ _
  obtain ⟨t, -, -, -, ht, -, -, -⟩ := split_spec α κ hκ
  obtain ⟨t', -, -, -, ht', -, -, -⟩ := split_spec α μ hμ
  have facts : ∀ (Z : Type) [Fintype Z] [LinearOrder Z] (P : Pattern Z), ∀ᵐ us ∂PT α ν P,
      IsTreeRel (psiB P.1 us.1 us.2) ∧ (∀ w, OneComp α (us.1 w)) ∧
      pp_F23P α κ P.1 us.1 us.2 ∧ pp_F23P α μ P.1 us.1 us.2 ∧
      ∀ a b : Z, locOf α (us.1 a) = locOf α (us.1 b) → locOf α (us.1 a) ≠ Sum.inl μ →
        (belowE α μ (us.1 a) ↔ belowE α μ (us.1 b)) := by
    intro Z _ _ P
    filter_upwards [pp_base_ae HG Z P, F23 hν HG κ hκ Z P, F23 hν HG μ hμ Z P,
      pp_PT_of_pi P (RItest hν HG μ hμ Z)] with us h1 h2 h3 h4
    exact ⟨h1.1, h1.2, h2, h3, h4⟩
  have key : ∀ x y : Y, ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ¬ (locOf α (u x) = Sum.inl κ ∧
      locOf α (u y) = Sum.inl μ ∧ belowE α μ (u x) ∧ belowE α κ (u y)) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact Filter.Eventually.of_forall fun u h =>
        hne (Sum.inl_injective (h.1.symm.trans h.2.1))
    refine pp_pi_of_PT (ν := ν) (catPat Y) ?_
    refine ext_contra2 α ν (catPat Y) x (y : WithTop Y) (facts _ _)
      (G1 := ASet t.1.1 t.1.2 ×ˢ {e : St | e (rho α κ) = true})
      (G2 := ASet t'.1.1 t'.1.2 ×ˢ {e : St | e (rho α μ) = true})
      (q4_prod_pos t.2 (nu_coord_pos ν hν _ true)) (q4_prod_pos t'.2 (nu_coord_pos ν hν _ true)) ?_
    rintro us ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨hT, hone, Fk, Fm, RI⟩ ⟨lk, ll, bk, bl⟩ ⟨g1A, g1e⟩ ⟨g2A, g2e⟩
    dsimp only [asm] at hT hone Fk Fm RI
    exact pp_inst_as (catPat Y) hne hxy us.1 us.2 c1 c2 e1 e2 hT Fk Fm RI lk ll
      ((loc_of_atom α (hone ((⊤ : WithTop Y) : WithTop (WithTop Y))) t g1A).trans
        (congrArg Sum.inl ht))
      ((loc_of_atom α (hone (⊤ : WithTop (WithTop Y))) t' g2A).trans (congrArg Sum.inl ht'))
      g1e g2e bk bl
  have hall : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), ∀ x y : Y, _ :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y => key x y
  filter_upwards [hall] with u h x y hx hy hb
  exact h x y ⟨hx, hy, hb⟩

theorem pp_F3loc_PT (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (μ : Comp α)
    (hE : IsEdge α μ) (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y) :
    ∀ᵐ us ∂PT α ν T, ∀ z x y : Y, locOf α (us.1 z) = Sum.inl μ →
      locOf α (us.1 x) ≠ Sum.inl μ → locOf α (us.1 y) ≠ Sum.inl μ →
      locOf α (us.1 x) ≠ locOf α (us.1 y) → belowE α μ (us.1 x) →
      (belowE α μ (us.1 y) → psiRel T.1 us.1 us.2 z x y) ∧
      (¬ belowE α μ (us.1 y) → psiRel T.1 us.1 us.2 y z x) := by
  obtain ⟨t, -, -, -, ht, -, -, -⟩ := split_spec α μ hE
  have facts : ∀ (Z : Type) [Fintype Z] [LinearOrder Z] (P : Pattern Z), ∀ᵐ us ∂PT α ν P,
      IsTreeRel (psiB P.1 us.1 us.2) ∧ (∀ w, OneComp α (us.1 w)) ∧
      pp_F23P α μ P.1 us.1 us.2 := by
    intro Z _ _ P
    filter_upwards [pp_base_ae HG Z P, F23 hν HG μ hE Z P] with us h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have key : ∀ z x y : Y, ∀ᵐ us ∂PT α ν T, ¬ (locOf α (us.1 z) = Sum.inl μ ∧
      locOf α (us.1 x) ≠ Sum.inl μ ∧ locOf α (us.1 y) ≠ Sum.inl μ ∧
      locOf α (us.1 x) ≠ locOf α (us.1 y) ∧ belowE α μ (us.1 x) ∧
      ¬ ((belowE α μ (us.1 y) → psiRel T.1 us.1 us.2 z x y) ∧
        (¬ belowE α μ (us.1 y) → psiRel T.1 us.1 us.2 y z x))) := by
    intro z x y
    refine ext_contra1 α ν T z (facts _ _)
      (G1 := ASet t.1.1 t.1.2 ×ˢ {e : St | e (rho α μ) = true})
      (q4_prod_pos t.2 (nu_coord_pos ν hν _ true)) ?_
    rintro us ⟨c1, e1⟩ ⟨hT, hone, Fm⟩ ⟨lz, lx, ly, lxy, bx, hn⟩ ⟨g1A, g1e⟩
    dsimp only [asm] at hT hone Fm
    have hzx : z ≠ x := by rintro rfl; exact lx lz
    have hzy : z ≠ y := by rintro rfl; exact ly lz
    have hxy : x ≠ y := by rintro rfl; exact lxy rfl
    have l1 : locOf α c1 = Sum.inl μ :=
      (loc_of_atom α (hone (⊤ : WithTop Y)) t g1A).trans (congrArg Sum.inl ht)
    have o := (pp_omtop T z us.2 e1 (rho α μ)).2 g1e
    have h := pp_core_f3 hT Fm (z := (z : WithTop Y)) (z' := ⊤) (x := (x : WithTop Y))
      (y := (y : WithTop Y)) (by simp) (by simpa using hzx) (by simpa using hzy) (by simp) (by simp)
      (by simpa using hxy) lz l1 lx ly o bx
    exact hn ⟨fun hb => (pp_psi1 T z us.1 c1 us.2 e1 z x y).1 (h.1 hb),
      fun hb => (pp_psi1 T z us.1 c1 us.2 e1 y z x).1 (h.2 hb)⟩
  have hall : ∀ᵐ us ∂PT α ν T, ∀ z x y : Y, _ :=
    ae_all_iff.2 fun z => ae_all_iff.2 fun x => ae_all_iff.2 fun y => key z x y
  filter_upwards [hall] with us h z x y lz lx ly lxy bx
  by_contra hn
  exact h z x y ⟨lz, lx, ly, lxy, bx, hn⟩

theorem pp_nt3 {Y : Type} {u : Y → Col}
    (hnt : ∀ x y, locOf α (u x) ≠ locOf α (u y) → ∀ j, u x j ≠ u y j) {a b c : Y}
    (hab : locOf α (u a) ≠ locOf α (u b)) (hac : locOf α (u a) ≠ locOf α (u c))
    (hbc : locOf α (u b) ≠ locOf α (u c)) :
    ∀ j, u a j ≠ u b j ∧ u a j ≠ u c j ∧ u b j ≠ u c j :=
  fun j => ⟨hnt a b hab j, hnt a c hac j, hnt b c hbc j⟩

theorem F3loc (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (μ : Comp α) (hE : IsEdge α μ) :
    ∀ (Y : Type) [Fintype Y] [LinearOrder Y], ∀ᵐ u ∂Measure.pi (fun _ : Y => α),
      ∀ z x y : Y, locOf α (u z) = Sum.inl μ → locOf α (u x) ≠ Sum.inl μ →
        locOf α (u y) ≠ Sum.inl μ → locOf α (u x) ≠ locOf α (u y) → belowE α μ (u x) →
        (belowE α μ (u y) → psiCol (u z) (u x) (u y)) ∧
        (¬ belowE α μ (u y) → psiCol (u y) (u z) (u x)) := by
  intro Y _ _
  refine pp_pi_of_PT (ν := ν) (catPat Y) ?_
  filter_upwards [pp_F3loc_PT hν HG μ hE Y (catPat Y), pp_PT_of_pi (catPat Y) pp_noties]
    with us h hnt
  intro z x y lz lx ly lxy bx
  obtain ⟨h1, h2⟩ := h z x y lz lx ly lxy bx
  have hzx : locOf α (us.1 z) ≠ locOf α (us.1 x) := by rw [lz]; exact Ne.symm lx
  have hzy : locOf α (us.1 z) ≠ locOf α (us.1 y) := by rw [lz]; exact Ne.symm ly
  exact ⟨fun hb => ((psi_iff_col (pp_nt3 hnt hzx hzy lxy)).1 (h1 hb)).2.2.2,
    fun hb => ((psi_iff_col (pp_nt3 hnt (Ne.symm hzy) (Ne.symm lxy) hzx)).1 (h2 hb)).2.2.2⟩

theorem p2_ae_imp {β ι : Type} [MeasurableSpace β] {μ : Measure β} [Countable ι] {p : ι → Prop}
    {P : ι → β → Prop} (h : ∀ i, p i → ∀ᵐ x ∂μ, P i x) : ∀ᵐ x ∂μ, ∀ i, p i → P i x := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hi : p i
  · filter_upwards [h i hi] with x hx _ using hx
  · exact ae_of_all _ fun x h => (hi h).elim

theorem p2_pi_of_PT {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y)
    {P : (Y → Col) → Prop} (h : ∀ᵐ us ∂PT α ν T, P us.1) :
    ∀ᵐ u ∂Measure.pi (fun _ : Y => α), P u := by
  unfold PT at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with u hu
  obtain ⟨_, h'⟩ := hu.exists
  exact h'

theorem p2_PT_of_pi {Y : Type} [Fintype Y] [LinearOrder Y] (T : Pattern Y)
    {P : (Y → Col) → Prop} (h : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), P u) :
    ∀ᵐ us ∂PT α ν T, P us.1 := by
  unfold PT
  exact Measure.quasiMeasurePreserving_fst.ae h

def p2_NT (α : Measure Col) {Y : Type} (u : Y → Col) : Prop :=
  ∀ a b : Y, locOf α (u a) ≠ locOf α (u b) → ∀ j, u a j ≠ u b j

theorem p2_ae_NT {Y : Type} [Fintype Y] : ∀ᵐ u ∂Measure.pi (fun _ : Y => α), p2_NT α u := by
  filter_upwards [ae_pi_one α (Y := Y) (ae_oneComp α),
    ae_pi_two α (Y := Y) (P := fun c d => ∀ j, c j = d j → IsAtom α (j, c j)) (ae_tie_atom α)]
    with u h1 h2
  intro a b hab j he
  have hne : a ≠ b := by rintro rfl; exact hab rfl
  exact hab (loc_eq_of_tie α (h1 a) (h1 b) he (h2 a b hne j he))

theorem p2_psi_col {Y : Type} [Fintype Y] [LinearOrder Y] {C : Y → Y → Y → Bool} {u : Y → Col}
    {s : IntNode C → St} (hN : p2_NT α u) {x y z : Y} (hxy : locOf α (u x) ≠ locOf α (u y))
    (hxz : locOf α (u x) ≠ locOf α (u z)) (hyz : locOf α (u y) ≠ locOf α (u z)) :
    psiB C u s x y z = true ↔ psiCol (u x) (u y) (u z) := by
  rw [psiB_iff, psi_iff_col (fun j => ⟨hN x y hxy j, hN x z hxz j, hN y z hyz j⟩)]
  have d1 : x ≠ y := by rintro rfl; exact hxy rfl
  have d2 : x ≠ z := by rintro rfl; exact hxz rfl
  have d3 : y ≠ z := by rintro rfl; exact hyz rfl
  exact ⟨fun h => h.2.2.2, fun h => ⟨d1, d2, d3, h⟩⟩

theorem p2_u1 {X : Type} {R : X → X → X → Bool} (hR : IsTreeRel R) {a b c : X}
    (h : R a b c = true) :
    R b a c = false ∧ R b c a = false ∧ R c a b = false ∧ R c b a = false := by
  have h1 := tl_ex12 hR h
  have h2 := tl_ex13 hR h
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [tl_symm hR]; exact h1
  · rw [tl_symm hR]; exact h2

theorem RI3 (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) :
    ∀ (Y : Type) [Fintype Y] [LinearOrder Y], ∀ᵐ u ∂Measure.pi (fun _ : Y => α),
      ∀ z z' x y : Y, locOf α (u z) = locOf α (u z') → locOf α (u x) ≠ locOf α (u z) →
        locOf α (u y) ≠ locOf α (u z) → locOf α (u x) ≠ locOf α (u y) →
        (psiCol (u z) (u x) (u y) ↔ psiCol (u z') (u x) (u y)) ∧
        (psiCol (u x) (u z) (u y) ↔ psiCol (u x) (u z') (u y)) := by
  intro Y _ _
  have hF3 := p2_ae_imp (fun μ (hμ : IsEdge α μ) => F3loc hν HG μ hμ Y)
  have hF23 := p2_ae_imp (fun κ (hκ : IsEdge α κ) => F23 hν HG κ hκ Y (catPat Y))
  have hPL : ∀ κ : Comp α, ¬ IsEdge α κ → ∀ᵐ u ∂Measure.pi (fun _ : Y => α),
      ∀ a b : Y, locOf α (u a) = Sum.inl κ → locOf α (u b) = Sum.inl κ → u a = u b := by
    intro κ hκ
    obtain ⟨c0, hc0⟩ := PL hν HG κ hκ
    filter_upwards [ae_pi_one α (Y := Y) hc0] with u hu
    intro a b ha hb
    rw [hu a ha, hu b hb]
  have hPL' := p2_ae_imp hPL
  refine p2_pi_of_PT (ν := ν) (catPat Y) ?_
  filter_upwards [HG Y (catPat Y), p2_PT_of_pi (ν := ν) (catPat Y) (p2_ae_NT (α := α) (Y := Y)),
    p2_PT_of_pi (ν := ν) (catPat Y) hF3, p2_PT_of_pi (ν := ν) (catPat Y) hPL', hF23]
    with us hT hN h3 hP h23
  intro z z' x y hzz hx hy hxy
  have hsame : us.1 z = us.1 z' →
      (psiCol (us.1 z) (us.1 x) (us.1 y) ↔ psiCol (us.1 z') (us.1 x) (us.1 y)) ∧
      (psiCol (us.1 x) (us.1 z) (us.1 y) ↔ psiCol (us.1 x) (us.1 z') (us.1 y)) := by
    intro h; rw [h]; exact ⟨Iff.rfl, Iff.rfl⟩
  rcases hL : locOf α (us.1 z) with κ | d
  · by_cases hE : IsEdge α κ
    swap
    · exact hsame (hP κ hE z z' hL (hzz.symm.trans hL))
    by_cases hzz' : z = z'
    · subst hzz'; exact ⟨Iff.rfl, Iff.rfl⟩
    have hz' : locOf α (us.1 z') = Sum.inl κ := hzz.symm.trans hL
    have hxk : locOf α (us.1 x) ≠ Sum.inl κ := hL ▸ hx
    have hyk : locOf α (us.1 y) ≠ Sum.inl κ := hL ▸ hy
    have cA : ∀ w, locOf α (us.1 w) = Sum.inl κ → (psiCol (us.1 w) (us.1 x) (us.1 y) ↔
        psiB (catPat Y).1 us.1 us.2 w x y = true) := fun w hw =>
      (p2_psi_col hN (fun h => hxk (h.symm.trans hw)) (fun h => hyk (h.symm.trans hw)) hxy).symm
    have cB : ∀ w, locOf α (us.1 w) = Sum.inl κ → (psiCol (us.1 x) (us.1 w) (us.1 y) ↔
        psiB (catPat Y).1 us.1 us.2 x w y = true) := fun w hw =>
      (p2_psi_col hN (fun h => hxk (h.trans hw)) hxy (fun h => hyk (h.symm.trans hw))).symm
    have cC : ∀ w, locOf α (us.1 w) = Sum.inl κ → (psiCol (us.1 y) (us.1 w) (us.1 x) ↔
        psiB (catPat Y).1 us.1 us.2 y w x = true) := fun w hw =>
      (p2_psi_col hN (fun h => hyk (h.trans hw)) (Ne.symm hxy) (fun h => hxk (h.symm.trans hw))).symm
    rw [cA z hL, cA z' hz', cB z hL, cB z' hz']
    by_cases bx : belowE α κ (us.1 x)
    · obtain ⟨A, B⟩ := h3 κ hE z x y hL hxk hyk hxy bx
      obtain ⟨A', B'⟩ := h3 κ hE z' x y hz' hxk hyk hxy bx
      by_cases bY : belowE α κ (us.1 y)
      · have r1 := (cA z hL).1 (A bY)
        have r2 := (cA z' hz').1 (A' bY)
        rw [r1, r2, (p2_u1 hT r1).1, (p2_u1 hT r2).1]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have r1 := (cC z hL).1 (B bY)
        have r2 := (cC z' hz').1 (B' bY)
        rw [(p2_u1 hT r1).2.1, (p2_u1 hT r2).2.1, (p2_u1 hT r1).2.2.2, (p2_u1 hT r2).2.2.2]
        exact ⟨Iff.rfl, Iff.rfl⟩
    · by_cases bY : belowE α κ (us.1 y)
      · have r1 := (cB z hL).1 ((h3 κ hE z y x hL hyk hxk (Ne.symm hxy) bY).2 bx)
        have r2 := (cB z' hz').1 ((h3 κ hE z' y x hz' hyk hxk (Ne.symm hxy) bY).2 bx)
        rw [r1, r2, (p2_u1 hT r1).1, (p2_u1 hT r2).1]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have dzx : z ≠ x := by rintro rfl; exact hx rfl
        have dzy : z ≠ y := by rintro rfl; exact hy rfl
        have dz'x : z' ≠ x := by rintro rfl; exact hxk hz'
        have dz'y : z' ≠ y := by rintro rfl; exact hyk hz'
        have dxy : x ≠ y := by rintro rfl; exact hxy rfl
        have key : psiRel (catPat Y).1 us.1 us.2 x z z' ∧ psiRel (catPat Y).1 us.1 us.2 y z z' := by
          rcases om_total (catPat Y).2 (s := us.2) (ρ := rho α κ) hzz' with o | o
          · exact ⟨(h23 κ hE z z' x hzz' dzx dz'x hL hz' hxk o).2 bx,
              (h23 κ hE z z' y hzz' dzy dz'y hL hz' hyk o).2 bY⟩
          · exact ⟨psi_symm.1 ((h23 κ hE z' z x (Ne.symm hzz') dz'x dzx hz' hL hxk o).2 bx),
              psi_symm.1 ((h23 κ hE z' z y (Ne.symm hzz') dz'y dzy hz' hL hyk o).2 bY)⟩
        obtain ⟨e1, e2, -⟩ := swap4 hT (psiB_iff.2 key.1) (psiB_iff.2 key.2) dxy
        rw [e1, e2]
        exact ⟨Iff.rfl, Iff.rfl⟩
  · have h1 := (locOf_inr α hL).1
    have h2 := (locOf_inr α (hzz.symm.trans hL)).1
    exact hsame (h1.symm.trans h2)

noncomputable def colRel {Y : Type} (u : Y → Col) (Rs : Finset Y) : Rs → Rs → Rs → Bool :=
  fun a b c => @decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ psiCol (u a) (u b) (u c)) (Classical.dec _)

theorem colRel_iff {Y : Type} (u : Y → Col) (Rs : Finset Y) (a b c : Rs) :
    colRel u Rs a b c = true ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ psiCol (u a) (u b) (u c)) := by
  simp [colRel]

theorem treeCol (HG : HGen α ν) :
    ∀ (Y : Type) [Fintype Y] [LinearOrder Y], ∀ᵐ u ∂Measure.pi (fun _ : Y => α),
      ∀ Rs : Finset Y, (∀ a ∈ Rs, ∀ b ∈ Rs, a ≠ b → locOf α (u a) ≠ locOf α (u b)) →
        IsTreeRel (colRel u Rs) := by
  intro Y _ _
  refine p2_pi_of_PT (ν := ν) (catPat Y) ?_
  filter_upwards [HG Y (catPat Y), p2_PT_of_pi (ν := ν) (catPat Y) (p2_ae_NT (α := α) (Y := Y))]
    with us hT hN
  intro Rs hRs
  have e : colRel us.1 Rs = fun (a b c : Rs) => psiB (catPat Y).1 us.1 us.2 (a : Y) (b : Y) (c : Y) := by
    funext a b c
    by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · obtain ⟨d1, d2, d3⟩ := hd
      have l1 := hRs a a.2 b b.2 (fun h => d1 (Subtype.ext h))
      have l2 := hRs a a.2 c c.2 (fun h => d2 (Subtype.ext h))
      have l3 := hRs b b.2 c c.2 (fun h => d3 (Subtype.ext h))
      rw [Bool.eq_iff_iff, colRel_iff, p2_psi_col hN l1 l2 l3]
      exact ⟨fun h => h.2.2.2, fun h => ⟨d1, d2, d3, h⟩⟩
    · have hf : colRel us.1 Rs a b c = false := by
        cases h : colRel us.1 Rs a b c
        · rfl
        · exact absurd ((colRel_iff _ _ _ _ _).1 h) (fun h' => hd ⟨h'.1, h'.2.1, h'.2.2.1⟩)
      have hd' : (a : Y) = b ∨ (a : Y) = c ∨ (b : Y) = c := by
        by_contra hc
        push Not at hc
        exact hd ⟨fun h => hc.1 (congrArg Subtype.val h), fun h => hc.2.1 (congrArg Subtype.val h),
          fun h => hc.2.2 (congrArg Subtype.val h)⟩
      rw [hf, hT.2.2.2 _ _ _ hd']
  rw [e]
  exact hT.comap (Function.Embedding.subtype (· ∈ Rs))

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PhyloCSP.BAux
open PhyloCSP PhyloCSP.Template

variable {R : Type} [Fintype R] [LinearOrder R]

def IsClus (Ψ : R → R → R → Bool) (W : Finset R) : Prop :=
  (∃ r, W = {r}) ∨ ∃ a b, a ≠ b ∧ W = clusterOf Ψ a b

structure TplData (Ψ : R → R → R → Bool) where
  B : Template
  vt : Finset R → Fin B.n
  card_le : B.n ≤ 2 * Fintype.card R
  vt_ne : ∀ W, IsClus Ψ W → (vt W).val ≠ 0
  vt_inj : ∀ W W', IsClus Ψ W → IsClus Ψ W' → vt W = vt W' → W = W'
  below_iff : ∀ W W', IsClus Ψ W → IsClus Ψ W' → (B.AtOrBelow (vt W) (vt W') ↔ W' ⊆ W)
  leaf : ∀ (r : R) (w : Fin B.n), B.parent w ≠ some (vt {r})

section Clus
variable {Ψ : R → R → R → Bool}

theorem clus_ne {W : Finset R} (hW : IsClus Ψ W) : W.Nonempty := by
  rcases hW with ⟨r, rfl⟩ | ⟨a, b, -, rfl⟩
  · exact Finset.singleton_nonempty r
  · exact ⟨a, mem_clusterOf_left Ψ a b⟩

theorem clus_sub (hΨ : IsTreeRel Ψ) {W : Finset R} (hW : IsClus Ψ W) {u v : R}
    (hu : u ∈ W) (hv : v ∈ W) (huv : u ≠ v) : clusterOf Ψ u v ⊆ W := by
  rcases hW with ⟨r, rfl⟩ | ⟨a, b, hab, rfl⟩
  · rw [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv
  · exact cl_sub hΨ hab hu hv huv

theorem clus_out (hΨ : IsTreeRel Ψ) {W : Finset R} (hW : IsClus Ψ W) {x y z : R}
    (hx : x ∉ W) (hy : y ∈ W) (hz : z ∈ W) (hyz : y ≠ z) : Ψ x y z = true := by
  have h := fun hm => hx (clus_sub hΨ hW hy hz hyz hm)
  rw [mem_cl] at h
  cases hc : Ψ x y z
  · exact absurd (Or.inr (Or.inr hc)) h
  · rfl

theorem clus_lam (hΨ : IsTreeRel Ψ) {W W' : Finset R}
    (hW : IsClus Ψ W) (hW' : IsClus Ψ W') (h : (W ∩ W').Nonempty) : W ⊆ W' ∨ W' ⊆ W := by
  obtain ⟨z, hz⟩ := h
  rw [Finset.mem_inter] at hz
  by_contra hn
  rw [not_or, Finset.not_subset, Finset.not_subset] at hn
  obtain ⟨⟨x, hxW, hxW'⟩, ⟨y, hyW', hyW⟩⟩ := hn
  have hyz : y ≠ z := by rintro rfl; exact hyW hz.1
  have hxz : x ≠ z := by rintro rfl; exact hxW' hz.2
  have h1 := clus_out hΨ hW' hxW' hyW' hz.2 hyz
  have h2 := clus_out hΨ hW hyW hxW hz.1 hxz
  rw [t_ex12 hΨ h1] at h2; exact absurd h2 (by simp)

open scoped Classical in

noncomputable def cS (Ψ : R → R → R → Bool) : Finset (Finset R) :=
  Finset.univ.filter (IsClus Ψ)

theorem mem_cS {W : Finset R} : W ∈ cS Ψ ↔ IsClus Ψ W := by
  unfold cS; simp

open scoped Classical in

noncomputable def rk (Ψ : R → R → R → Bool) (W : Finset R) : ℕ :=
  ((cS Ψ).filter (fun W' => toColex W < toColex W')).card

theorem rk_lt_of_lt {W W' : Finset R} (hW' : W' ∈ cS Ψ) (h : toColex W < toColex W') :
    rk Ψ W' < rk Ψ W := by
  unfold rk
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨W', ?_, ?_⟩
  · intro V hV; rw [Finset.mem_filter] at hV ⊢; exact ⟨hV.1, h.trans hV.2⟩
  · rw [Finset.mem_filter]; exact ⟨hW', h⟩
  · rw [Finset.mem_filter]; simp

theorem rk_lt_card {W : Finset R} (hW : W ∈ cS Ψ) : rk Ψ W < (cS Ψ).card := by
  unfold rk
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨W, hW, ?_⟩
  · intro V hV; rw [Finset.mem_filter] at hV; exact hV.1
  · rw [Finset.mem_filter]; simp

theorem rk_inj {W W' : Finset R} (hW : W ∈ cS Ψ) (hW' : W' ∈ cS Ψ) (h : rk Ψ W = rk Ψ W') :
    W = W' := by
  rcases lt_trichotomy (toColex W) (toColex W') with h1 | h1 | h1
  · have := rk_lt_of_lt hW' h1; omega
  · exact toColex_inj.1 h1
  · have := rk_lt_of_lt hW h1; omega

theorem rk_surj {i : ℕ} (hi : i < (cS Ψ).card) : ∃ W ∈ cS Ψ, rk Ψ W = i := by
  have hsub : (cS Ψ).image (rk Ψ) ⊆ Finset.range (cS Ψ).card := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨W, hW, rfl⟩ := hj
    exact Finset.mem_range.2 (rk_lt_card hW)
  have hcard : (Finset.range (cS Ψ).card).card ≤ ((cS Ψ).image (rk Ψ)).card := by
    rw [Finset.card_range, Finset.card_image_of_injOn]
    intro W hW W' hW' h; exact rk_inj hW hW' h
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : i ∈ (cS Ψ).image (rk Ψ) := heq ▸ Finset.mem_range.2 hi
  rw [Finset.mem_image] at this
  exact this

theorem rk_ssub {W W' : Finset R} (hW' : W' ∈ cS Ψ) (h : W ⊂ W') : rk Ψ W' < rk Ψ W :=
  rk_lt_of_lt hW' (Finset.Colex.toColex_lt_toColex_of_ssubset h)

abbrev VV (Ψ : R → R → R → Bool) : Type := Fin ((cS Ψ).card + 1)

noncomputable def vt0 (Ψ : R → R → R → Bool) (W : Finset R) : VV Ψ :=
  if h : W ∈ cS Ψ then ⟨rk Ψ W + 1, by have := rk_lt_card h; omega⟩ else 0

theorem vt0_val {W : Finset R} (h : W ∈ cS Ψ) : (vt0 Ψ W).val = rk Ψ W + 1 := by
  simp [vt0, h]

theorem vt0_lt {W W' : Finset R} (hW : W ∈ cS Ψ) (hW' : W' ∈ cS Ψ) (h : W ⊂ W') :
    vt0 Ψ W' < vt0 Ψ W := by
  rw [Fin.lt_def, vt0_val hW, vt0_val hW']
  have := rk_ssub hW' h; omega

open scoped Classical in

noncomputable def clu (Ψ : R → R → R → Bool) (v : VV Ψ) : Finset R :=
  if h : ∃ W, W ∈ cS Ψ ∧ vt0 Ψ W = v then h.choose else ∅

theorem clu_spec {v : VV Ψ} (hv : v.val ≠ 0) : clu Ψ v ∈ cS Ψ ∧ vt0 Ψ (clu Ψ v) = v := by
  have hex : ∃ W, W ∈ cS Ψ ∧ vt0 Ψ W = v := by
    obtain ⟨W, hW, hr⟩ := rk_surj (Ψ := Ψ) (i := v.val - 1) (by have := v.isLt; omega)
    refine ⟨W, hW, Fin.ext ?_⟩
    rw [vt0_val hW]; omega
  rw [clu, dif_pos hex]
  exact hex.choose_spec

theorem clu_vt {W : Finset R} (hW : W ∈ cS Ψ) : clu Ψ (vt0 Ψ W) = W := by
  have hv : (vt0 Ψ W).val ≠ 0 := by rw [vt0_val hW]; omega
  obtain ⟨h1, h2⟩ := clu_spec hv
  apply rk_inj h1 hW
  have := congrArg Fin.val h2
  rw [vt0_val h1, vt0_val hW] at this; omega

open scoped Classical in

noncomputable def up (Ψ : R → R → R → Bool) (v : VV Ψ) : Finset (VV Ψ) :=
  Finset.univ.filter (fun u => u.val = 0 ∨ (u.val ≠ 0 ∧ clu Ψ v ⊂ clu Ψ u))

theorem zero_mem_up (v : VV Ψ) : (0 : VV Ψ) ∈ up Ψ v := by
  unfold up; rw [Finset.mem_filter]; simp

theorem mem_up {v u : VV Ψ} : u ∈ up Ψ v ↔ u.val = 0 ∨ (u.val ≠ 0 ∧ clu Ψ v ⊂ clu Ψ u) := by
  unfold up; rw [Finset.mem_filter]; simp

noncomputable def par (Ψ : R → R → R → Bool) (v : VV Ψ) : Option (VV Ψ) :=
  if v.val = 0 then none else some ((up Ψ v).max' ⟨0, zero_mem_up v⟩)

theorem up_lt {v u : VV Ψ} (hv : v.val ≠ 0) (hu : u ∈ up Ψ v) : u < v := by
  rcases mem_up.1 hu with h | ⟨hu0, hss⟩
  · rw [Fin.lt_def]; omega
  · obtain ⟨hcv, hvv⟩ := clu_spec hv
    obtain ⟨hcu, huu⟩ := clu_spec hu0
    have := vt0_lt hcv hcu hss
    rwa [hvv, huu] at this

theorem par_eq {v : VV Ψ} (hv : v.val ≠ 0) :
    par Ψ v = some ((up Ψ v).max' ⟨0, zero_mem_up v⟩) := by
  rw [par, if_neg hv]

theorem ch_ne {v u : VV Ψ} (h : par Ψ v = some u) : v.val ≠ 0 := by
  intro hv; rw [par, if_pos hv] at h; cases h

theorem ch_up {v u : VV Ψ} (h : par Ψ v = some u) : u ∈ up Ψ v ∧ ∀ w ∈ up Ψ v, w ≤ u := by
  rw [par_eq (ch_ne h)] at h
  obtain rfl := Option.some.inj h
  exact ⟨Finset.max'_mem _ _, fun w hw => Finset.le_max' _ _ hw⟩

theorem ch_lt {v u : VV Ψ} (h : par Ψ v = some u) : u < v := up_lt (ch_ne h) (ch_up h).1

theorem ch_ssub {v u : VV Ψ} (h : par Ψ v = some u) (hu : u.val ≠ 0) : clu Ψ v ⊂ clu Ψ u := by
  rcases mem_up.1 (ch_up h).1 with h' | ⟨_, h'⟩
  · exact absurd h' hu
  · exact h'

theorem ch_le {v u : VV Ψ} (h : par Ψ v = some u) {K : Finset R} (hK : K ∈ cS Ψ)
    (hs : clu Ψ v ⊂ K) : vt0 Ψ K ≤ u := by
  apply (ch_up h).2
  rw [mem_up, clu_vt hK]
  right; exact ⟨by rw [vt0_val hK]; omega, hs⟩

theorem ch_disj (hΨ : IsTreeRel Ψ) {v1 v2 u : VV Ψ} (h1 : par Ψ v1 = some u)
    (h2 : par Ψ v2 = some u) (h12 : v1 ≠ v2) {z : R} (hz1 : z ∈ clu Ψ v1)
    (hz2 : z ∈ clu Ψ v2) : False := by
  have c1 := clu_spec (ch_ne h1)
  have c2 := clu_spec (ch_ne h2)
  have aux : ∀ {w1 w2 : VV Ψ}, par Ψ w1 = some u → par Ψ w2 = some u →
      clu Ψ w1 ⊆ clu Ψ w2 → w1 = w2 := by
    intro w1 w2 g1 g2 hs
    have d1 := clu_spec (ch_ne g1)
    have d2 := clu_spec (ch_ne g2)
    by_cases he : clu Ψ w1 = clu Ψ w2
    · rw [← d1.2, ← d2.2, he]
    · have hss : clu Ψ w1 ⊂ clu Ψ w2 := ssubset_iff_subset_ne.2 ⟨hs, he⟩
      have := ch_le g1 d2.1 hss
      rw [d2.2] at this
      exact absurd (ch_lt g2) (not_lt.2 this)
  rcases clus_lam hΨ (mem_cS.1 c1.1) (mem_cS.1 c2.1) ⟨z, Finset.mem_inter.2 ⟨hz1, hz2⟩⟩ with
    hs | hs
  · exact h12 (aux h1 h2 hs)
  · exact h12 (aux h2 h1 hs).symm

theorem three (hΨ : IsTreeRel Ψ) {v1 v2 v3 u : VV Ψ} (h1 : par Ψ v1 = some u)
    (h2 : par Ψ v2 = some u) (h3 : par Ψ v3 = some u) (h23 : v2 ≠ v3) {a b c : R}
    (ha : a ∈ clu Ψ v1) (hb : b ∈ clu Ψ v2) (hc : c ∈ clu Ψ v3) (h : Ψ a b c = true) :
    False := by
  obtain ⟨hab, hac, hbc⟩ := t_false hΨ h
  have hKc : IsClus Ψ (clusterOf Ψ b c) := Or.inr ⟨b, c, hbc, rfl⟩
  have hK := mem_cS.2 hKc
  have haK : a ∉ clusterOf Ψ b c := by
    rw [mem_cl]; rintro (e | e | e)
    · exact hab e
    · exact hac e
    · rw [h] at e; exact absurd e (by simp)
  have c2 := clu_spec (ch_ne h2)
  rcases clus_lam hΨ (mem_cS.1 c2.1) hKc
      ⟨b, Finset.mem_inter.2 ⟨hb, mem_clusterOf_left Ψ b c⟩⟩ with hs | hs
  · have hss : clu Ψ v2 ⊂ clusterOf Ψ b c :=
      (Finset.ssubset_iff_of_subset hs).2 ⟨c, mem_cl_right b c,
        fun hc2 => ch_disj hΨ h2 h3 h23 hc2 hc⟩
    have hk := ch_le h2 hK hss
    by_cases hu : u.val = 0
    · rw [Fin.le_def, vt0_val hK] at hk; omega
    · have cu := clu_spec hu
      have hbu := (ch_ssub h2 hu).subset hb
      have hcu := (ch_ssub h3 hu).subset hc
      have hau := (ch_ssub h1 hu).subset ha
      have hsub := clus_sub hΨ (mem_cS.1 cu.1) hbu hcu hbc
      have hss2 : clusterOf Ψ b c ⊂ clu Ψ u :=
        (Finset.ssubset_iff_of_subset hsub).2 ⟨a, hau, haK⟩
      have := vt0_lt hK cu.1 hss2
      rw [cu.2] at this
      exact absurd hk (not_le.2 this)
  · exact ch_disj hΨ h2 h3 h23 (hs (mem_cl_right b c)) hc

theorem children_le (hΨ : IsTreeRel Ψ) (u : VV Ψ) :
    (Finset.univ.filter (fun v => par Ψ v = some u)).card ≤ 2 := by
  by_contra hcard
  push Not at hcard
  obtain ⟨v1, h1, v2, h2, v3, h3, h12, h13, h23⟩ := Finset.two_lt_card.1 hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
  obtain ⟨a, ha⟩ := clus_ne (mem_cS.1 (clu_spec (ch_ne h1)).1)
  obtain ⟨b, hb⟩ := clus_ne (mem_cS.1 (clu_spec (ch_ne h2)).1)
  obtain ⟨c, hc⟩ := clus_ne (mem_cS.1 (clu_spec (ch_ne h3)).1)
  have hab : a ≠ b := by rintro rfl; exact ch_disj hΨ h1 h2 h12 ha hb
  have hac : a ≠ c := by rintro rfl; exact ch_disj hΨ h1 h3 h13 ha hc
  have hbc : b ≠ c := by rintro rfl; exact ch_disj hΨ h2 h3 h23 hb hc
  rcases t_out hΨ ⟨hab, hac, hbc⟩ with h | h | h
  · exact three hΨ h1 h2 h3 h23 ha hb hc h
  · exact three hΨ h2 h1 h3 h13 hb ha hc h
  · exact three hΨ h3 h1 h2 h12 hc ha hb h

noncomputable def tplB (Ψ : R → R → R → Bool) (hΨ : IsTreeRel Ψ) : Template where
  n := (cS Ψ).card + 1
  parent := par Ψ
  n_pos := Nat.succ_pos _
  parent_eq_none_iff v := by
    unfold par; split_ifs with h <;> simp [h]
  parent_lt v u h := ch_lt h
  card_children_le u := children_le hΨ u

theorem anc_succ' (B : Template) (k : ℕ) (v : Fin B.n) :
    B.anc (k + 1) v = (B.parent v).bind (B.anc k) := by
  induction k with
  | zero =>
    show B.parent v = (B.parent v).bind (fun w => some w)
    cases B.parent v <;> rfl
  | succ k ih =>
    show (B.anc (k + 1) v).bind B.parent = _
    rw [ih, Option.bind_assoc]; rfl

theorem anc_up (hΨ : IsTreeRel Ψ) (v : VV Ψ) (k : ℕ) :
    ∀ u, (tplB Ψ hΨ).anc k v = some u → u.val = 0 ∨ clu Ψ v ⊆ clu Ψ u := by
  induction k with
  | zero =>
    intro u h
    have : v = u := Option.some.inj h
    subst this; right; exact subset_refl _
  | succ k ih =>
    intro u h
    have h0 : (tplB Ψ hΨ).anc (k + 1) v = ((tplB Ψ hΨ).anc k v).bind (par Ψ) := rfl
    rcases hw : (tplB Ψ hΨ).anc k v with _ | w
    · rw [h0, hw] at h; cases h
    · have h' : par Ψ w = some u := by rw [h0, hw] at h; exact h
      rcases ih w hw with e | e
      · exact absurd e (ch_ne h')
      · rcases mem_up.1 (ch_up h').1 with e2 | ⟨_, e2⟩
        · left; exact e2
        · right; exact e.trans e2.subset

theorem anc_down (hΨ : IsTreeRel Ψ) (m : ℕ) : ∀ (v u : VV Ψ), v.val = m → v.val ≠ 0 →
    u.val ≠ 0 → clu Ψ v ⊆ clu Ψ u → ∃ k, k ≤ v.val ∧ (tplB Ψ hΨ).anc k v = some u := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro v u hm hv hu hsub
  have cv := clu_spec hv
  have cu := clu_spec hu
  by_cases he : clu Ψ v = clu Ψ u
  · refine ⟨0, Nat.zero_le _, ?_⟩
    show some v = some u
    rw [← cv.2, ← cu.2, he]
  · have hss : clu Ψ v ⊂ clu Ψ u := ssubset_iff_subset_ne.2 ⟨hsub, he⟩
    have hu_up : u ∈ up Ψ v := mem_up.2 (Or.inr ⟨hu, hss⟩)
    have hpar := par_eq hv
    set p := (up Ψ v).max' ⟨0, zero_mem_up v⟩ with hp
    have hup : u ≤ p := Finset.le_max' _ _ hu_up
    have hp0 : p.val ≠ 0 := by rw [Fin.le_def] at hup; omega
    have hpv : p.val < v.val := Fin.lt_def.1 (ch_lt hpar)
    have hsp : clu Ψ v ⊂ clu Ψ p := ch_ssub hpar hp0
    have cp := clu_spec hp0
    obtain ⟨z, hz⟩ := clus_ne (mem_cS.1 cv.1)
    have hpu : clu Ψ p ⊆ clu Ψ u := by
      rcases clus_lam hΨ (mem_cS.1 cp.1) (mem_cS.1 cu.1)
          ⟨z, Finset.mem_inter.2 ⟨hsp.subset hz, hsub hz⟩⟩ with h | h
      · exact h
      · by_cases he2 : clu Ψ u = clu Ψ p
        · rw [he2]
        · exfalso
          have := vt0_lt cu.1 cp.1 (ssubset_iff_subset_ne.2 ⟨h, he2⟩)
          rw [cu.2, cp.2] at this
          exact absurd hup (not_le.2 this)
    obtain ⟨k, hk, hanc⟩ := ih p.val (hm ▸ hpv) p u rfl hp0 hu hpu
    refine ⟨k + 1, by omega, ?_⟩
    refine (anc_succ' (tplB Ψ hΨ) k v).trans ?_
    show (par Ψ v).bind _ = _
    rw [hpar]; exact hanc

noncomputable def mn (r0 : R) (W : Finset R) : R := if h : W.Nonempty then W.min' h else r0

theorem mn_mem {r0 : R} {W : Finset R} (h : W.Nonempty) : mn r0 W ∈ W := by
  rw [mn, dif_pos h]; exact Finset.min'_mem _ _

theorem mn_le {r0 : R} {W : Finset R} {y : R} (hy : y ∈ W) : mn r0 W ≤ y := by
  rw [mn, dif_pos ⟨y, hy⟩]; exact Finset.min'_le _ _ hy

noncomputable def fF (Ψ : R → R → R → Bool) (r0 : R) (W : Finset R) : Finset R :=
  W.filter (fun x => x ≠ mn r0 W ∧ clusterOf Ψ (mn r0 W) x = W)

noncomputable def fx (Ψ : R → R → R → Bool) (r0 : R) (W : Finset R) : R :=
  if h : (fF Ψ r0 W).Nonempty then (fF Ψ r0 W).min' h else r0

theorem fF_ne (hΨ : IsTreeRel Ψ) (r0 : R) {W : Finset R} (hW : IsClus Ψ W)
    (hns : ¬ ∃ r, W = {r}) : (fF Ψ r0 W).Nonempty := by
  rcases hW with hs | ⟨a, b, hab, rfl⟩
  · exact absurd hs hns
  have hne : (clusterOf Ψ a b).Nonempty := ⟨a, mem_clusterOf_left Ψ a b⟩
  have hμ := mn_mem (r0 := r0) hne
  set μ := mn r0 (clusterOf Ψ a b) with hμdef
  have key : ∀ x, x ∈ clusterOf Ψ a b → x ≠ μ → clusterOf Ψ μ x = clusterOf Ψ a b →
      (fF Ψ r0 (clusterOf Ψ a b)).Nonempty := by
    intro x hx hxμ hcl
    refine ⟨x, ?_⟩
    unfold fF; rw [Finset.mem_filter]; exact ⟨hx, hxμ, hcl⟩
  by_cases hμa : μ = a
  · refine key b (mem_cl_right a b) (by rw [hμa]; exact Ne.symm hab) ?_
    rw [hμa]
  by_cases hμb : μ = b
  · refine key a (mem_clusterOf_left Ψ a b) (by rw [hμb]; exact hab) ?_
    rw [hμb, cl_symm hΨ]
  have hf : Ψ μ a b = false := by
    rcases mem_cl.1 hμ with e | e | e
    · exact absurd e hμa
    · exact absurd e hμb
    · exact e
  rcases t_out hΨ ⟨hμa, hμb, hab⟩ with e | e | e
  · rw [hf] at e; exact absurd e (by simp)
  · refine key a (mem_clusterOf_left Ψ a b) (Ne.symm hμa) ?_
    rw [cl_symm hΨ μ a, cl_eq_of_out hΨ e]
  · refine key b (mem_cl_right a b) (Ne.symm hμb) ?_
    rw [cl_symm hΨ μ b, cl_eq_of_out hΨ e, cl_symm hΨ b a]

theorem fx_spec (hΨ : IsTreeRel Ψ) (r0 : R) {W : Finset R} (hW : IsClus Ψ W)
    (hns : ¬ ∃ r, W = {r}) :
    fx Ψ r0 W ∈ W ∧ fx Ψ r0 W ≠ mn r0 W ∧ clusterOf Ψ (mn r0 W) (fx Ψ r0 W) = W ∧
      ∀ y ∈ W, y ≠ mn r0 W → clusterOf Ψ (mn r0 W) y = W → fx Ψ r0 W ≤ y := by
  have hne := fF_ne hΨ r0 hW hns
  have hm := Finset.min'_mem _ hne
  rw [fx, dif_pos hne]
  unfold fF at hm; rw [Finset.mem_filter] at hm
  refine ⟨hm.1, hm.2.1, hm.2.2, fun y hy h1 h2 => Finset.min'_le _ _ ?_⟩
  unfold fF; rw [Finset.mem_filter]; exact ⟨hy, h1, h2⟩

theorem fx_aux (hΨ : IsTreeRel Ψ) (r0 : R) {W W' : Finset R} (hW : IsClus Ψ W)
    (hW' : IsClus Ψ W') (hns : ¬ ∃ r, W = {r}) (hns' : ¬ ∃ r, W' = {r}) (hss : W ⊂ W')
    (heq : fx Ψ r0 W = fx Ψ r0 W') : False := by
  obtain ⟨hx, hxμ, hcl, -⟩ := fx_spec hΨ r0 hW hns
  obtain ⟨hx', hxμ', hcl', hmin'⟩ := fx_spec hΨ r0 hW' hns'
  rw [← heq] at hxμ' hcl' hmin'
  have hμ'W : mn r0 W' ∉ W := by
    intro hm
    have := clus_sub hΨ hW hm hx (Ne.symm hxμ')
    rw [hcl'] at this
    exact hss.2 this
  have hμW := mn_mem (r0 := r0) (clus_ne hW)
  have hout := clus_out hΨ hW hμ'W hμW hx (Ne.symm hxμ)
  have h1 : clusterOf Ψ (mn r0 W') (mn r0 W) = W' := by rw [cl_eq_of_out hΨ hout, hcl']
  have h2 := hmin' (mn r0 W) (hss.subset hμW) (fun e => hμ'W (e ▸ hμW)) h1
  have h3 := mn_le (r0 := r0) hx
  exact hxμ (le_antisymm h2 h3)

theorem card_cS (hΨ : IsTreeRel Ψ) [Nonempty R] : (cS Ψ).card + 1 ≤ 2 * Fintype.card R := by
  classical
  set r0 : R := Finset.univ.min' Finset.univ_nonempty with hr0
  rw [← Finset.card_filter_add_card_filter_not (s := cS Ψ) (fun W => ∃ r, W = {r})]
  have hs : ((cS Ψ).filter (fun W => ∃ r, W = {r})).card ≤ Fintype.card R := by
    rw [← Finset.card_univ]
    calc _ ≤ ((Finset.univ : Finset R).image (fun r => ({r} : Finset R))).card := by
          apply Finset.card_le_card
          intro W hW
          rw [Finset.mem_filter] at hW
          obtain ⟨r, rfl⟩ := hW.2
          exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩
      _ ≤ _ := Finset.card_image_le
  have hn : ((cS Ψ).filter (fun W => ¬ ∃ r, W = {r})).card ≤
      ((Finset.univ : Finset R).erase r0).card := by
    apply Finset.card_le_card_of_injOn (fx Ψ r0)
    · intro W hW
      rw [Finset.mem_coe, Finset.mem_filter, mem_cS] at hW
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro e
      obtain ⟨hx, hxμ, -, -⟩ := fx_spec hΨ r0 hW.1 hW.2
      apply hxμ
      apply le_antisymm _ (mn_le hx)
      rw [e]
      exact Finset.min'_le _ _ (Finset.mem_univ _)
    · intro W hW W' hW' h
      rw [Finset.mem_coe, Finset.mem_filter, mem_cS] at hW hW'
      obtain ⟨hx, -, -, -⟩ := fx_spec hΨ r0 hW.1 hW.2
      obtain ⟨hx', -, -, -⟩ := fx_spec hΨ r0 hW'.1 hW'.2
      have hx2 : fx Ψ r0 W ∈ W' := by rw [h]; exact hx'
      by_contra hne
      rcases clus_lam hΨ hW.1 hW'.1 ⟨_, Finset.mem_inter.2 ⟨hx, hx2⟩⟩ with hs | hs
      · exact fx_aux hΨ r0 hW.1 hW'.1 hW.2 hW'.2 (ssubset_iff_subset_ne.2 ⟨hs, hne⟩) h
      · exact fx_aux hΨ r0 hW'.1 hW.1 hW'.2 hW.2
          (ssubset_iff_subset_ne.2 ⟨hs, Ne.symm hne⟩) h.symm
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hn
  have : 0 < Fintype.card R := Fintype.card_pos
  omega

end Clus

theorem tpl_exists (Ψ : R → R → R → Bool) (hΨ : IsTreeRel Ψ) [Nonempty R] :
    Nonempty (TplData Ψ) := by
  refine ⟨⟨tplB Ψ hΨ, vt0 Ψ, card_cS hΨ, ?_, ?_, ?_, ?_⟩⟩
  · intro W hW
    show (vt0 Ψ W).val ≠ 0
    rw [vt0_val (mem_cS.2 hW)]; omega
  · intro W W' hW hW' h
    rw [← clu_vt (mem_cS.2 hW), ← clu_vt (mem_cS.2 hW')]
    exact congrArg (clu Ψ) h
  · intro W W' hW hW'
    have h1 := mem_cS.2 hW
    have h2 := mem_cS.2 hW'
    constructor
    · rintro ⟨k, hk⟩
      rcases anc_up hΨ (vt0 Ψ W') k (vt0 Ψ W) hk with e | e
      · rw [vt0_val h1] at e; omega
      · rwa [clu_vt h1, clu_vt h2] at e
    · intro h
      obtain ⟨k, hk, hanc⟩ := anc_down hΨ _ (vt0 Ψ W') (vt0 Ψ W) rfl
        (by rw [vt0_val h2]; omega) (by rw [vt0_val h1]; omega)
        (by rw [clu_vt h1, clu_vt h2]; exact h)
      exact ⟨⟨k, by have := (vt0 Ψ W').isLt; show k < (cS Ψ).card + 1; omega⟩, hanc⟩
  · intro r w h
    have h' : par Ψ w = some (vt0 Ψ {r}) := h
    have hr : ({r} : Finset R) ∈ cS Ψ := mem_cS.2 (Or.inl ⟨r, rfl⟩)
    have hs := ch_ssub h' (by rw [vt0_val hr]; omega)
    rw [clu_vt hr, Finset.ssubset_singleton_iff] at hs
    have := clus_ne (mem_cS.1 (clu_spec (ch_ne h')).1)
    rw [hs] at this
    exact Finset.not_nonempty_empty this

theorem clus_laminar {Ψ : R → R → R → Bool} (hΨ : IsTreeRel Ψ) {W W' : Finset R}
    (hW : IsClus Ψ W) (hW' : IsClus Ψ W') (h : (W ∩ W').Nonempty) : W ⊆ W' ∨ W' ⊆ W :=
  clus_lam hΨ hW hW' h

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PhyloCSP.BTAux
open PhyloCSP PhyloCSP.Template

section Tree
variable {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool}

theorem mem_cl {a b z : X} : z ∈ clusterOf C a b ↔ (z = a ∨ z = b ∨ C z a b = false) := by
  simp [clusterOf]

theorem mem_cl_right (a b : X) : b ∈ clusterOf C a b := by simp [clusterOf]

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

theorem cl_symm (hT : IsTreeRel C) (a b : X) : clusterOf C a b = clusterOf C b a := by
  ext z; simp only [mem_cl, t_symm hT z a b]; tauto

theorem i0 (hT : IsTreeRel C) {z a b w : X} (hz : C z a b = true) (hw : w ∈ clusterOf C a b)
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

theorem cl_sub (hT : IsTreeRel C) {a b u v : X} (hab : a ≠ b) (hu : u ∈ clusterOf C a b)
    (hv : v ∈ clusterOf C a b) (huv : u ≠ v) : clusterOf C u v ⊆ clusterOf C a b := by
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
    clusterOf C x y = clusterOf C x z := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hy : y ∈ clusterOf C x z := mem_cl.2 (Or.inr (Or.inr (t_ex12 hT h)))
  have hz : z ∈ clusterOf C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  apply subset_antisymm
  · exact cl_sub hT hxz (mem_clusterOf_left C x z) hy hxy
  · exact cl_sub hT hxy (mem_clusterOf_left C x y) hz hxz

theorem cl_ssub_of_out (hT : IsTreeRel C) {x y z : X} (h : C x y z = true) :
    clusterOf C y z ⊆ clusterOf C x y ∧ clusterOf C y z ≠ clusterOf C x y := by
  obtain ⟨hxy, hxz, hyz⟩ := t_false hT h
  have hz : z ∈ clusterOf C x y := mem_cl.2 (Or.inr (Or.inr (t_ex13 hT h)))
  refine ⟨cl_sub hT hxy (mem_cl_right x y) hz hyz, ?_⟩
  intro he
  have : x ∈ clusterOf C y z := he ▸ mem_clusterOf_left C x y
  rcases mem_cl.1 this with h' | h' | h'
  · exact hxy h'
  · exact hxz h'
  · rw [h] at h'; exact absurd h' (by simp)

def SS (C : X → X → X → Bool) (K : Finset X) (x y : X) : Prop :=
  x = y ∨ clusterOf C x y ≠ K

instance (C : X → X → X → Bool) (K : Finset X) (x y : X) : Decidable (SS C K x y) := by
  unfold SS; infer_instance

theorem ss_symm (hT : IsTreeRel C) {K : Finset X} {x y : X} : SS C K x y ↔ SS C K y x := by
  unfold SS; rw [cl_symm hT x y]; constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h

theorem ss_trans (hT : IsTreeRel C) {K : Finset X} (hK : ∃ a b, a ≠ b ∧ K = clusterOf C a b)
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
  have h1 : clusterOf C x y ≠ clusterOf C a b := h1.resolve_left hxy
  have h2 : clusterOf C y z ≠ clusterOf C a b := h2.resolve_left hyz
  right
  intro h3
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · exact h1 ((cl_eq_of_out hT h).trans h3)
  · have e1 := cl_ssub_of_out hT h
    have e2 : clusterOf C y x ⊆ clusterOf C a b := cl_sub hT hab hy hx (Ne.symm hxy)
    exact e1.2 (subset_antisymm e1.1 (h3 ▸ e2))
  · have e := cl_eq_of_out hT h
    rw [cl_symm hT z x, h3, cl_symm hT z y] at e
    exact h2 e.symm

theorem ss_two (hT : IsTreeRel C) {K : Finset X} {x y z : X} :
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

theorem ss_xor (hT : IsTreeRel C) {K : Finset X} (hK : ∃ a b, a ≠ b ∧ K = clusterOf C a b)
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

theorem oms_iff (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) :
    OnMinSide C x y ↔
      SS C (clusterOf C x y) x ((clusterOf C x y).min' ⟨x, mem_clusterOf_left C x y⟩) := by
  have hm := Finset.min'_mem (clusterOf C x y) ⟨x, mem_clusterOf_left C x y⟩
  unfold OnMinSide SS
  generalize (clusterOf C x y).min' ⟨x, mem_clusterOf_left C x y⟩ = m at hm ⊢
  by_cases hxm : x = m
  · simp [hxm]
  by_cases hym : y = m
  · subst hym; simp [hxm]
  have hmf : C m x y = false := by
    rcases mem_cl.1 hm with h | h | h
    · exact absurd h.symm hxm
    · exact absurd h.symm hym
    · exact h
  simp only [hxm, false_or, hym, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h
    have := (cl_ssub_of_out hT h).2
    rwa [cl_symm hT y x] at this
  · intro h
    rcases t_out hT ⟨hxy, hxm, hym⟩ with h' | h' | h'
    · exact absurd (cl_eq_of_out hT h').symm h
    · exact h'
    · rw [hmf] at h'; exact absurd h' (by simp)

theorem oms_iff' (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) (K : Finset X)
    (hK : clusterOf C x y = K) (hne : K.Nonempty) :
    OnMinSide C x y ↔ SS C K x (K.min' hne) := by
  subst hK; exact oms_iff hT hxy

theorem intnode_ne (K : IntNode C) : K.1.Nonempty := by
  obtain ⟨a, b, _, h⟩ := K.2
  exact ⟨a, h ▸ mem_clusterOf_left C a b⟩

theorem not_ss_self (hT : IsTreeRel C) {x y : X} (hxy : x ≠ y) :
    ¬ SS C (clusterOf C x y) x y := by
  unfold SS; push Not; exact ⟨hxy, rfl⟩

theorem cb_swap (hT : IsTreeRel C) (s : IntNode C → Bool) {x y : X} (hxy : x ≠ y) :
    CatBefore C s y x ↔ ¬ CatBefore C s x y := by
  have hK : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
  have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
  have h1 := oms_iff' hT hxy (clusterOf C x y) rfl hne
  have h2 := oms_iff' hT (Ne.symm hxy) (clusterOf C x y) (cl_symm hT y x) hne
  have hm := Finset.min'_mem _ hne
  have h4 := ss_xor hT hK (mem_cl_right x y) (mem_clusterOf_left C x y) hm
  have h3 : ¬ SS C (clusterOf C x y) y x := fun h => not_ss_self hT hxy ((ss_symm hT).1 h)
  have hs : s ⟨clusterOf C y x, y, x, Ne.symm hxy, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
    congrArg s (Subtype.ext (cl_symm hT y x))
  unfold CatBefore
  constructor
  · rintro ⟨_, hh⟩ ⟨_, hh'⟩
    rw [hs, h2, h4] at hh
    rw [h1] at hh'
    tauto
  · intro hn
    refine ⟨Ne.symm hxy, ?_⟩
    rw [hs, h2, h4]
    have : ¬ (SS C (clusterOf C x y) x ((clusterOf C x y).min' hne) ↔
        s ⟨clusterOf C x y, x, y, hxy, rfl⟩ = true) := fun hh => hn ⟨hxy, by rw [h1]; exact hh⟩
    tauto

theorem cb_total (hT : IsTreeRel C) (s : IntNode C → Bool) {x y : X} (hxy : x ≠ y) :
    CatBefore C s x y ∨ CatBefore C s y x := by
  rw [cb_swap hT s hxy]; tauto

theorem cb_trans (hT : IsTreeRel C) (s : IntNode C → Bool) {x y z : X} :
    CatBefore C s x y → CatBefore C s y z → CatBefore C s x z := by
  rintro ⟨hxy, h1⟩ ⟨hyz, h2⟩
  by_cases hxz : x = z
  · subst hxz
    exact absurd ⟨hxy, h1⟩ ((cb_swap hT s hxy).1 ⟨hyz, h2⟩)
  refine ⟨hxz, ?_⟩
  rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
  · 
    have e := cl_eq_of_out hT h
    have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
    rw [oms_iff' hT hxy _ rfl hne] at h1
    rw [oms_iff' hT hxz _ e.symm hne]
    have hs : s ⟨clusterOf C x z, x, z, hxz, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
      congrArg s (Subtype.ext e.symm)
    rw [hs]; exact h1
  · 
    exfalso
    have e := cl_eq_of_out hT h
    have e' : clusterOf C y z = clusterOf C x y := by rw [← e, cl_symm hT y x]
    have hK : ∃ a b, a ≠ b ∧ clusterOf C x y = clusterOf C a b := ⟨x, y, hxy, rfl⟩
    have hne : (clusterOf C x y).Nonempty := ⟨x, mem_clusterOf_left C x y⟩
    rw [oms_iff' hT hxy _ rfl hne] at h1
    rw [oms_iff' hT hyz _ e' hne] at h2
    have hs : s ⟨clusterOf C y z, y, z, hyz, rfl⟩ = s ⟨clusterOf C x y, x, y, hxy, rfl⟩ :=
      congrArg s (Subtype.ext e')
    rw [hs] at h2
    have hm := Finset.min'_mem _ hne
    have h4 := ss_xor hT hK (mem_cl_right x y) (mem_clusterOf_left C x y) hm
    have h3 : ¬ SS C (clusterOf C x y) y x := fun h => not_ss_self hT hxy ((ss_symm hT).1 h)
    rw [h4] at h2
    tauto
  · 
    have e := cl_eq_of_out hT h
    have e' : clusterOf C y z = clusterOf C x z := by
      rw [cl_symm hT y z, ← e, cl_symm hT z x]
    have hK : ∃ a b, a ≠ b ∧ clusterOf C x z = clusterOf C a b := ⟨x, z, hxz, rfl⟩
    have hne : (clusterOf C x z).Nonempty := ⟨x, mem_clusterOf_left C x z⟩
    rw [oms_iff' hT hyz _ e' hne] at h2
    rw [oms_iff' hT hxz _ rfl hne]
    have hs : s ⟨clusterOf C y z, y, z, hyz, rfl⟩ = s ⟨clusterOf C x z, x, z, hxz, rfl⟩ :=
      congrArg s (Subtype.ext e')
    rw [hs] at h2
    have hm := Finset.min'_mem _ hne
    have hy : y ∈ clusterOf C x z := e' ▸ mem_clusterOf_left C y z
    have h4 := ss_xor hT hK (mem_clusterOf_left C x z) hy hm
    have h3 : SS C (clusterOf C x z) x y := by
      right
      have := (cl_ssub_of_out hT h).2
      rwa [cl_symm hT z x] at this
    rw [h4]
    simp only [h3, true_iff]
    exact h2

end Tree

section Tmpl
variable (B : Template)

theorem anc_add (j k : ℕ) (v : Fin B.n) : B.anc (j + k) v = (B.anc k v).bind (B.anc j) := by
  induction j with
  | zero =>
    rw [Nat.zero_add]
    cases B.anc k v <;> rfl
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [Template.anc, ih, Option.bind_assoc]

theorem anc_le {k : ℕ} {v w : Fin B.n} (h : B.anc k v = some w) : w.val + k ≤ v.val := by
  induction k generalizing w with
  | zero =>
    simp only [Template.anc, Option.some.injEq] at h
    subst h; simp
  | succ k ih =>
    simp only [Template.anc] at h
    cases hk : B.anc k v with
    | none => rw [hk] at h; simp at h
    | some u =>
      rw [hk] at h
      have h' : B.parent u = some w := by simpa using h
      have h2 : w.val < u.val := B.parent_lt u w h'
      have := ih hk
      omega

theorem aob_iff {w v : Fin B.n} : B.AtOrBelow w v ↔ ∃ k : ℕ, B.anc k v = some w := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have := anc_le B hk
    have := v.isLt
    exact ⟨⟨k, by omega⟩, hk⟩

theorem aob_refl (w : Fin B.n) : B.AtOrBelow w w := (aob_iff B).2 ⟨0, rfl⟩

theorem aob_trans {a b c : Fin B.n} (h1 : B.AtOrBelow a b) (h2 : B.AtOrBelow b c) :
    B.AtOrBelow a c := by
  obtain ⟨j, hj⟩ := (aob_iff B).1 h1
  obtain ⟨k, hk⟩ := (aob_iff B).1 h2
  exact (aob_iff B).2 ⟨j + k, by rw [anc_add, hk]; exact hj⟩

theorem aob_le {a b : Fin B.n} (h : B.AtOrBelow a b) : a.val ≤ b.val := by
  obtain ⟨k, hk⟩ := (aob_iff B).1 h; have := anc_le B hk; omega

theorem aob_antisymm {a b : Fin B.n} (h1 : B.AtOrBelow a b) (h2 : B.AtOrBelow b a) : a = b :=
  Fin.ext (le_antisymm (aob_le B h1) (aob_le B h2))

theorem aob_comp {a b v : Fin B.n} (h1 : B.AtOrBelow a v) (h2 : B.AtOrBelow b v) :
    B.AtOrBelow a b ∨ B.AtOrBelow b a := by
  obtain ⟨j, hj⟩ := (aob_iff B).1 h1
  obtain ⟨k, hk⟩ := (aob_iff B).1 h2
  rcases le_total j k with hjk | hjk
  · right; refine (aob_iff B).2 ⟨k - j, ?_⟩
    have := anc_add B (k - j) j v
    rw [show k - j + j = k by omega, hk, hj] at this
    exact this.symm
  · left; refine (aob_iff B).2 ⟨j - k, ?_⟩
    have := anc_add B (j - k) k v
    rw [show j - k + k = j by omega, hk, hj] at this
    exact this.symm

theorem anc_one (v : Fin B.n) : B.anc 1 v = B.parent v := rfl

theorem aob_root : ∀ (m : ℕ) (v : Fin B.n), v.val = m → B.AtOrBelow ⟨0, B.n_pos⟩ v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    cases hp : B.parent v with
    | none =>
      have h0 := (B.parent_eq_none_iff v).1 hp
      have : v = ⟨0, B.n_pos⟩ := Fin.ext h0
      subst this; exact aob_refl B _
    | some u =>
      have hu : u.val < v.val := B.parent_lt v u hp
      obtain ⟨k, hk⟩ := (aob_iff B).1 (ih u.val (by omega) u rfl)
      refine (aob_iff B).2 ⟨k + 1, ?_⟩
      rw [anc_add, anc_one, hp]; exact hk

theorem aob_child {w v : Fin B.n} (h : B.AtOrBelow w v) (hne : v ≠ w) :
    ∃ c, B.parent c = some w ∧ B.AtOrBelow c v := by
  obtain ⟨k, hk⟩ := (aob_iff B).1 h
  cases k with
  | zero => simp only [Template.anc, Option.some.injEq] at hk; exact absurd hk hne
  | succ k =>
    simp only [Template.anc] at hk
    cases hc : B.anc k v with
    | none => rw [hc] at hk; simp at hk
    | some c =>
      rw [hc] at hk
      exact ⟨c, by simpa using hk, (aob_iff B).2 ⟨k, hc⟩⟩

theorem aob_strict_parent {a b w : Fin B.n} (h : B.AtOrBelow a b) (hab : a ≠ b)
    (hb : B.parent b = some w) : B.AtOrBelow a w := by
  obtain ⟨k, hk⟩ := (aob_iff B).1 h
  cases k with
  | zero => simp only [Template.anc, Option.some.injEq] at hk; exact absurd hk.symm hab
  | succ k =>
    rw [anc_add B k 1, anc_one, hb] at hk
    exact (aob_iff B).2 ⟨k, hk⟩

theorem aob_leaf (u : B.Leaf) {v : Fin B.n} (h : B.AtOrBelow u.1 v) : v = u.1 := by
  by_contra hne
  obtain ⟨c, hc, -⟩ := aob_child B h hne
  exact u.2 c hc

theorem sib {w c1 c2 v : Fin B.n} (h1 : B.parent c1 = some w) (h2 : B.parent c2 = some w)
    (hne : c1 ≠ c2) (hv1 : B.AtOrBelow c1 v) (hv2 : B.AtOrBelow c2 v) : False := by
  rcases aob_comp B hv1 hv2 with h | h
  · have := aob_le B (aob_strict_parent B h hne h2)
    have h' : w.val < c1.val := B.parent_lt c1 w h1
    omega
  · have := aob_le B (aob_strict_parent B h (Ne.symm hne) h1)
    have h' : w.val < c2.val := B.parent_lt c2 w h2
    omega

theorem ne_root_of_parent {v w : Fin B.n} (h : B.parent v = some w) : v.val ≠ 0 := by
  intro h0
  have := (B.parent_eq_none_iff v).2 h0
  rw [this] at h; simp at h

end Tmpl

section Bel
variable {X : Type} [Fintype X] [LinearOrder X] (B : Template) {C : X → X → X → Bool}
  (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool)

def home : B.Loc → Fin B.n := Sum.elim (fun u => u.1) (fun e => e.1)

def BelowP (w : Fin B.n) : Finset X :=
  Finset.univ.filter (fun x => B.AtOrBelow w (home B (ξ x)))

theorem mem_BelowP {w : Fin B.n} {x : X} :
    x ∈ BelowP B ξ w ↔ B.AtOrBelow w (home B (ξ x)) := by
  simp [BelowP]

theorem mem_Below {w : Fin B.n} {x : X} :
    x ∈ Below B ξ w ↔
      B.AtOrBelow w (home B (ξ x)) ∧ ∀ e : B.Edge, ξ x = Sum.inr e → e.1 ≠ w := by
  unfold Below
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rcases hq : ξ x with u | e
  · simp [home, locBelow]
  · simp only [locBelow, Sum.elim_inr, decide_eq_true_eq, home, Sum.inr.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun e' he => he ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2 e rfl, h1⟩

theorem below_sub_P (w : Fin B.n) : Below B ξ w ⊆ BelowP B ξ w := by
  intro x hx
  rw [mem_BelowP]; exact ((mem_Below B ξ).1 hx).1

theorem P_cases {w : Fin B.n} {x : X} (hx : x ∈ BelowP B ξ w) :
    x ∈ Below B ξ w ∨ ∃ e : B.Edge, e.1 = w ∧ ξ x = Sum.inr e := by
  by_cases h : ∃ e : B.Edge, e.1 = w ∧ ξ x = Sum.inr e
  · exact Or.inr h
  · left
    rw [mem_Below]
    refine ⟨(mem_BelowP B ξ).1 hx, fun e he he' => h ⟨e, he', he⟩⟩

theorem P_cases' {e : B.Edge} {x : X} (hx : x ∈ BelowP B ξ e.1) :
    x ∈ Below B ξ e.1 ∨ ξ x = Sum.inr e := by
  rcases P_cases B ξ hx with h | ⟨e', he', h⟩
  · exact Or.inl h
  · right; rw [h, Subtype.ext he']

theorem P_strict {w v : Fin B.n} (h : B.AtOrBelow w v) (hne : v ≠ w) :
    BelowP B ξ v ⊆ Below B ξ w := by
  intro x hx
  rw [mem_BelowP] at hx
  rw [mem_Below]
  refine ⟨aob_trans B h hx, fun e he hew => ?_⟩
  rw [he] at hx
  simp only [home, Sum.elim_inr] at hx
  rw [hew] at hx
  exact hne (aob_antisymm B hx h)

theorem leaf_below (u : B.Leaf) {x : X} : x ∈ Below B ξ u.1 ↔ ξ x = Sum.inl u := by
  rw [mem_Below]
  constructor
  · rintro ⟨h1, h2⟩
    have := aob_leaf B u h1
    rcases hq : ξ x with u' | e
    · rw [hq] at this; simp only [home, Sum.elim_inl] at this
      rw [Subtype.ext this]
    · rw [hq] at this; simp only [home, Sum.elim_inr] at this
      exact absurd this (h2 e hq)
  · intro h
    rw [h]
    exact ⟨aob_refl B _, fun e he => by simp at he⟩

theorem inr_not_below {e : B.Edge} {x : X} (h : ξ x = Sum.inr e) : x ∉ Below B ξ e.1 := by
  rw [mem_Below]; rintro ⟨-, h2⟩; exact h2 e h rfl

theorem inr_mem_P {e : B.Edge} {x : X} (h : ξ x = Sum.inr e) : x ∈ BelowP B ξ e.1 := by
  rw [mem_BelowP, h]; exact aob_refl B _

theorem mem_ES {e : B.Edge} {x' t : X} :
    t ∈ edgeSuffix B C ξ r e x' ↔
      (ξ t = Sum.inr e ∧ (t = x' ∨ CatBefore C (fun v => r v e) x' t)) ∨ t ∈ Below B ξ e.1 := by
  simp only [edgeSuffix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem ES_sub_P (e : B.Edge) (x' : X) : edgeSuffix B C ξ r e x' ⊆ BelowP B ξ e.1 := by
  intro t ht
  rcases (mem_ES B ξ r).1 ht with ⟨h, -⟩ | h
  · exact inr_mem_P B ξ h
  · exact below_sub_P B ξ _ h

theorem below_sub_ES (e : B.Edge) (x' : X) : Below B ξ e.1 ⊆ edgeSuffix B C ξ r e x' :=
  fun t ht => (mem_ES B ξ r).2 (Or.inr ht)

theorem self_ES {e : B.Edge} {t : X} (h : ξ t = Sum.inr e) : t ∈ edgeSuffix B C ξ r e t :=
  (mem_ES B ξ r).2 (Or.inl ⟨h, Or.inl rfl⟩)

theorem after_ES {e : B.Edge} {t s : X} (h : ξ s = Sum.inr e)
    (hc : CatBefore C (fun v => r v e) t s) : s ∈ edgeSuffix B C ξ r e t :=
  (mem_ES B ξ r).2 (Or.inl ⟨h, Or.inr hc⟩)

theorem notin_ES (hT : IsTreeRel C) {e : B.Edge} {a t : X} (h : ξ a = Sum.inr e)
    (hc : CatBefore C (fun v => r v e) a t) : a ∉ edgeSuffix B C ξ r e t := by
  intro ha
  rcases (mem_ES B ξ r).1 ha with ⟨-, h1 | h1⟩ | h1
  · exact hc.1 h1
  · exact (cb_swap hT _ hc.1).1 h1 hc
  · exact inr_not_below B ξ h h1

end Bel

section Main
variable {X : Type} [Fintype X] [LinearOrder X] (B : Template) {C : X → X → X → Bool}
  (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool)

theorem rawOut_symm (hT : IsTreeRel C) {x y z : X} (h : rawOut B C ξ r x y z) :
    rawOut B C ξ r x z y := by
  obtain ⟨hxy, hxz, hyz, h⟩ := h
  refine ⟨hxz, hxy, Ne.symm hyz, ?_⟩
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨e, x', h0, h1, h2, h3⟩ | ⟨u, h1, h2, h3, h4⟩
  · exact Or.inl ⟨w, h2, h1, h3⟩
  · exact Or.inr (Or.inl ⟨e, x', h0, h2, h1, h3⟩)
  · exact Or.inr (Or.inr ⟨u, h1, h3, h2, by rw [t_symm hT]; exact h4⟩)

theorem compat (hT : IsTreeRel C) (x y z w : X)
    (hd : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) (h : rawOut B C ξ r x y z) :
    rawOut B C ξ r x w z ∨ rawOut B C ξ r w y z := by
  obtain ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ := hd
  obtain ⟨-, -, -, h⟩ := h
  rcases h with ⟨v, hy, hz, hx⟩ | ⟨e, x', hx', hy, hz, hx⟩ | ⟨u, hxu, hyu, hzu, hC⟩
  · by_cases hw : w ∈ Below B ξ v
    · exact Or.inl ⟨hxw, hxz, Ne.symm hzw, Or.inl ⟨v, hw, hz, hx⟩⟩
    · exact Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inl ⟨v, hy, hz, hw⟩⟩
  · by_cases hw : w ∈ edgeSuffix B C ξ r e x'
    · exact Or.inl ⟨hxw, hxz, Ne.symm hzw, Or.inr (Or.inl ⟨e, x', hx', hw, hz, hx⟩)⟩
    · exact Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inr (Or.inl ⟨e, x', hx', hy, hz, hw⟩)⟩
  · by_cases hwu : ξ w = Sum.inl u
    · rcases hT.2.2.1 x y z w ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ hC with h' | h'
      · exact Or.inl ⟨hxw, hxz, Ne.symm hzw, Or.inr (Or.inr ⟨u, hxu, hwu, hzu, h'⟩)⟩
      · exact Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inr (Or.inr ⟨u, hwu, hyu, hzu, h'⟩)⟩
    · refine Or.inr ⟨Ne.symm hyw, Ne.symm hzw, hyz, Or.inl ⟨u.1, ?_, ?_, ?_⟩⟩
      · exact (leaf_below B ξ u).2 hyu
      · exact (leaf_below B ξ u).2 hzu
      · rw [leaf_below B ξ u]; exact hwu

def Lc (C : X → X → X → Bool) (u : B.Leaf) (a b : X) : Finset X :=
  Finset.univ.filter (fun t => ξ t = Sum.inl u ∧ t ∈ clusterOf C a b)

theorem mem_Lc {u : B.Leaf} {a b t : X} :
    t ∈ Lc B ξ C u a b ↔ ξ t = Sum.inl u ∧ t ∈ clusterOf C a b := by
  simp [Lc]

theorem Lc_sub (u : B.Leaf) (a b : X) : Lc B ξ C u a b ⊆ Below B ξ u.1 := by
  intro t ht
  rw [leaf_below]; exact ((mem_Lc B ξ).1 ht).1

def IsCl (K : Finset X) : Prop :=
  (∃ w, K = Below B ξ w) ∨ (∃ e x', ξ x' = Sum.inr e ∧ K = edgeSuffix B C ξ r e x') ∨
    (∃ u a b, a ≠ b ∧ K = Lc B ξ C u a b)

theorem toCl (hT : IsTreeRel C) {x y z : X} (h : rawOut B C ξ r x y z) :
    ∃ K, IsCl B ξ r K ∧ y ∈ K ∧ z ∈ K ∧ x ∉ K := by
  obtain ⟨hxy, hxz, hyz, h⟩ := h
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨e, x', h0, h1, h2, h3⟩ | ⟨u, h1, h2, h3, h4⟩
  · exact ⟨_, Or.inl ⟨w, rfl⟩, h1, h2, h3⟩
  · exact ⟨_, Or.inr (Or.inl ⟨e, x', h0, rfl⟩), h1, h2, h3⟩
  · refine ⟨Lc B ξ C u y z, Or.inr (Or.inr ⟨u, y, z, hyz, rfl⟩), ?_, ?_, ?_⟩
    · exact (mem_Lc B ξ).2 ⟨h2, mem_clusterOf_left C y z⟩
    · exact (mem_Lc B ξ).2 ⟨h3, mem_cl_right y z⟩
    · rw [mem_Lc, mem_cl]
      rintro ⟨-, h | h | h⟩
      · exact hxy h
      · exact hxz h
      · rw [h4] at h; exact absurd h (by simp)

theorem cl_rep (hT : IsTreeRel C) {a b t : X} (hab : a ≠ b) (ht : t ∈ clusterOf C a b) :
    ∃ m, m ≠ t ∧ clusterOf C a b = clusterOf C t m := by
  by_cases hta : t = a
  · subst hta; exact ⟨b, Ne.symm hab, rfl⟩
  by_cases htb : t = b
  · subst htb; exact ⟨a, hab, cl_symm hT a t⟩
  have hf : C t a b = false := by
    rcases mem_cl.1 ht with h | h | h
    · exact absurd h hta
    · exact absurd h htb
    · exact h
  rcases t_out hT ⟨hta, htb, hab⟩ with h | h | h
  · rw [hf] at h; exact absurd h (by simp)
  · exact ⟨a, Ne.symm hta, by rw [← cl_eq_of_out hT h, cl_symm hT a t]⟩
  · refine ⟨b, Ne.symm htb, ?_⟩
    have := cl_eq_of_out hT h
    rw [cl_symm hT a b, ← this, cl_symm hT b t]

theorem cl_lam (hT : IsTreeRel C) {a b c d t : X} (hab : a ≠ b) (hcd : c ≠ d)
    (h1 : t ∈ clusterOf C a b) (h2 : t ∈ clusterOf C c d) :
    clusterOf C a b ⊆ clusterOf C c d ∨ clusterOf C c d ⊆ clusterOf C a b := by
  obtain ⟨m, hm, e1⟩ := cl_rep hT hab h1
  obtain ⟨m', hm', e2⟩ := cl_rep hT hcd h2
  rw [e1, e2]
  by_cases hmm : m = m'
  · subst hmm; exact Or.inl subset_rfl
  rcases t_out hT ⟨Ne.symm hm, Ne.symm hm', hmm⟩ with h | h | h
  · exact Or.inl (cl_eq_of_out hT h).le
  · right
    have := (cl_ssub_of_out hT h).1
    rwa [cl_symm hT m t] at this
  · left
    have := (cl_ssub_of_out hT h).1
    rwa [cl_symm hT m' t] at this

theorem es_nest (hT : IsTreeRel C) (e : B.Edge) (x' x'' : X) :
    edgeSuffix B C ξ r e x' ⊆ edgeSuffix B C ξ r e x'' ∨
      edgeSuffix B C ξ r e x'' ⊆ edgeSuffix B C ξ r e x' := by
  have key : ∀ a b : X, CatBefore C (fun v => r v e) a b →
      edgeSuffix B C ξ r e b ⊆ edgeSuffix B C ξ r e a := by
    intro a b hab t ht
    rw [mem_ES] at ht ⊢
    rcases ht with ⟨h1, h2 | h2⟩ | h
    · subst h2; exact Or.inl ⟨h1, Or.inr hab⟩
    · exact Or.inl ⟨h1, Or.inr (cb_trans hT _ hab h2)⟩
    · exact Or.inr h
  by_cases h : x' = x''
  · subst h; exact Or.inl subset_rfl
  rcases cb_total hT (fun v => r v e) h with h' | h'
  · exact Or.inr (key _ _ h')
  · exact Or.inl (key _ _ h')

theorem lam_diff {K1 K2 : Finset X} {w1 w2 : Fin B.n} (h1 : K1 ⊆ BelowP B ξ w1)
    (h2 : K2 ⊆ BelowP B ξ w2) (g1 : (∃ c, B.parent c = some w1) → Below B ξ w1 ⊆ K1)
    (g2 : (∃ c, B.parent c = some w2) → Below B ξ w2 ⊆ K2) {t : X} (ht1 : t ∈ K1)
    (ht2 : t ∈ K2) (hne : w1 ≠ w2) : K1 ⊆ K2 ∨ K2 ⊆ K1 := by
  have a1 := (mem_BelowP B ξ).1 (h1 ht1)
  have a2 := (mem_BelowP B ξ).1 (h2 ht2)
  rcases aob_comp B a1 a2 with h | h
  · right
    obtain ⟨c, hc, -⟩ := aob_child B h (Ne.symm hne)
    exact h2.trans ((P_strict B ξ h (Ne.symm hne)).trans (g1 ⟨c, hc⟩))
  · left
    obtain ⟨c, hc, -⟩ := aob_child B h hne
    exact h1.trans ((P_strict B ξ h hne).trans (g2 ⟨c, hc⟩))

theorem lam (hT : IsTreeRel C) {K1 K2 : Finset X} (hK1 : IsCl B ξ r K1) (hK2 : IsCl B ξ r K2)
    {t : X} (ht1 : t ∈ K1) (ht2 : t ∈ K2) : K1 ⊆ K2 ∨ K2 ⊆ K1 := by
  have lv : ∀ K, IsCl B ξ r K → ∃ w, K ⊆ BelowP B ξ w ∧
      ((∃ c, B.parent c = some w) → Below B ξ w ⊆ K) ∧
      ((∃ w', K = Below B ξ w' ∧ w' = w) ∨
        (∃ e x', ξ x' = Sum.inr e ∧ K = edgeSuffix B C ξ r e x' ∧ e.1 = w) ∨
        (∃ u a b, a ≠ b ∧ K = Lc B ξ C u a b ∧ u.1 = w)) := by
    intro K hK
    rcases hK with ⟨w, rfl⟩ | ⟨e, x', hx', rfl⟩ | ⟨u, a, b, hab, rfl⟩
    · exact ⟨w, below_sub_P B ξ w, fun _ => subset_rfl, Or.inl ⟨w, rfl, rfl⟩⟩
    · exact ⟨e.1, ES_sub_P B ξ r e x', fun _ => below_sub_ES B ξ r e x',
        Or.inr (Or.inl ⟨e, x', hx', rfl, rfl⟩)⟩
    · exact ⟨u.1, (Lc_sub B ξ u a b).trans (below_sub_P B ξ _),
        fun ⟨c, hc⟩ => absurd hc (u.2 c), Or.inr (Or.inr ⟨u, a, b, hab, rfl, rfl⟩)⟩
  obtain ⟨w1, s1, g1, k1⟩ := lv K1 hK1
  obtain ⟨w2, s2, g2, k2⟩ := lv K2 hK2
  by_cases hw : w1 = w2
  swap
  · exact lam_diff B ξ s1 s2 g1 g2 ht1 ht2 hw
  subst hw
  rcases k1 with ⟨v1, rfl, rfl⟩ | ⟨e1, x1, hx1, rfl, he1⟩ | ⟨u1, a1, b1, hab1, rfl, hu1⟩ <;>
  rcases k2 with ⟨v2, rfl, hv2⟩ | ⟨e2, x2, hx2, rfl, he2⟩ | ⟨u2, a2, b2, hab2, rfl, hu2⟩
  · subst hv2; exact Or.inl subset_rfl
  · rw [← he2]; exact Or.inl (below_sub_ES B ξ r e2 x2)
  · rw [← hu2]; exact Or.inr (Lc_sub B ξ u2 a2 b2)
  · subst hv2; rw [← he1]; exact Or.inr (below_sub_ES B ξ r e1 x1)
  · have : e1 = e2 := Subtype.ext (he1.trans he2.symm)
    subst this
    exact es_nest B ξ r hT e1 x1 x2
  · right
    exact (Lc_sub B ξ u2 a2 b2).trans (by rw [hu2, ← he1]; exact below_sub_ES B ξ r e1 x1)
  · subst hv2; rw [← hu1]; exact Or.inl (Lc_sub B ξ u1 a1 b1)
  · left
    exact (Lc_sub B ξ u1 a1 b1).trans (by rw [hu1, ← he2]; exact below_sub_ES B ξ r e2 x2)
  · have : u1 = u2 := Subtype.ext (hu1.trans hu2.symm)
    subst this
    have m1 := ((mem_Lc B ξ).1 ht1).2
    have m2 := ((mem_Lc B ξ).1 ht2).2
    rcases cl_lam hT hab1 hab2 m1 m2 with h | h
    · left; intro s hs
      rw [mem_Lc] at hs ⊢; exact ⟨hs.1, h hs.2⟩
    · right; intro s hs
      rw [mem_Lc] at hs ⊢; exact ⟨hs.1, h hs.2⟩

theorem excl (hT : IsTreeRel C) {a b c : X} (h1 : rawOut B C ξ r a b c)
    (h2 : rawOut B C ξ r b a c) : False := by
  obtain ⟨K1, hK1, hb1, hc1, ha1⟩ := toCl B ξ r hT h1
  obtain ⟨K2, hK2, ha2, hc2, hb2⟩ := toCl B ξ r hT h2
  rcases lam B ξ r hT hK1 hK2 hc1 hc2 with h | h
  · exact hb2 (h hb1)
  · exact ha1 (h ha2)

theorem twoIn (hT : IsTreeRel C) (e : B.Edge) {a b c : X} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (ha : a ∈ BelowP B ξ e.1) (hb : b ∈ BelowP B ξ e.1)
    (hcB : c ∉ Below B ξ e.1)
    (hcS : ∀ t, (t = a ∨ t = b) → ξ t = Sum.inr e → c ∉ edgeSuffix B C ξ r e t) :
    rawOut B C ξ r c a b := by
  refine ⟨hca, hcb, hab, ?_⟩
  rcases P_cases' B ξ ha with ha' | ha' <;> rcases P_cases' B ξ hb with hb' | hb'
  · exact Or.inl ⟨e.1, ha', hb', hcB⟩
  · exact Or.inr (Or.inl ⟨e, b, hb', below_sub_ES B ξ r e b ha', self_ES B ξ r hb',
      hcS b (Or.inr rfl) hb'⟩)
  · exact Or.inr (Or.inl ⟨e, a, ha', self_ES B ξ r ha', below_sub_ES B ξ r e a hb',
      hcS a (Or.inl rfl) ha'⟩)
  · rcases cb_total hT (fun v => r v e) hab with h | h
    · exact Or.inr (Or.inl ⟨e, a, ha', self_ES B ξ r ha', after_ES B ξ r hb' h,
        hcS a (Or.inl rfl) ha'⟩)
    · exact Or.inr (Or.inl ⟨e, b, hb', after_ES B ξ r ha' h, self_ES B ξ r hb',
        hcS b (Or.inr rfl) hb'⟩)

theorem segOut (hT : IsTreeRel C) (e : B.Edge) {m a b : X} (hab : a ≠ b) (hma : m ≠ a)
    (hmb : m ≠ b) (ha : a ∈ BelowP B ξ e.1) (hb : b ∈ BelowP B ξ e.1)
    (hm : ξ m = Sum.inr e) (h1 : ξ a = Sum.inr e → CatBefore C (fun v => r v e) m a)
    (h2 : ξ b = Sum.inr e → CatBefore C (fun v => r v e) m b) : rawOut B C ξ r m a b := by
  refine twoIn B ξ r hT e hab hma hmb ha hb (inr_not_below B ξ hm) ?_
  rintro t (rfl | rfl) ht
  · exact notin_ES B ξ r hT hm (h1 ht)
  · exact notin_ES B ξ r hT hm (h2 ht)

theorem min3 {α : Type} (R : α → α → Prop) (P : α → Prop)
    (htr : ∀ x y z, R x y → R y z → R x z) (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : P a ∨ P b ∨ P c) :
    (P a ∧ (P b → R a b) ∧ (P c → R a c)) ∨ (P b ∧ (P a → R b a) ∧ (P c → R b c)) ∨
      (P c ∧ (P a → R c a) ∧ (P b → R c b)) := by
  rcases htot a b hab with ab | ba
  · rcases htot a c hac with ac | ca
    · by_cases pa : P a
      · exact Or.inl ⟨pa, fun _ => ab, fun _ => ac⟩
      rcases htot b c hbc with bc | cb
      · by_cases pb : P b
        · exact Or.inr (Or.inl ⟨pb, fun h => absurd h pa, fun _ => bc⟩)
        · exact Or.inr (Or.inr ⟨by tauto, fun h => absurd h pa, fun h => absurd h pb⟩)
      · by_cases pc : P c
        · exact Or.inr (Or.inr ⟨pc, fun h => absurd h pa, fun _ => cb⟩)
        · exact Or.inr (Or.inl ⟨by tauto, fun h => absurd h pa, fun h => absurd h pc⟩)
    · 
      by_cases pc : P c
      · exact Or.inr (Or.inr ⟨pc, fun _ => ca, fun _ => htr _ _ _ ca ab⟩)
      by_cases pa : P a
      · exact Or.inl ⟨pa, fun _ => ab, fun h => absurd h pc⟩
      · exact Or.inr (Or.inl ⟨by tauto, fun h => absurd h pa, fun h => absurd h pc⟩)
  · rcases htot b c hbc with bc | cb
    · by_cases pb : P b
      · exact Or.inr (Or.inl ⟨pb, fun _ => ba, fun _ => bc⟩)
      rcases htot a c hac with ac | ca
      · by_cases pa : P a
        · exact Or.inl ⟨pa, fun h => absurd h pb, fun _ => ac⟩
        · exact Or.inr (Or.inr ⟨by tauto, fun h => absurd h pa, fun h => absurd h pb⟩)
      · by_cases pc : P c
        · exact Or.inr (Or.inr ⟨pc, fun _ => ca, fun h => absurd h pb⟩)
        · exact Or.inl ⟨by tauto, fun h => absurd h pb, fun h => absurd h pc⟩
    · 
      by_cases pc : P c
      · exact Or.inr (Or.inr ⟨pc, fun _ => htr _ _ _ cb ba, fun _ => cb⟩)
      by_cases pb : P b
      · exact Or.inr (Or.inl ⟨pb, fun _ => ba, fun h => absurd h pc⟩)
      · exact Or.inl ⟨by tauto, fun h => absurd h pb, fun h => absurd h pc⟩

def Out (a b c : X) : Prop :=
  rawOut B C ξ r a b c ∨ rawOut B C ξ r b a c ∨ rawOut B C ξ r c a b

theorem pairOut (hT : IsTreeRel C) {v w : Fin B.n} (hv : B.parent v = some w) {a b c : X}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (ha : a ∈ BelowP B ξ v) (hb : b ∈ BelowP B ξ v)
    (hc : c ∉ BelowP B ξ v) : rawOut B C ξ r c a b := by
  let e : B.Edge := ⟨v, ne_root_of_parent B hv⟩
  refine twoIn B ξ r hT e hab hca hcb ha hb (fun h => hc (below_sub_P B ξ _ h)) ?_
  intro t _ _ h
  exact hc (ES_sub_P B ξ r e t h)

theorem below_child {w : Fin B.n} (hw : ∃ c, B.parent c = some w) {x : X}
    (hx : x ∈ Below B ξ w) : ∃ c, B.parent c = some w ∧ x ∈ BelowP B ξ c := by
  rw [mem_Below] at hx
  obtain ⟨h1, h2⟩ := hx
  have hne : home B (ξ x) ≠ w := by
    intro heq
    rcases hq : ξ x with u | e
    · rw [hq] at heq; simp only [home, Sum.elim_inl] at heq
      obtain ⟨c, hc⟩ := hw
      exact u.2 c (heq ▸ hc)
    · rw [hq] at heq; simp only [home, Sum.elim_inr] at heq
      exact h2 e hq heq
  obtain ⟨c, hc, hc'⟩ := aob_child B h1 hne
  exact ⟨c, hc, (mem_BelowP B ξ).2 hc'⟩

theorem Q (hT : IsTreeRel C) : ∀ (m : ℕ) (w : Fin B.n), B.n - w.val = m →
    ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → a ∈ BelowP B ξ w → b ∈ BelowP B ξ w →
      c ∈ BelowP B ξ w → Out B ξ r a b c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hm a b c hab hac hbc ha hb hc
  by_cases hS : ∃ e : B.Edge, e.1 = w ∧
      (ξ a = Sum.inr e ∨ ξ b = Sum.inr e ∨ ξ c = Sum.inr e)
  · obtain ⟨e, rfl, he⟩ := hS
    rcases min3 (CatBefore C (fun v => r v e)) (fun t => ξ t = Sum.inr e)
      (fun x y z => cb_trans hT _) (fun x y h => cb_total hT _ h) a b c hab hac hbc he with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl (segOut B ξ r hT e hbc hab hac hb hc h0 h1 h2)
    · exact Or.inr (Or.inl (segOut B ξ r hT e hac (Ne.symm hab) hbc ha hc h0 h1 h2))
    · exact Or.inr (Or.inr (segOut B ξ r hT e hab (Ne.symm hac) (Ne.symm hbc) ha hb h0 h1 h2))
  have hB : ∀ x, x ∈ BelowP B ξ w → (x = a ∨ x = b ∨ x = c) → x ∈ Below B ξ w := by
    intro x hx hx'
    rcases P_cases B ξ hx with h | ⟨e, he, h⟩
    · exact h
    · exfalso; apply hS
      refine ⟨e, he, ?_⟩
      rcases hx' with rfl | rfl | rfl <;> simp [h]
  have ha' := hB a ha (Or.inl rfl)
  have hb' := hB b hb (Or.inr (Or.inl rfl))
  have hc' := hB c hc (Or.inr (Or.inr rfl))
  by_cases hleaf : ∃ ch, B.parent ch = some w
  swap
  · let u : B.Leaf := ⟨w, fun v hv => hleaf ⟨v, hv⟩⟩
    have hua := (leaf_below B ξ u).1 ha'
    have hub := (leaf_below B ξ u).1 hb'
    have huc := (leaf_below B ξ u).1 hc'
    rcases t_out hT ⟨hab, hac, hbc⟩ with h | h | h
    · exact Or.inl ⟨hab, hac, hbc, Or.inr (Or.inr ⟨u, hua, hub, huc, h⟩)⟩
    · exact Or.inr (Or.inl ⟨Ne.symm hab, hbc, hac, Or.inr (Or.inr ⟨u, hub, hua, huc, h⟩)⟩)
    · exact Or.inr (Or.inr ⟨Ne.symm hac, Ne.symm hbc, hab,
        Or.inr (Or.inr ⟨u, huc, hua, hub, h⟩)⟩)
  obtain ⟨ca, hca, hca'⟩ := below_child B ξ hleaf ha'
  obtain ⟨cb, hcb, hcb'⟩ := below_child B ξ hleaf hb'
  obtain ⟨cc, hcc, hcc'⟩ := below_child B ξ hleaf hc'
  have notin : ∀ (c1 c2 : Fin B.n) (x : X), B.parent c1 = some w → B.parent c2 = some w →
      c1 ≠ c2 → x ∈ BelowP B ξ c2 → x ∉ BelowP B ξ c1 := by
    intro c1 c2 x h1 h2 hne hx hx'
    exact sib B h1 h2 hne ((mem_BelowP B ξ).1 hx') ((mem_BelowP B ξ).1 hx)
  by_cases e1 : ca = cb <;> by_cases e2 : ca = cc <;> by_cases e3 : cb = cc
  · subst e1; subst e2
    have hlt : w.val < ca.val := B.parent_lt ca w hca
    exact ih (B.n - ca.val) (by have := ca.isLt; omega) ca rfl a b c hab hac hbc hca' hcb' hcc'
  · exact absurd (e1.symm.trans e2) e3
  · exact absurd (e1.trans e3) e2
  · subst e1
    exact Or.inr (Or.inr (pairOut B ξ r hT hca hab (Ne.symm hac) (Ne.symm hbc) hca' hcb'
      (notin ca cc c hca hcc e2 hcc')))
  · exact absurd (e2.trans e3.symm) e1
  · subst e2
    exact Or.inr (Or.inl (pairOut B ξ r hT hca hac (Ne.symm hab) hbc hca' hcc'
      (notin ca cb b hca hcb e1 hcb')))
  · subst e3
    exact Or.inl (pairOut B ξ r hT hcb hbc hab hac hcb' hcc'
      (notin cb ca a hcb hca (Ne.symm e1) hca'))
  · exfalso
    have hsub : ({ca, cb, cc} : Finset (Fin B.n)) ⊆
        Finset.univ.filter (fun v => B.parent v = some w) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl | rfl <;> assumption
    have h3 : ({ca, cb, cc} : Finset (Fin B.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair e3]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have := Finset.card_le_card hsub
    have := B.card_children_le w
    omega

end Main

end PhyloCSP.BTAux

open PhyloCSP in
theorem PhyloCSP.BTAux.rawOut_tree {X : Type} [Fintype X] [LinearOrder X] (B : Template)
    (C : X → X → X → Bool) (hC : IsTreeRel C) (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool) :
    IsTreeRel (fun a b c => decide (rawOut B C ξ r a b c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z _
    simp only [decide_eq_true_eq]
    exact ⟨PhyloCSP.BTAux.rawOut_symm B ξ r hC, PhyloCSP.BTAux.rawOut_symm B ξ r hC⟩
  · intro x y z ⟨hxy, hxz, hyz⟩
    simp only [decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact PhyloCSP.BTAux.Q B ξ r hC _ ⟨0, B.n_pos⟩ rfl x y z hxy hxz hyz
        ((PhyloCSP.BTAux.mem_BelowP B ξ).2 (PhyloCSP.BTAux.aob_root B _ _ rfl))
        ((PhyloCSP.BTAux.mem_BelowP B ξ).2 (PhyloCSP.BTAux.aob_root B _ _ rfl))
        ((PhyloCSP.BTAux.mem_BelowP B ξ).2 (PhyloCSP.BTAux.aob_root B _ _ rfl))
    · rintro ⟨h1, h2⟩; exact PhyloCSP.BTAux.excl B ξ r hC h1 h2
    · rintro ⟨h1, h2⟩
      exact PhyloCSP.BTAux.excl B ξ r hC (PhyloCSP.BTAux.rawOut_symm B ξ r hC h1) h2
    · rintro ⟨h1, h2⟩
      exact PhyloCSP.BTAux.excl B ξ r hC (PhyloCSP.BTAux.rawOut_symm B ξ r hC h1)
        (PhyloCSP.BTAux.rawOut_symm B ξ r hC h2)
  · intro x y z w hd
    simp only [decide_eq_true_eq]
    exact PhyloCSP.BTAux.compat B ξ r hC x y z w hd
  · intro x y z h
    simp only [decide_eq_false_iff_not]
    rintro ⟨hxy, hxz, hyz, -⟩
    rcases h with h | h | h <;> contradiction

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP PhyloCSP.Template

theorem gg_mp_comp {ι κ β : Type} [Fintype ι] [Fintype κ] [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (g : κ → ι) (hg : Function.Injective g) :
    MeasurePreserving (fun (u : ι → β) (k : κ) => u (g k))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have hm : Measurable (fun (u : ι → β) (k : κ) => u (g k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (g k))
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t : ι → Set β := fun i => if h : ∃ k, g k = i then s h.choose else Set.univ
  have tg : ∀ k, t (g k) = s k := by
    intro k
    have h : ∃ k', g k' = g k := ⟨k, rfl⟩
    simp only [t, dif_pos h]
    rw [hg h.choose_spec]
  have hpre : (fun (u : ι → β) (k : κ) => u (g k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : ∃ k, g k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [tg]; exact h k
      · simp only [t, dif_neg hi, Set.mem_univ]
    · intro h k
      have := h (g k)
      rwa [tg] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  symm
  apply Fintype.prod_of_injective g hg
  · intro i hi
    have hi' : ¬ ∃ k, g k = i := fun ⟨k, hk⟩ => hi ⟨k, hk⟩
    simp only [t, dif_neg hi', measure_univ]
  · intro k; rw [tg]

theorem gg_ae_imp {β ι : Type} [MeasurableSpace β] {μ : Measure β} [Countable ι] {p : ι → Prop}
    {P : ι → β → Prop} (h : ∀ i, p i → ∀ᵐ x ∂μ, P i x) : ∀ᵐ x ∂μ, ∀ i, p i → P i x := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hi : p i
  · filter_upwards [h i hi] with x hx _ using hx
  · exact ae_of_all _ fun x h => (hi h).elim

theorem gg_ae_prop {β : Type} [MeasurableSpace β] {μ : Measure β} {p : Prop} {P : β → Prop}
    (h : p → ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, p → P x := by
  by_cases hi : p
  · filter_upwards [h hi] with x hx _ using hx
  · exact ae_of_all _ fun x h => (hi h).elim

instance gg_countable_pat (S : Finset ℕ) : Countable (Pattern ↥S) := by
  classical
  infer_instance

instance gg_countable_emb (S : Finset ℕ) (N : ℕ) : Countable (↥S ↪ Fin N) := by
  classical
  infer_instance

theorem transfer (α : Measure Col) (ν : Measure St) [IsProbabilityMeasure α]
    [IsProbabilityMeasure ν] (N : ℕ)
    (Q : ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y),
      (Y → Col) → (IntNode T.1 → St) → Prop)
    (hQ : ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (T : Pattern Y),
      ∀ᵐ us ∂PT α ν T, Q Y T us.1 us.2) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin N => α), ∀ (S : Finset ℕ) (T : Pattern ↥S) (I : ↥S ↪ Fin N),
      ∀ᵐ s ∂Measure.pi (fun _ : IntNode T.1 => ν), Q ↥S T (fun x => v (I x)) s := by
  refine ae_all_iff.2 fun S => ae_all_iff.2 fun T => ae_all_iff.2 fun I => ?_
  have h1 := gg_mp_comp α I I.injective
  have h2 := h1.prod (MeasurePreserving.id (Measure.pi fun _ : IntNode T.1 => ν))
  have h3 := h2.quasiMeasurePreserving.ae (hQ ↥S T)
  exact Measure.ae_ae_of_ae_prod h3

structure GoodV (α : Measure Col) (ν : Measure St) {N : ℕ} (v : Fin N → Col) : Prop where
  one : ∀ i, OneComp α (v i)
  tie : ∀ i i', i ≠ i' → ∀ j, v i j = v i' j → IsAtom α (j, v i j)
  dif : ∀ i i', i ≠ i' → (∀ j, ¬ IsAtom α (j, v i j)) → v i ≠ v i'
  leafc : ∀ κ : Comp α, ¬ IsEdge α κ → ∀ i i', locOf α (v i) = Sum.inl κ →
    locOf α (v i') = Sum.inl κ → v i = v i'
  ritest : ∀ κ : Comp α, IsEdge α κ → ∀ x y, locOf α (v x) = locOf α (v y) →
    locOf α (v x) ≠ Sum.inl κ → (belowE α κ (v x) ↔ belowE α κ (v y))
  asym : ∀ κ μ : Comp α, IsEdge α κ → IsEdge α μ → κ ≠ μ → ∀ x y,
    locOf α (v x) = Sum.inl κ → locOf α (v y) = Sum.inl μ →
    ¬ (belowE α μ (v x) ∧ belowE α κ (v y))
  f3 : ∀ μ : Comp α, IsEdge α μ → ∀ z x y, locOf α (v z) = Sum.inl μ →
    locOf α (v x) ≠ Sum.inl μ → locOf α (v y) ≠ Sum.inl μ → locOf α (v x) ≠ locOf α (v y) →
    belowE α μ (v x) →
    (belowE α μ (v y) → psiCol (v z) (v x) (v y)) ∧
    (¬ belowE α μ (v y) → psiCol (v y) (v z) (v x))
  ri3 : ∀ z z' x y, locOf α (v z) = locOf α (v z') → locOf α (v x) ≠ locOf α (v z) →
    locOf α (v y) ≠ locOf α (v z) → locOf α (v x) ≠ locOf α (v y) →
    (psiCol (v z) (v x) (v y) ↔ psiCol (v z') (v x) (v y)) ∧
    (psiCol (v x) (v z) (v y) ↔ psiCol (v x) (v z') (v y))
  tree : ∀ Rs : Finset (Fin N), (∀ a ∈ Rs, ∀ b ∈ Rs, a ≠ b → locOf α (v a) ≠ locOf α (v b)) →
    IsTreeRel (colRel v Rs)
  stTree : ∀ (S : Finset ℕ) (T : Pattern ↥S) (I : ↥S ↪ Fin N),
    ∀ᵐ s ∂Measure.pi (fun _ : IntNode T.1 => ν), IsTreeRel (psiB T.1 (fun x => v (I x)) s)
  stF1 : ∀ κ : Comp α, IsEdge α κ → ∀ (S : Finset ℕ) (T : Pattern ↥S) (I : ↥S ↪ Fin N),
    ∀ᵐ s ∂Measure.pi (fun _ : IntNode T.1 => ν), ∀ x y z : ↥S, x ≠ y → x ≠ z → y ≠ z →
      locOf α (v (I x)) = Sum.inl κ → locOf α (v (I y)) = Sum.inl κ →
      locOf α (v (I z)) = Sum.inl κ →
      Om T.1 s (rho α κ) x y → Om T.1 s (rho α κ) x z → psiRel T.1 (fun x => v (I x)) s x y z
  stF23 : ∀ κ : Comp α, IsEdge α κ → ∀ (S : Finset ℕ) (T : Pattern ↥S) (I : ↥S ↪ Fin N),
    ∀ᵐ s ∂Measure.pi (fun _ : IntNode T.1 => ν), ∀ x y z : ↥S, x ≠ y → x ≠ z → y ≠ z →
      locOf α (v (I x)) = Sum.inl κ → locOf α (v (I y)) = Sum.inl κ →
      locOf α (v (I z)) ≠ Sum.inl κ → Om T.1 s (rho α κ) x y →
      (belowE α κ (v (I z)) → psiRel T.1 (fun x => v (I x)) s x y z) ∧
      (¬ belowE α κ (v (I z)) → psiRel T.1 (fun x => v (I x)) s z x y)

theorem ae_goodV (α : Measure Col) (ν : Measure St) [IsProbabilityMeasure α]
    [IsProbabilityMeasure ν] (hν : ν.map (fun s i => !s i) = ν) (HG : HGen α ν) (N : ℕ) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin N => α), GoodV α ν v := by
  have hone := ae_pi_one (Y := Fin N) α (ae_oneComp α)
  have htie := ae_pi_two (Y := Fin N) (P := fun c d => ∀ j, c j = d j → IsAtom α (j, c j)) α
    (ae_tie_atom α)
  have hdif := ae_pi_two (Y := Fin N) (P := fun c d => (∀ j, ¬ IsAtom α (j, c j)) → c ≠ d) α
    (ae_diffuse_ne α)
  have hleaf : ∀ᵐ v ∂Measure.pi (fun _ : Fin N => α), ∀ κ : Comp α, ∀ hE : ¬ IsEdge α κ,
      ∀ y, locOf α (v y) = Sum.inl κ → v y = (PL hν HG κ hE).choose := by
    refine ae_all_iff.2 fun κ => ?_
    by_cases hE : IsEdge α κ
    · exact ae_of_all _ fun v h => (h hE).elim
    · filter_upwards [ae_pi_one (Y := Fin N) α (PL hν HG κ hE).choose_spec] with v hv _ using hv
  have hri := gg_ae_imp (μ := Measure.pi (fun _ : Fin N => α))
    (fun κ (hE : IsEdge α κ) => RItest hν HG κ hE (Fin N))
  have has := (gg_ae_imp (μ := Measure.pi (fun _ : Fin N => α)) fun κ hκ => gg_ae_imp fun μ hμ => gg_ae_prop fun hne =>
      AS hν HG κ μ hκ hμ hne (Fin N))
  have hf3 := gg_ae_imp (μ := Measure.pi (fun _ : Fin N => α))
    (fun μ (hE : IsEdge α μ) => F3loc hν HG μ hE (Fin N))
  have hri3 := RI3 hν HG (Fin N)
  have htree := treeCol HG (Fin N)
  have hst := transfer α ν N (fun Y _ _ T u s => IsTreeRel (psiB T.1 u s)) HG
  have hF1 := gg_ae_imp (μ := Measure.pi (fun _ : Fin N => α))
    (fun κ (hE : IsEdge α κ) => transfer α ν N (fun Y _ _ T u s => ∀ x y z : Y, x ≠ y → x ≠ z →
      y ≠ z → locOf α (u x) = Sum.inl κ → locOf α (u y) = Sum.inl κ → locOf α (u z) = Sum.inl κ →
      Om T.1 s (rho α κ) x y → Om T.1 s (rho α κ) x z → psiRel T.1 u s x y z)
      (F1 hν HG κ hE))
  have hF23 := gg_ae_imp (μ := Measure.pi (fun _ : Fin N => α))
    (fun κ (hE : IsEdge α κ) => transfer α ν N (fun Y _ _ T u s => ∀ x y z : Y, x ≠ y → x ≠ z →
      y ≠ z → locOf α (u x) = Sum.inl κ → locOf α (u y) = Sum.inl κ →
      locOf α (u z) ≠ Sum.inl κ → Om T.1 s (rho α κ) x y →
      (belowE α κ (u z) → psiRel T.1 u s x y z) ∧ (¬ belowE α κ (u z) → psiRel T.1 u s z x y))
      (F23 hν HG κ hE))
  filter_upwards [hone, htie, hdif, hleaf, hri, has, hf3, hri3, htree, hst, hF1, hF23] with
    v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨h1, h2, h3, ?_, h5, fun κ μ hκ hμ => h6 κ hκ μ hμ, h7, h8, h9, h10, h11, h12⟩
  intro κ hE i i' hi hi'
  rw [h4 κ hE i hi, h4 κ hE i' hi']

end PhyloCSP.BAux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory

namespace PhyloCSP.BAux
open PhyloCSP PhyloCSP.Template

section Constr
open Classical

variable (α : Measure Col) {N : ℕ} (v : Fin N → Col)

noncomputable def lv (i : Fin N) : Comp α ⊕ Col := locOf α (v i)

noncomputable def repOf (i : Fin N) : Fin N :=
  (Finset.univ.filter (fun i' => lv α v i' = lv α v i)).min' ⟨i, by simp⟩

theorem lv_rep (i : Fin N) : lv α v (repOf α v i) = lv α v i := by
  have := Finset.min'_mem (Finset.univ.filter (fun i' => lv α v i' = lv α v i)) ⟨i, by simp⟩
  exact (Finset.mem_filter.1 this).2

theorem loc_rep (i : Fin N) : locOf α (v (repOf α v i)) = locOf α (v i) := lv_rep α v i

theorem rep_le (i : Fin N) : repOf α v i ≤ i :=
  Finset.min'_le _ _ (by simp)

theorem rep_eq_of_lv {i i' : Fin N} (h : lv α v i = lv α v i') : repOf α v i = repOf α v i' := by
  unfold repOf
  congr 1
  ext k; simp [h]

theorem rep_eq_iff (i i' : Fin N) : repOf α v i = repOf α v i' ↔ lv α v i = lv α v i' := by
  constructor
  · intro h; rw [← lv_rep α v i, h, lv_rep]
  · exact rep_eq_of_lv α v

theorem rep_rep (i : Fin N) : repOf α v (repOf α v i) = repOf α v i :=
  rep_eq_of_lv α v (lv_rep α v i)

noncomputable def Rs : Finset (Fin N) := Finset.univ.filter (fun i => repOf α v i = i)

theorem mem_Rs {i : Fin N} : i ∈ Rs α v ↔ repOf α v i = i := by simp [Rs]

noncomputable def rp (i : Fin N) : Rs α v := ⟨repOf α v i, (mem_Rs α v).2 (rep_rep α v i)⟩

theorem rp_val (i : Fin N) : (rp α v i).1 = repOf α v i := rfl

theorem rp_eq_iff (i i' : Fin N) : rp α v i = rp α v i' ↔ lv α v i = lv α v i' := by
  rw [← rep_eq_iff]; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem rp_self (r : Rs α v) : rp α v r.1 = r :=
  Subtype.ext ((mem_Rs α v).1 r.2)

theorem Rs_loc_ne {a b : Fin N} (ha : a ∈ Rs α v) (hb : b ∈ Rs α v) (hab : a ≠ b) :
    lv α v a ≠ lv α v b := by
  intro h
  apply hab
  rw [← (mem_Rs α v).1 ha, ← (mem_Rs α v).1 hb]
  exact rep_eq_of_lv α v h

noncomputable def PsiR : Rs α v → Rs α v → Rs α v → Bool := colRel v (Rs α v)

def IsE (i : Fin N) : Prop := ∃ κ, lv α v i = Sum.inl κ ∧ IsEdge α κ

def blw (r r' : Fin N) : Prop := ∃ κ, lv α v r = Sum.inl κ ∧ IsEdge α κ ∧ belowE α κ (v r')

noncomputable def LK (r : Rs α v) : Finset (Rs α v) :=
  insert r (Finset.univ.filter (fun r' => r' ≠ r ∧ blw α v r.1 r'.1))

noncomputable def rhoI (i : Fin N) : ℕ × ℕ := Sum.elim (fun κ => rho α κ) (fun _ => (0, 0)) (lv α v i)

end Constr

theorem psiCol_symm {c1 c2 c3 : Col} : psiCol c1 c2 c3 ↔ psiCol c1 c3 c2 := by
  unfold psiCol
  refine forall_congr' (fun j => ?_)
  tauto

section Good
open Classical

variable {α : Measure Col} {ν : Measure St} {N : ℕ} {v : Fin N → Col}

theorem noTie (hv : GoodV α ν v) {x y : Fin N} (hl : lv α v x ≠ lv α v y) (j : ℕ) :
    v x j ≠ v y j := by
  intro h
  have hxy : x ≠ y := by rintro rfl; exact hl rfl
  exact hl (loc_eq_of_tie α (hv.one x) (hv.one y) h (hv.tie x y hxy j h))

theorem treeR (hv : GoodV α ν v) : IsTreeRel (PsiR α v) :=
  hv.tree _ (fun a ha b hb hab => Rs_loc_ne α v ha hb hab)

theorem psiR_iff (a b c : Rs α v) :
    PsiR α v a b c = true ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ psiCol (v a) (v b) (v c) :=
  colRel_iff v _ a b c

theorem rp_ne {x y : Fin N} (h : lv α v x ≠ lv α v y) : rp α v x ≠ rp α v y :=
  fun e => h ((rp_eq_iff α v x y).1 e)

theorem psi_rep (hv : GoodV α ν v) {x y z : Fin N} (hxy : lv α v x ≠ lv α v y)
    (hxz : lv α v x ≠ lv α v z) (hyz : lv α v y ≠ lv α v z) :
    psiCol (v x) (v y) (v z) ↔ PsiR α v (rp α v x) (rp α v y) (rp α v z) = true := by
  rw [psiR_iff]
  have e1 := (hv.ri3 x (repOf α v x) y z (lv_rep α v x).symm (Ne.symm hxy) (Ne.symm hxz) hyz).1
  have e2 := (hv.ri3 y (repOf α v y) (repOf α v x) z (lv_rep α v y).symm
    (by rw [loc_rep]; exact hxy) (Ne.symm hyz) (by rw [loc_rep]; exact hxz)).2
  have e3 := (hv.ri3 z (repOf α v z) (repOf α v x) (repOf α v y) (lv_rep α v z).symm
    (by rw [loc_rep]; exact hxz) (by rw [loc_rep]; exact hyz)
    (by rw [loc_rep, loc_rep]; exact hxy)).2
  have e3' : psiCol (v (repOf α v x)) (v (repOf α v y)) (v z) ↔
      psiCol (v (repOf α v x)) (v (repOf α v y)) (v (repOf α v z)) := by
    rw [psiCol_symm, e3, psiCol_symm]
  rw [e1, e2, e3']
  simp only [rp_val]
  exact ⟨fun h => ⟨rp_ne hxy, rp_ne hxz, rp_ne hyz, h⟩, fun h => h.2.2.2⟩

theorem isE_rep {i : Fin N} (h : IsE α v i) : IsE α v (repOf α v i) := by
  obtain ⟨κ, h1, h2⟩ := h; exact ⟨κ, by rw [lv_rep]; exact h1, h2⟩

theorem blw_iff {r r' : Fin N} {κ : Comp α} (hr : lv α v r = Sum.inl κ) :
    blw α v r r' ↔ IsEdge α κ ∧ belowE α κ (v r') := by
  constructor
  · rintro ⟨κ', h1, h2, h3⟩
    rw [hr] at h1; cases h1; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨κ, hr, h2, h3⟩

theorem mem_LK {r r' : Rs α v} : r' ∈ LK α v r ↔ r' = r ∨ (r' ≠ r ∧ blw α v r.1 r'.1) := by
  simp [LK]

theorem LK_cl (hv : GoodV α ν v) (r : Rs α v) (hr : IsE α v r.1) {r' : Rs α v}
    (hr' : r' ∈ LK α v r) (hne : r' ≠ r) : clusterOf (PsiR α v) r r' = LK α v r := by
  obtain ⟨κ, hκ, hE⟩ := hr
  have hb : belowE α κ (v r'.1) := by
    rcases (mem_LK).1 hr' with h | ⟨_, h⟩
    · exact absurd h hne
    · exact ((blw_iff hκ).1 h).2
  have hT := treeR hv
  have hl : lv α v r'.1 ≠ lv α v r.1 := Rs_loc_ne α v r'.2 r.2 (fun e => hne (Subtype.ext e))
  ext z
  simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_LK]
  by_cases hzr : z = r
  · simp [hzr]
  by_cases hzr' : z = r'
  · subst hzr'; simp only [hne, false_or, true_or, true_iff, ne_eq, not_false_eq_true, true_and]
    exact (blw_iff hκ).2 ⟨hE, hb⟩
  have hlz : lv α v z.1 ≠ lv α v r.1 := Rs_loc_ne α v z.2 r.2 (fun e => hzr (Subtype.ext e))
  have hlz' : lv α v r'.1 ≠ lv α v z.1 := Rs_loc_ne α v r'.2 z.2 (fun e => hzr' (Subtype.ext e).symm)
  have hf := hv.f3 κ hE r.1 r'.1 z.1 hκ (by rw [← hκ]; exact hl) (by rw [← hκ]; exact hlz) hlz' hb
  simp only [hzr, hzr', false_or, ne_eq, not_false_eq_true, true_and, blw_iff hκ, hE]
  by_cases hbz : belowE α κ (v z.1)
  · simp only [hbz, iff_true]
    have h1 : PsiR α v r r' z = true :=
      (psiR_iff r r' z).2 ⟨fun e => hne e.symm, fun e => hzr e.symm, fun e => hzr' e.symm, hf.1 hbz⟩
    exact tl_ex13 hT h1
  · simp only [hbz, iff_false]
    have h1 : PsiR α v z r r' = true :=
      (psiR_iff z r r').2 ⟨hzr, hzr', fun e => hne e.symm, hf.2 hbz⟩
    rw [h1]; simp

theorem LK_clus (hv : GoodV α ν v) (r : Rs α v) (hr : IsE α v r.1) : IsClus (PsiR α v) (LK α v r) := by
  by_cases h : ∃ r' ∈ LK α v r, r' ≠ r
  · obtain ⟨r', h1, h2⟩ := h
    exact Or.inr ⟨r, r', fun e => h2 e.symm, (LK_cl hv r hr h1 h2).symm⟩
  · left; refine ⟨r, ?_⟩
    ext z; simp only [Finset.mem_singleton]
    constructor
    · intro hz; by_contra hne; exact h ⟨z, hz, hne⟩
    · rintro rfl; exact (mem_LK).2 (Or.inl rfl)

theorem self_mem_LK (r : Rs α v) : r ∈ LK α v r := (mem_LK).2 (Or.inl rfl)

theorem LK_inj (hv : GoodV α ν v) {r1 r2 : Rs α v} (h1 : IsE α v r1.1) (h2 : IsE α v r2.1)
    (h : LK α v r1 = LK α v r2) : r1 = r2 := by
  by_contra hne
  obtain ⟨κ1, hk1, hE1⟩ := h1
  obtain ⟨κ2, hk2, hE2⟩ := h2
  have m2 : r2 ∈ LK α v r1 := h ▸ self_mem_LK r2
  have m1 : r1 ∈ LK α v r2 := h ▸ self_mem_LK r1
  have b2 : belowE α κ1 (v r2.1) := by
    rcases (mem_LK).1 m2 with e | ⟨_, e⟩
    · exact absurd e.symm hne
    · exact ((blw_iff hk1).1 e).2
  have b1 : belowE α κ2 (v r1.1) := by
    rcases (mem_LK).1 m1 with e | ⟨_, e⟩
    · exact absurd e hne
    · exact ((blw_iff hk2).1 e).2
  have hl : lv α v r1.1 ≠ lv α v r2.1 := Rs_loc_ne α v r1.2 r2.2 (fun e => hne (Subtype.ext e))
  have hk : κ1 ≠ κ2 := by rintro rfl; exact hl (hk1.trans hk2.symm)
  exact hv.asym κ1 κ2 hE1 hE2 hk r1.1 r2.1 hk1 hk2 ⟨b1, b2⟩

theorem mem_LK_iff (hv : GoodV α ν v) {i z : Fin N} {κ : Comp α} (hi : lv α v i = Sum.inl κ)
    (hE : IsEdge α κ) (hz : lv α v z ≠ lv α v i) :
    rp α v z ∈ LK α v (rp α v i) ↔ belowE α κ (v z) := by
  have hne : rp α v z ≠ rp α v i := rp_ne hz
  rw [mem_LK]
  simp only [hne, false_or, ne_eq, not_false_eq_true, true_and, rp_val]
  rw [blw_iff (by rw [lv_rep]; exact hi)]
  simp only [hE, true_and]
  exact (hv.ritest κ hE (repOf α v z) z (lv_rep α v z) (by rw [loc_rep, ← hi]; exact hz))

theorem LK_sub (hv : GoodV α ν v) (r : Rs α v) (hr : IsE α v r.1) {W : Finset (Rs α v)}
    (hW : IsClus (PsiR α v) W) (hrW : r ∈ W) {r'' : Rs α v} (h'' : r'' ∈ W) (hne : r'' ≠ r) :
    LK α v r ⊆ W := by
  have hT := treeR hv
  rcases clus_laminar hT (LK_clus hv r hr) hW ⟨r, Finset.mem_inter.2 ⟨self_mem_LK r, hrW⟩⟩ with h | h
  · exact h
  · have hr'' : r'' ∈ LK α v r := h h''
    rw [← LK_cl hv r hr hr'' hne]
    rcases hW with ⟨q, rfl⟩ | ⟨a, b, hab, rfl⟩
    · simp at hrW h''; exact absurd (h''.trans hrW.symm) hne
    · exact cl_sub hT hab hrW h'' (fun e => hne e.symm)

theorem LK_lt (hv : GoodV α ν v) {r r' : Rs α v} (hr : IsE α v r.1) (hr' : IsE α v r'.1)
    (hm : r' ∈ LK α v r) (hne : r' ≠ r) : LK α v r' ⊆ LK α v r ∧ LK α v r' ≠ LK α v r := by
  have hT := treeR hv
  have hnot : r ∉ LK α v r' := by
    intro hm'
    obtain ⟨κ, hk, hE⟩ := hr
    obtain ⟨κ', hk', hE'⟩ := hr'
    have b1 : belowE α κ (v r'.1) := by
      rcases (mem_LK).1 hm with e | ⟨_, e⟩
      · exact absurd e hne
      · exact ((blw_iff hk).1 e).2
    have b2 : belowE α κ' (v r.1) := by
      rcases (mem_LK).1 hm' with e | ⟨_, e⟩
      · exact absurd e.symm hne
      · exact ((blw_iff hk').1 e).2
    have hl : lv α v r.1 ≠ lv α v r'.1 :=
      Rs_loc_ne α v r.2 r'.2 (fun e => hne (Subtype.ext e).symm)
    have hkk : κ ≠ κ' := by rintro rfl; exact hl (hk.trans hk'.symm)
    exact hv.asym κ κ' hE hE' hkk r.1 r'.1 hk hk' ⟨b2, b1⟩
  rcases clus_laminar hT (LK_clus hv r' hr') (LK_clus hv r hr)
      ⟨r', Finset.mem_inter.2 ⟨self_mem_LK r', hm⟩⟩ with h | h
  · exact ⟨h, fun e => hnot (e ▸ self_mem_LK r)⟩
  · exact absurd (h (self_mem_LK r)) hnot

end Good

section Tmpl
open Classical

variable {α : Measure Col} {ν : Measure St} {N : ℕ} {v : Fin N → Col}

theorem isE_iff_of_lv {i i' : Fin N} (h : lv α v i' = lv α v i) : IsE α v i' ↔ IsE α v i := by
  unfold IsE; rw [h]

theorem sameColor (hv : GoodV α ν v) {i i' : Fin N} (hii : i ≠ i') (hl : lv α v i = lv α v i')
    (hne : ¬ IsE α v i) : v i = v i' := by
  rcases hc : locOf α (v i) with κ | d
  · have hκ : ¬ IsEdge α κ := fun hE => hne ⟨κ, hc, hE⟩
    exact hv.leafc κ hκ i i' hc (by rw [← hc]; exact hl.symm)
  · exfalso
    obtain ⟨hd, hdi⟩ := locOf_inr α hc
    have hc' : locOf α (v i') = Sum.inr d := by rw [← hc]; exact hl.symm
    obtain ⟨hd', _⟩ := locOf_inr α hc'
    exact hv.dif i i' hii hdi (hd.symm.trans hd')

variable (hv : GoodV α ν v) (D : TplData (PsiR α v))

noncomputable def eOf (i : Fin N) (h : IsE α v i) : D.B.Edge :=
  ⟨D.vt (LK α v (rp α v i)), D.vt_ne _ (LK_clus hv _ (isE_rep h))⟩

noncomputable def lfOf (i : Fin N) : D.B.Leaf := ⟨D.vt {rp α v i}, D.leaf (rp α v i)⟩

noncomputable def locT (i : Fin N) : D.B.Loc :=
  if h : IsE α v i then Sum.inr (eOf hv D i h) else Sum.inl (lfOf D i)

theorem locT_e {i : Fin N} (h : IsE α v i) : locT hv D i = Sum.inr (eOf hv D i h) := by
  simp [locT, h]

theorem locT_l {i : Fin N} (h : ¬ IsE α v i) : locT hv D i = Sum.inl (lfOf D i) := by
  simp [locT, h]

theorem eOf_eq_iff {i i' : Fin N} (hi : IsE α v i) (hi' : IsE α v i') :
    eOf hv D i hi = eOf hv D i' hi' ↔ lv α v i = lv α v i' := by
  constructor
  · intro h
    have h1 : D.vt (LK α v (rp α v i)) = D.vt (LK α v (rp α v i')) := congrArg Subtype.val h
    have h2 := D.vt_inj _ _ (LK_clus hv _ (isE_rep hi)) (LK_clus hv _ (isE_rep hi')) h1
    have h3 := LK_inj hv (isE_rep hi) (isE_rep hi') h2
    exact (rp_eq_iff α v i i').1 h3
  · intro h
    have h3 := (rp_eq_iff α v i i').2 h
    unfold eOf; congr 1; rw [h3]

theorem lfOf_eq {i i' : Fin N} (h : lv α v i = lv α v i') : lfOf D i = lfOf D i' := by
  have h3 := (rp_eq_iff α v i i').2 h
  unfold lfOf; congr 1; rw [h3]

noncomputable def cdT (e : D.B.Edge) : (ℕ × ℕ) × Bool :=
  if h : ∃ i, ∃ hi : IsE α v i, eOf hv D i hi = e then (rhoI α v h.choose, false)
  else ((0, 0), false)

theorem cdT_eOf {i : Fin N} (hi : IsE α v i) : cdT hv D (eOf hv D i hi) = (rhoI α v i, false) := by
  have hex : ∃ i', ∃ hi' : IsE α v i', eOf hv D i' hi' = eOf hv D i hi := ⟨i, hi, rfl⟩
  unfold cdT
  rw [dif_pos hex]
  obtain ⟨hi', he⟩ := hex.choose_spec
  have hl := (eOf_eq_iff hv D hi' hi).1 he
  unfold rhoI; rw [hl]

theorem rhoI_eq {i : Fin N} {κ : Comp α} (h : lv α v i = Sum.inl κ) : rhoI α v i = rho α κ := by
  unfold rhoI; rw [h]; rfl

theorem locBelow_l {W : Finset (Rs α v)} (hW : IsClus (PsiR α v) W) {i : Fin N}
    (hi : ¬ IsE α v i) : locBelow D.B (D.vt W) (locT hv D i) = true ↔ rp α v i ∈ W := by
  rw [locT_l hv D hi]
  simp only [locBelow, Sum.elim_inl, decide_eq_true_eq, lfOf]
  rw [D.below_iff W {rp α v i} hW (Or.inl ⟨_, rfl⟩)]
  simp

theorem locBelow_e {W : Finset (Rs α v)} (hW : IsClus (PsiR α v) W) {i : Fin N}
    (hi : IsE α v i) : locBelow D.B (D.vt W) (locT hv D i) = true ↔
      LK α v (rp α v i) ⊆ W ∧ LK α v (rp α v i) ≠ W := by
  rw [locT_e hv D hi]
  simp only [locBelow, Sum.elim_inr, decide_eq_true_eq, eOf]
  rw [D.below_iff W _ hW (LK_clus hv _ (isE_rep hi))]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun e => h1 (by rw [e])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h2 (D.vt_inj _ _ (LK_clus hv _ (isE_rep hi)) hW e), h1⟩

end Tmpl

section Triple
open Classical

variable {α : Measure Col} {ν : Measure St} {N : ℕ} {v : Fin N → Col} (hv : GoodV α ν v)
  (D : TplData (PsiR α v)) {S : Finset ℕ} (T : Pattern ↥S) (I : ↥S ↪ Fin N)
  (s : IntNode T.1 → St)

noncomputable def rrT : IntNode T.1 → D.B.Edge → Bool :=
  fun w e => xor (s w (cdT hv D e).1) (cdT hv D e).2

theorem mem_below {w : Fin D.B.n} {x : ↥S} :
    x ∈ Below D.B (fun x => locT hv D (I x)) w ↔ locBelow D.B w (locT hv D (I x)) = true := by
  simp [Below]

theorem mem_es {e : D.B.Edge} {x' t : ↥S} :
    t ∈ edgeSuffix D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) e x' ↔
      (locT hv D (I t) = Sum.inr e ∧ (t = x' ∨ CatBefore T.1 (fun w => rrT hv D T s w e) x' t)) ∨
        t ∈ Below D.B (fun x => locT hv D (I x)) e.1 := by
  simp [edgeSuffix]

theorem cb_eOf {i : Fin N} (hi : IsE α v i) (x y : ↥S) :
    CatBefore T.1 (fun w => rrT hv D T s w (eOf hv D i hi)) x y ↔ Om T.1 s (rhoI α v i) x y := by
  unfold Om rrT
  rw [cdT_eOf hv D hi]
  simp

theorem raw_leaf3 {x y z : ↥S} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : ¬ IsE α v (I x))
    (hly : lv α v (I y) = lv α v (I x)) (hlz : lv α v (I z) = lv α v (I x))
    (hC : T.1 x y z = true) :
    rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) x y z := by
  refine ⟨hxy, hxz, hyz, Or.inr (Or.inr ⟨lfOf D (I x), locT_l hv D hx, ?_, ?_, hC⟩)⟩
  · show locT hv D (I y) = Sum.inl (lfOf D (I x))
    rw [locT_l hv D (by rwa [isE_iff_of_lv hly]), lfOf_eq D hly]
  · show locT hv D (I z) = Sum.inl (lfOf D (I x))
    rw [locT_l hv D (by rwa [isE_iff_of_lv hlz]), lfOf_eq D hlz]

theorem not_mem_es_first {i : Fin N} (hi : IsE α v i) {x y : ↥S}
    (hx : locT hv D (I x) = Sum.inr (eOf hv D i hi)) (hxy : Om T.1 s (rhoI α v i) x y) :
    x ∉ edgeSuffix D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) (eOf hv D i hi) y := by
  rw [mem_es]
  rintro (⟨_, h | h⟩ | h)
  · exact om_ne hxy h
  · rw [cb_eOf] at h
    exact (om_swap T.2 (om_ne hxy)).1 h hxy
  · rw [mem_below, hx] at h
    simp [locBelow] at h

theorem raw_edge3 {x y z : ↥S} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : IsE α v (I x))
    (hly : lv α v (I y) = lv α v (I x)) (hlz : lv α v (I z) = lv α v (I x))
    (h1 : Om T.1 s (rhoI α v (I x)) x y) (h2 : Om T.1 s (rhoI α v (I x)) x z) :
    rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) x y z := by
  have hy : IsE α v (I y) := (isE_iff_of_lv hly).2 hx
  have hz : IsE α v (I z) := (isE_iff_of_lv hlz).2 hx
  have ey : locT hv D (I y) = Sum.inr (eOf hv D (I x) hx) := by
    rw [locT_e hv D hy, (eOf_eq_iff hv D hy hx).2 hly]
  have ez : locT hv D (I z) = Sum.inr (eOf hv D (I x) hx) := by
    rw [locT_e hv D hz, (eOf_eq_iff hv D hz hx).2 hlz]
  have ex : locT hv D (I x) = Sum.inr (eOf hv D (I x) hx) := locT_e hv D hx
  refine ⟨hxy, hxz, hyz, Or.inr (Or.inl ?_)⟩
  rcases om_total T.2 (s := s) (ρ := rhoI α v (I x)) hyz with h | h
  · refine ⟨eOf hv D (I x) hx, y, ey, (mem_es hv D T I s).2 (Or.inl ⟨ey, Or.inl rfl⟩),
      (mem_es hv D T I s).2 (Or.inl ⟨ez, Or.inr ((cb_eOf hv D T s hx y z).2 h)⟩),
      not_mem_es_first hv D T I s hx ex h1⟩
  · refine ⟨eOf hv D (I x) hx, z, ez,
      (mem_es hv D T I s).2 (Or.inl ⟨ey, Or.inr ((cb_eOf hv D T s hx z y).2 h)⟩),
      (mem_es hv D T I s).2 (Or.inl ⟨ez, Or.inl rfl⟩), not_mem_es_first hv D T I s hx ex h2⟩

theorem raw_edge2_below {x y z : ↥S} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : IsE α v (I x)) (hly : lv α v (I y) = lv α v (I x)) (hlz : lv α v (I z) ≠ lv α v (I x))
    (h1 : Om T.1 s (rhoI α v (I x)) x y) (hm : rp α v (I z) ∈ LK α v (rp α v (I x))) :
    rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) x y z := by
  have hy : IsE α v (I y) := (isE_iff_of_lv hly).2 hx
  have ey : locT hv D (I y) = Sum.inr (eOf hv D (I x) hx) := by
    rw [locT_e hv D hy, (eOf_eq_iff hv D hy hx).2 hly]
  have ex : locT hv D (I x) = Sum.inr (eOf hv D (I x) hx) := locT_e hv D hx
  have hcl := LK_clus hv (rp α v (I x)) (isE_rep hx)
  refine ⟨hxy, hxz, hyz, Or.inr (Or.inl ⟨eOf hv D (I x) hx, y, ey,
    (mem_es hv D T I s).2 (Or.inl ⟨ey, Or.inl rfl⟩), (mem_es hv D T I s).2 (Or.inr ?_),
    not_mem_es_first hv D T I s hx ex h1⟩)⟩
  rw [mem_below]
  show locBelow D.B (D.vt (LK α v (rp α v (I x)))) (locT hv D (I z)) = true
  by_cases hz : IsE α v (I z)
  · rw [locBelow_e hv D hcl hz]
    exact LK_lt hv (r := rp α v (I x)) (r' := rp α v (I z)) (isE_rep hx) (isE_rep hz) hm (rp_ne hlz)
  · rw [locBelow_l hv D hcl hz]; exact hm

theorem raw_edge2_out {x y z : ↥S} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : IsE α v (I x)) (hly : lv α v (I y) = lv α v (I x)) (hlz : lv α v (I z) ≠ lv α v (I x))
    (h1 : Om T.1 s (rhoI α v (I x)) x y) (hm : rp α v (I z) ∉ LK α v (rp α v (I x))) :
    rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) z x y := by
  have hy : IsE α v (I y) := (isE_iff_of_lv hly).2 hx
  have ey : locT hv D (I y) = Sum.inr (eOf hv D (I x) hx) := by
    rw [locT_e hv D hy, (eOf_eq_iff hv D hy hx).2 hly]
  have ex : locT hv D (I x) = Sum.inr (eOf hv D (I x) hx) := locT_e hv D hx
  have hcl := LK_clus hv (rp α v (I x)) (isE_rep hx)
  refine ⟨Ne.symm hxz, Ne.symm hyz, hxy, Or.inr (Or.inl ⟨eOf hv D (I x) hx, x, ex,
    (mem_es hv D T I s).2 (Or.inl ⟨ex, Or.inl rfl⟩),
    (mem_es hv D T I s).2 (Or.inl ⟨ey, Or.inr ((cb_eOf hv D T s hx x y).2 h1)⟩), ?_⟩)⟩
  rw [mem_es]
  rintro (⟨h, _⟩ | h)
  · by_cases hz : IsE α v (I z)
    · rw [locT_e hv D hz] at h
      exact hlz ((eOf_eq_iff hv D hz hx).1 (Sum.inr_injective h))
    · rw [locT_l hv D hz] at h; exact Sum.inl_ne_inr h
  · rw [mem_below] at h
    change locBelow D.B (D.vt (LK α v (rp α v (I x)))) (locT hv D (I z)) = true at h
    by_cases hz : IsE α v (I z)
    · rw [locBelow_e hv D hcl hz] at h; exact hm (h.1 (self_mem_LK _))
    · rw [locBelow_l hv D hcl hz] at h; exact hm h

theorem raw_leaf2 {x y z : ↥S} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : ¬ IsE α v (I x)) (hly : lv α v (I y) = lv α v (I x)) (hlz : lv α v (I z) ≠ lv α v (I x)) :
    rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) z x y := by
  have hcl : IsClus (PsiR α v) {rp α v (I x)} := Or.inl ⟨_, rfl⟩
  have hy : ¬ IsE α v (I y) := by rwa [isE_iff_of_lv hly]
  refine ⟨Ne.symm hxz, Ne.symm hyz, hxy, Or.inl ⟨D.vt {rp α v (I x)}, ?_, ?_, ?_⟩⟩
  · rw [mem_below, locBelow_l hv D hcl hx]; simp
  · rw [mem_below, locBelow_l hv D hcl hy, (rp_eq_iff α v _ _).2 hly]; simp
  · rw [mem_below]
    by_cases hz : IsE α v (I z)
    · rw [locBelow_e hv D hcl hz]
      rintro ⟨h, _⟩
      have := h (self_mem_LK _)
      simp at this; exact rp_ne hlz this
    · rw [locBelow_l hv D hcl hz]; simp; exact rp_ne hlz

theorem raw_three {x y z : ↥S} (hxy : lv α v (I x) ≠ lv α v (I y))
    (hxz : lv α v (I x) ≠ lv α v (I z)) (hyz : lv α v (I y) ≠ lv α v (I z))
    (hR : PsiR α v (rp α v (I x)) (rp α v (I y)) (rp α v (I z)) = true) :
    rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) x y z := by
  have hT := treeR hv
  have nxy : x ≠ y := by rintro rfl; exact hxy rfl
  have nxz : x ≠ z := by rintro rfl; exact hxz rfl
  have nyz : y ≠ z := by rintro rfl; exact hyz rfl
  set W := clusterOf (PsiR α v) (rp α v (I y)) (rp α v (I z)) with hWdef
  have hW : IsClus (PsiR α v) W := Or.inr ⟨_, _, rp_ne hyz, rfl⟩
  have hyW : rp α v (I y) ∈ W := mem_clusterOf_left _ _ _
  have hzW : rp α v (I z) ∈ W := mem_cl_right _ _
  have hxW : rp α v (I x) ∉ W := by
    simp only [hWdef, clusterOf, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    refine ⟨rp_ne hxy, rp_ne hxz, ?_⟩
    rw [hR]; simp

  have hxB : x ∉ Below D.B (fun x => locT hv D (I x)) (D.vt W) := by
    rw [mem_below]
    by_cases hx : IsE α v (I x)
    · rw [locBelow_e hv D hW hx]; rintro ⟨h, _⟩; exact hxW (h (self_mem_LK _))
    · rw [locBelow_l hv D hW hx]; exact hxW

  have hB : ∀ {t t' : ↥S}, lv α v (I t) ≠ lv α v (I t') → rp α v (I t) ∈ W → rp α v (I t') ∈ W →
      (¬ (∃ ht : IsE α v (I t), LK α v (rp α v (I t)) = W)) →
      t ∈ Below D.B (fun x => locT hv D (I x)) (D.vt W) := by
    intro t t' htt' ht ht' hn
    rw [mem_below]
    by_cases hte : IsE α v (I t)
    · rw [locBelow_e hv D hW hte]
      exact ⟨LK_sub hv (rp α v (I t)) (isE_rep hte) hW ht ht' (rp_ne (Ne.symm htt')), fun e => hn ⟨hte, e⟩⟩
    · rw [locBelow_l hv D hW hte]; exact ht
  have hEx : ∀ {t : ↥S} (ht : IsE α v (I t)), LK α v (rp α v (I t)) = W →
      locT hv D (I x) ≠ Sum.inr (eOf hv D (I t) ht) := by
    intro t ht he h
    by_cases hx : IsE α v (I x)
    · rw [locT_e hv D hx] at h
      have := (eOf_eq_iff hv D hx ht).1 (Sum.inr_injective h)
      apply hxW; rw [← he, ← (rp_eq_iff α v _ _).2 this]; exact self_mem_LK _
    · rw [locT_l hv D hx] at h; exact Sum.inl_ne_inr h
  refine ⟨nxy, nxz, nyz, ?_⟩
  by_cases hyE : ∃ ht : IsE α v (I y), LK α v (rp α v (I y)) = W
  · obtain ⟨hty, hey⟩ := hyE
    have hzn : ¬ (∃ ht : IsE α v (I z), LK α v (rp α v (I z)) = W) := by
      rintro ⟨htz, hez⟩
      exact rp_ne hyz (LK_inj hv (r1 := rp α v (I y)) (r2 := rp α v (I z)) (isE_rep hty) (isE_rep htz) (hey.trans hez.symm))
    have ey : locT hv D (I y) = Sum.inr (eOf hv D (I y) hty) := locT_e hv D hty
    have he1 : (eOf hv D (I y) hty).1 = D.vt W := by simp [eOf, hey]
    refine Or.inr (Or.inl ⟨eOf hv D (I y) hty, y, ey,
      (mem_es hv D T I s).2 (Or.inl ⟨ey, Or.inl rfl⟩), (mem_es hv D T I s).2 (Or.inr ?_), ?_⟩)
    · rw [he1]; exact hB (Ne.symm hyz) hzW hyW hzn
    · rw [mem_es]
      rintro (⟨h, _⟩ | h)
      · exact hEx hty hey h
      · rw [he1] at h; exact hxB h
  by_cases hzE : ∃ ht : IsE α v (I z), LK α v (rp α v (I z)) = W
  · obtain ⟨htz, hez⟩ := hzE
    have ez : locT hv D (I z) = Sum.inr (eOf hv D (I z) htz) := locT_e hv D htz
    have he1 : (eOf hv D (I z) htz).1 = D.vt W := by simp [eOf, hez]
    refine Or.inr (Or.inl ⟨eOf hv D (I z) htz, z, ez,
      (mem_es hv D T I s).2 (Or.inr ?_), (mem_es hv D T I s).2 (Or.inl ⟨ez, Or.inl rfl⟩), ?_⟩)
    · rw [he1]; exact hB hyz hyW hzW hyE
    · rw [mem_es]
      rintro (⟨h, _⟩ | h)
      · exact hEx htz hez h
      · rw [he1] at h; exact hxB h
  · exact Or.inl ⟨D.vt W, hB hyz hyW hzW hyE, hB (Ne.symm hyz) hzW hyW hzE, hxB⟩

end Triple

theorem agree {X : Type} {R1 R2 : X → X → X → Bool} (h1 : IsTreeRel R1) (h2 : IsTreeRel R2)
    {a b c : X} (h : (R1 a b c = true ∧ R2 a b c = true) ∨ (R1 b a c = true ∧ R2 b a c = true) ∨
      (R1 c a b = true ∧ R2 c a b = true)) : R1 a b c = R2 a b c := by
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [tl_ex12 h1 e1, tl_ex12 h2 e2]
  · have f1 := tl_ex12 h1 e1
    have f2 := tl_ex12 h2 e2
    rw [tl_symm h1, tl_symm h2, f1, f2]

theorem first3 {X : Type} [Fintype X] [LinearOrder X] {C : X → X → X → Bool} (hC : IsTreeRel C)
    {s : IntNode C → St} {ρ : ℕ × ℕ} {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Om C s ρ a b ∧ Om C s ρ a c) ∨ (Om C s ρ b a ∧ Om C s ρ b c) ∨
      (Om C s ρ c a ∧ Om C s ρ c b) := by
  rcases om_total hC (s := s) (ρ := ρ) hab with h1 | h1 <;>
  rcases om_total hC (s := s) (ρ := ρ) hac with h2 | h2 <;>
  rcases om_total hC (s := s) (ρ := ρ) hbc with h3 | h3
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact ((om_swap hC hac).1 h2 (om_trans hC h1 h3)).elim
  · exact Or.inr (Or.inr ⟨h2, h3⟩)
  · exact Or.inr (Or.inl ⟨h1, h3⟩)
  · exact ((om_swap hC hac).1 (om_trans hC h3 h1) h2).elim
  · exact Or.inr (Or.inl ⟨h1, h3⟩)
  · exact Or.inr (Or.inr ⟨h2, h3⟩)

section Triple2
open Classical

variable {α : Measure Col} {ν : Measure St} {N : ℕ} {v : Fin N → Col} (hv : GoodV α ν v)
  (D : TplData (PsiR α v)) {S : Finset ℕ} (T : Pattern ↥S) (I : ↥S ↪ Fin N)
  (s : IntNode T.1 → St)
  (hF1 : ∀ κ : Comp α, IsEdge α κ → ∀ x y z : ↥S, x ≠ y → x ≠ z → y ≠ z →
      locOf α (v (I x)) = Sum.inl κ → locOf α (v (I y)) = Sum.inl κ →
      locOf α (v (I z)) = Sum.inl κ →
      Om T.1 s (rho α κ) x y → Om T.1 s (rho α κ) x z → psiRel T.1 (fun x => v (I x)) s x y z)
  (hF23 : ∀ κ : Comp α, IsEdge α κ → ∀ x y z : ↥S, x ≠ y → x ≠ z → y ≠ z →
      locOf α (v (I x)) = Sum.inl κ → locOf α (v (I y)) = Sum.inl κ →
      locOf α (v (I z)) ≠ Sum.inl κ → Om T.1 s (rho α κ) x y →
      (belowE α κ (v (I z)) → psiRel T.1 (fun x => v (I x)) s x y z) ∧
      (¬ belowE α κ (v (I z)) → psiRel T.1 (fun x => v (I x)) s z x y))

include hv in
theorem psi_three {x y z : ↥S} (hxy : lv α v (I x) ≠ lv α v (I y))
    (hxz : lv α v (I x) ≠ lv α v (I z)) (hyz : lv α v (I y) ≠ lv α v (I z))
    (hR : PsiR α v (rp α v (I x)) (rp α v (I y)) (rp α v (I z)) = true) :
    psiRel T.1 (fun x => v (I x)) s x y z := by
  rw [psi_iff_col (u := fun x => v (I x)) (fun j => ⟨noTie hv hxy j, noTie hv hxz j, noTie hv hyz j⟩)]
  refine ⟨fun e => hxy (by rw [e]), fun e => hxz (by rw [e]), fun e => hyz (by rw [e]), ?_⟩
  exact (psi_rep hv hxy hxz hyz).2 hR

include hF23 in
theorem two_case {x y z : ↥S} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hly : lv α v (I y) = lv α v (I x)) (hlz : lv α v (I z) ≠ lv α v (I x)) :
    (psiRel T.1 (fun x => v (I x)) s z x y ∧
        rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) z x y) ∨
      (psiRel T.1 (fun x => v (I x)) s x y z ∧
        rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) x y z) ∨
      (psiRel T.1 (fun x => v (I x)) s y x z ∧
        rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) y x z) := by
  by_cases hx : IsE α v (I x)
  · obtain ⟨κ, hκ, hE⟩ := hx
    have hx : IsE α v (I x) := ⟨κ, hκ, hE⟩
    have hly' : locOf α (v (I y)) = Sum.inl κ := hly.trans hκ
    have hlz' : locOf α (v (I z)) ≠ Sum.inl κ := fun e => hlz (e.trans hκ.symm)
    have hκy : lv α v (I y) = Sum.inl κ := hly'
    have hy : IsE α v (I y) := ⟨κ, hκy, hE⟩
    rcases om_total T.2 (s := s) (ρ := rho α κ) hxy with h | h
    · have hf := hF23 κ hE x y z hxy hxz hyz hκ hly' hlz' h
      have h' : Om T.1 s (rhoI α v (I x)) x y := by rw [rhoI_eq hκ]; exact h
      by_cases hb : belowE α κ (v (I z))
      · exact Or.inr (Or.inl ⟨hf.1 hb, raw_edge2_below hv D T I s hxy hxz hyz hx hly hlz h'
          ((mem_LK_iff hv hκ hE hlz).2 hb)⟩)
      · exact Or.inl ⟨hf.2 hb, raw_edge2_out hv D T I s hxy hxz hyz hx hly hlz h'
          (fun hm => hb ((mem_LK_iff hv hκ hE hlz).1 hm))⟩
    · have hf := hF23 κ hE y x z (Ne.symm hxy) hyz hxz hly' hκ hlz' h
      have h' : Om T.1 s (rhoI α v (I y)) y x := by rw [rhoI_eq hκy]; exact h
      have hlz2 : lv α v (I z) ≠ lv α v (I y) := by rw [hly]; exact hlz
      by_cases hb : belowE α κ (v (I z))
      · exact Or.inr (Or.inr ⟨hf.1 hb, raw_edge2_below hv D T I s (Ne.symm hxy) hyz hxz hy
          hly.symm hlz2 h' ((mem_LK_iff hv hκy hE hlz2).2 hb)⟩)
      · refine Or.inl ⟨psi_symm.1 (hf.2 hb), ?_⟩
        exact BTAux.rawOut_symm D.B _ _ T.2 (raw_edge2_out hv D T I s (Ne.symm hxy) hyz hxz hy
          hly.symm hlz2 h' (fun hm => hb ((mem_LK_iff hv hκy hE hlz2).1 hm)))
  · have hIxy : I x ≠ I y := I.injective.ne hxy
    have hc : v (I x) = v (I y) := sameColor hv hIxy hly.symm hx
    refine Or.inl ⟨psi_out_of_tie hc (fun j => noTie hv hlz j) (Ne.symm hxz) (Ne.symm hyz) hxy,
      raw_leaf2 hv D T I s hxy hxz hyz hx hly hlz⟩

include hF1 hF23 in
theorem common {a b c : ↥S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (psiRel T.1 (fun x => v (I x)) s a b c ∧
        rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) a b c) ∨
      (psiRel T.1 (fun x => v (I x)) s b a c ∧
        rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) b a c) ∨
      (psiRel T.1 (fun x => v (I x)) s c a b ∧
        rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) c a b) := by
  have rsymm := fun {x y z : ↥S} (h : rawOut D.B T.1 (fun x => locT hv D (I x)) (rrT hv D T s) x y z) =>
    BTAux.rawOut_symm D.B _ _ T.2 h
  by_cases h1 : lv α v (I b) = lv α v (I a)
  · by_cases h2 : lv α v (I c) = lv α v (I a)
    · by_cases hE : IsE α v (I a)
      · obtain ⟨κ, hκ, hEk⟩ := hE
        have hE : IsE α v (I a) := ⟨κ, hκ, hEk⟩
        have hb' : locOf α (v (I b)) = Sum.inl κ := h1.trans hκ
        have hc' : locOf α (v (I c)) = Sum.inl κ := h2.trans hκ
        have hbE : IsE α v (I b) := (isE_iff_of_lv h1).2 hE
        have hcE : IsE α v (I c) := (isE_iff_of_lv h2).2 hE
        have rb : rhoI α v (I b) = rho α κ := rhoI_eq hb'
        have rc : rhoI α v (I c) = rho α κ := rhoI_eq hc'
        have ra : rhoI α v (I a) = rho α κ := rhoI_eq hκ
        rcases first3 T.2 (s := s) (ρ := rho α κ) hab hac hbc with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
        · exact Or.inl ⟨hF1 κ hEk a b c hab hac hbc hκ hb' hc' o1 o2,
            raw_edge3 hv D T I s hab hac hbc hE h1 h2 (by rw [ra]; exact o1) (by rw [ra]; exact o2)⟩
        · exact Or.inr (Or.inl ⟨hF1 κ hEk b a c (Ne.symm hab) hbc hac hb' hκ hc' o1 o2,
            raw_edge3 hv D T I s (Ne.symm hab) hbc hac hbE h1.symm (h2.trans h1.symm)
              (by rw [rb]; exact o1) (by rw [rb]; exact o2)⟩)
        · exact Or.inr (Or.inr ⟨hF1 κ hEk c a b (Ne.symm hac) (Ne.symm hbc) hab hc' hκ hb' o1 o2,
            raw_edge3 hv D T I s (Ne.symm hac) (Ne.symm hbc) hab hcE h2.symm (h1.trans h2.symm)
              (by rw [rc]; exact o1) (by rw [rc]; exact o2)⟩)
      · have cb : v (I b) = v (I a) := (sameColor hv (I.injective.ne hab) h1.symm hE).symm
        have cc : v (I c) = v (I a) := (sameColor hv (I.injective.ne hac) h2.symm hE).symm
        have hbE : ¬ IsE α v (I b) := by rwa [isE_iff_of_lv h1]
        have hcE : ¬ IsE α v (I c) := by rwa [isE_iff_of_lv h2]
        rcases tl_out T.2 ⟨hab, hac, hbc⟩ with hC | hC | hC
        · exact Or.inl ⟨psi_of_same T.2 cb cc hC, raw_leaf3 hv D T I s hab hac hbc hE h1 h2 hC⟩
        · exact Or.inr (Or.inl ⟨psi_of_same T.2 cb.symm (cc.trans cb.symm) hC,
            raw_leaf3 hv D T I s (Ne.symm hab) hbc hac hbE h1.symm (h2.trans h1.symm) hC⟩)
        · exact Or.inr (Or.inr ⟨psi_of_same T.2 cc.symm (cb.trans cc.symm) hC,
            raw_leaf3 hv D T I s (Ne.symm hac) (Ne.symm hbc) hab hcE h2.symm (h1.trans h2.symm) hC⟩)
    · rcases two_case hv D T I s hF23 hab hac hbc h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inr ⟨e1, e2⟩)
      · exact Or.inl ⟨e1, e2⟩
      · exact Or.inr (Or.inl ⟨e1, e2⟩)
  · by_cases h2 : lv α v (I c) = lv α v (I a)
    · rcases two_case hv D T I s hF23 hac hab (Ne.symm hbc) h2 h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inl ⟨e1, e2⟩)
      · exact Or.inl ⟨psi_symm.1 e1, rsymm e2⟩
      · exact Or.inr (Or.inr ⟨e1, e2⟩)
    · by_cases h3 : lv α v (I c) = lv α v (I b)
      · have h1' : lv α v (I a) ≠ lv α v (I b) := fun e => h1 e.symm
        rcases two_case hv D T I s hF23 hbc (Ne.symm hab) (Ne.symm hac) h3 h1' with
          ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨e1, e2⟩
        · exact Or.inr (Or.inl ⟨psi_symm.1 e1, rsymm e2⟩)
        · exact Or.inr (Or.inr ⟨psi_symm.1 e1, rsymm e2⟩)
      · have l1 : lv α v (I a) ≠ lv α v (I b) := fun e => h1 e.symm
        have l2 : lv α v (I a) ≠ lv α v (I c) := fun e => h2 e.symm
        have l3 : lv α v (I b) ≠ lv α v (I c) := fun e => h3 e.symm
        rcases tl_out (treeR hv) ⟨rp_ne l1, rp_ne l2, rp_ne l3⟩ with hR | hR | hR
        · exact Or.inl ⟨psi_three hv T I s l1 l2 l3 hR, raw_three hv D T I s l1 l2 l3 hR⟩
        · exact Or.inr (Or.inl ⟨psi_three hv T I s (Ne.symm l1) l3 l2 hR,
            raw_three hv D T I s (Ne.symm l1) l3 l2 hR⟩)
        · exact Or.inr (Or.inr ⟨psi_three hv T I s (Ne.symm l2) (Ne.symm l3) l1 hR,
            raw_three hv D T I s (Ne.symm l2) (Ne.symm l3) l1 hR⟩)

end Triple2

theorem main_det (α : Measure Col) (ν : Measure St) [IsProbabilityMeasure α]
    [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N) (v : Fin N → Col) (hv : GoodV α ν v) :
    ∃ (B : Template) (loc : Fin N → B.Loc) (cd : B.Edge → (ℕ × ℕ) × Bool),
      B.n ≤ 2 * N ∧
      ∀ (S : Finset ℕ) (T : Pattern ↥S) (I : ↥S ↪ Fin N),
        ∀ᵐ s ∂(Measure.pi fun _ : IntNode T.1 => ν), ∀ a b c : ↥S,
          psiRel T.1 (fun x => v (I x)) s a b c ↔
            rawOut B T.1 (fun x => loc (I x)) (fun w e => xor (s w (cd e).1) (cd e).2) a b c := by
  classical
  have : Nonempty (Rs α v) := ⟨rp α v ⟨0, hN⟩⟩
  let D : TplData (PsiR α v) := Classical.choice (tpl_exists (PsiR α v) (treeR hv))
  refine ⟨D.B, locT hv D, cdT hv D, ?_, ?_⟩
  · have h1 := D.card_le
    have h2 : Fintype.card (Rs α v) ≤ N := by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ _).trans (by simp)
    omega
  intro S T I
  have hA : ∀ κ : Comp α, ∀ᵐ s ∂(Measure.pi fun _ : IntNode T.1 => ν), IsEdge α κ →
      ∀ x y z : ↥S, x ≠ y → x ≠ z → y ≠ z →
      locOf α (v (I x)) = Sum.inl κ → locOf α (v (I y)) = Sum.inl κ →
      locOf α (v (I z)) = Sum.inl κ →
      Om T.1 s (rho α κ) x y → Om T.1 s (rho α κ) x z → psiRel T.1 (fun x => v (I x)) s x y z := by
    intro κ
    by_cases hE : IsEdge α κ
    · exact (hv.stF1 κ hE S T I).mono (fun s h _ => h)
    · exact Filter.Eventually.of_forall (fun s h => absurd h hE)
  have hB : ∀ κ : Comp α, ∀ᵐ s ∂(Measure.pi fun _ : IntNode T.1 => ν), IsEdge α κ →
      ∀ x y z : ↥S, x ≠ y → x ≠ z → y ≠ z →
      locOf α (v (I x)) = Sum.inl κ → locOf α (v (I y)) = Sum.inl κ →
      locOf α (v (I z)) ≠ Sum.inl κ → Om T.1 s (rho α κ) x y →
      (belowE α κ (v (I z)) → psiRel T.1 (fun x => v (I x)) s x y z) ∧
      (¬ belowE α κ (v (I z)) → psiRel T.1 (fun x => v (I x)) s z x y) := by
    intro κ
    by_cases hE : IsEdge α κ
    · exact (hv.stF23 κ hE S T I).mono (fun s h _ => h)
    · exact Filter.Eventually.of_forall (fun s h => absurd h hE)
  filter_upwards [hv.stTree S T I, ae_all_iff.2 hA, ae_all_iff.2 hB] with s hT hA' hB' a b c
  have hF1 := fun κ hE => hA' κ hE
  have hF23 := fun κ hE => hB' κ hE
  have hR2 := BTAux.rawOut_tree D.B T.1 T.2 (fun x => locT hv D (I x)) (rrT hv D T s)
  by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · have hc := common hv D T I s hF1 hF23 hd.1 hd.2.1 hd.2.2
    have key := agree hT hR2 (a := a) (b := b) (c := c) (by
      simp only [psiB_iff, decide_eq_true_eq]
      exact hc)
    rw [← psiB_iff, key, decide_eq_true_eq]
    rfl
  · constructor
    · intro h
      exact absurd (tl_false hT (psiB_iff.2 h)) hd
    · intro h
      obtain ⟨h1, h2, h3, -⟩ := h
      exact absurd ⟨h1, h2, h3⟩ hd

end PhyloCSP.BAux

open PhyloCSP PhyloCSP.BAux MeasureTheory in
theorem solution (α : Measure (ℕ → ℝ × ℕ)) [IsProbabilityMeasure α]
    (ν : Measure (ℕ × ℕ → Bool)) [IsProbabilityMeasure ν]
    (hν : ν.map (fun s i => !s i) = ν)
    (H : ∀ (n : ℕ) (T : Pattern (Fin n)),
      ∀ᵐ us ∂((Measure.pi fun _ : Fin n => α).prod (Measure.pi fun _ : IntNode T.1 => ν)),
        IsTreeRel (fun a b c => decide (psiRel T.1 us.1 us.2 a b c)))
    (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin N => α),
      ∃ (B : Template) (loc : Fin N → B.Loc) (cd : B.Edge → (ℕ × ℕ) × Bool),
        B.n ≤ 2 * N ∧
        ∀ (S : Finset ℕ) (T : Pattern ↥S) (I : ↥S ↪ Fin N),
          ∀ᵐ s ∂(Measure.pi fun _ : IntNode T.1 => ν), ∀ a b c : ↥S,
            psiRel T.1 (fun x => v (I x)) s a b c ↔
              rawOut B T.1 (fun x => loc (I x)) (fun w e => xor (s w (cd e).1) (cd e).2) a b c := by
  have HG := H_gen α ν hν H
  filter_upwards [ae_goodV α ν hν HG N] with v hv
  exact main_det α ν hN v hv
