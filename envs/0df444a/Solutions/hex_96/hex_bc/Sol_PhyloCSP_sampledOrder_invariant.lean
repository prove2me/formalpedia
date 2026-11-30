-- Prove2me | solution 1 for PhyloCSP.sampledOrder_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:26.912131+00:00
-- url     : https://prove2.me/submissions/ab75ae2b-3240-404d-b136-93fb92ac5546

import Mathlib
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF
import Definitions.hex_2b.hex_34.Def_PhyloCSP_sampledOrder
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.SOIAux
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

end Rep

section Order

variable {D : Z → Z → Z → Bool}

theorem rep1_mem (hT : IsTreeRel D) {x y : Z} (hxy : x ≠ y) :
    (repPair D x y).1 ∈ clusterSet D x y := by
  rw [← (rep_spec D hxy).2]; exact mem_cl_left _ _

theorem so_iff (hT : IsTreeRel D) (c : ℕ × (Z × Z) → Bool) (j : ℕ) {x y : Z} (hxy : x ≠ y) :
    sampledOrder D c j x y ↔
      (SS D (clusterSet D x y) x (repPair D x y).1 ↔ c (j, repPair D x y) = true) := by
  have hx : x ∈ clusterSet D (repPair D x y).1 (repPair D x y).2 := by
    rw [(rep_spec D hxy).2]; exact mem_cl_left _ _
  have h := incone_iff hT (rep_spec D hxy).1 hx
  rw [(rep_spec D hxy).2] at h
  unfold sampledOrder
  rw [h]; simp [hxy]

theorem not_ss (hT : IsTreeRel D) {x y : Z} (hxy : x ≠ y) : ¬ SS D (clusterSet D x y) x y := by
  unfold SS; push Not; exact ⟨hxy, rfl⟩

theorem opp (hT : IsTreeRel D) {x y w : Z} (hxy : x ≠ y) (hw : w ∈ clusterSet D x y) :
    SS D (clusterSet D x y) x w ↔ ¬ SS D (clusterSet D x y) y w := by
  have hK : ∃ a b, a ≠ b ∧ clusterSet D x y = clusterSet D a b := ⟨x, y, hxy, rfl⟩
  have := ss_xor hT hK (mem_cl_left x y) (mem_cl_right x y) hw
  have hn := not_ss hT hxy
  rw [this]; tauto

theorem so_order (hT : IsTreeRel D) (c : ℕ × (Z × Z) → Bool) (j : ℕ) :
    IsStrictTotalOrder Z (sampledOrder D c j) where
  trichotomous x y h1 h2 := by
    by_contra hxy
    rw [so_iff hT c j hxy] at h1
    rw [so_iff hT c j (Ne.symm hxy), cl_symm hT y x,
      rep_congr D (Ne.symm hxy) hxy (cl_symm hT y x)] at h2
    have := opp hT hxy (rep1_mem hT hxy)
    tauto
  irrefl x h := h.1 rfl
  trans x y z h1 h2 := by
    have hxy : x ≠ y := h1.1
    have hyz : y ≠ z := h2.1
    by_cases hxz : x = z
    · subst hxz
      rw [so_iff hT c j hxy] at h1
      rw [so_iff hT c j hyz, cl_symm hT y x, rep_congr D hyz hxy (cl_symm hT y x)] at h2
      have := opp hT hxy (rep1_mem hT hxy)
      tauto
    rw [so_iff hT c j hxy] at h1
    rw [so_iff hT c j hyz] at h2
    rw [so_iff hT c j hxz]
    rcases t_out hT ⟨hxy, hxz, hyz⟩ with h | h | h
    · -- x outgroup of y z: cl x y = cl x z
      have e := cl_eq_of_out hT h
      rw [← e, ← rep_congr D hxy hxz e]; exact h1
    · -- y outgroup of x z: x z same side, contradiction
      have e := cl_eq_of_out hT h   -- cl y x = cl y z
      rw [cl_symm hT y x] at e
      rw [← e, ← rep_congr D hxy hyz e] at h2
      have := opp hT hxy (rep1_mem hT hxy)
      tauto
    · -- z outgroup of x y: cl z x = cl z y, x y same side
      have e := cl_eq_of_out hT h
      have hs := cl_ssub_of_out hT h
      have K1 : clusterSet D x z = clusterSet D y z := by
        rw [cl_symm hT x z, e, cl_symm hT z y]
      have hss : SS D (clusterSet D x z) x y := by
        right; rw [cl_symm hT x z]; exact hs.2
      have hK : ∃ a b, a ≠ b ∧ clusterSet D x z = clusterSet D a b := ⟨x, z, hxz, rfl⟩
      have hy : y ∈ clusterSet D x z := by
        rw [cl_symm hT x z, e]; exact mem_cl_right _ _
      have hr : (repPair D x z).1 ∈ clusterSet D x z := rep1_mem hT hxz
      rw [← K1, ← rep_congr D hxz hyz K1] at h2
      have t1 := ss_trans hT hK (mem_cl_left x z) hy hr hss
      have t2 := ss_trans hT hK hy (mem_cl_left x z) hr ((ss_symm hT).1 hss)
      exact ⟨fun hh => h2.1 (t2 hh), fun hh => t1 (h2.2 hh)⟩

end Order


section Relabel

variable (D : Z → Z → Z → Bool) (g : Equiv.Perm Z)

/-- the relation pulled back along `g` -/
def pb : Z → Z → Z → Bool := fun a b c => D (g a) (g b) (g c)

theorem cl_pb (a b : Z) : clusterSet (pb D g) a b = g ⁻¹' clusterSet D (g a) (g b) := by
  ext z; simp [clusterSet, pb, g.injective.eq_iff]

theorem cl_pb_iff (a b a' b' : Z) :
    clusterSet (pb D g) a b = clusterSet (pb D g) a' b' ↔
      clusterSet D (g a) (g b) = clusterSet D (g a') (g b') := by
  rw [cl_pb, cl_pb]
  exact (Set.preimage_injective.mpr g.surjective).eq_iff

theorem ss_pb (a b x y : Z) :
    SS (pb D g) (clusterSet (pb D g) a b) x y ↔ SS D (clusterSet D (g a) (g b)) (g x) (g y) := by
  unfold SS
  rw [g.injective.eq_iff, Ne, Ne, cl_pb_iff]

/-- representative pairs -/
def IsRep (D : Z → Z → Z → Bool) (p : Z × Z) : Prop := p.1 ≠ p.2 ∧ repPair D p.1 p.2 = p

theorem isRep_rep {D : Z → Z → Z → Bool} {a b : Z} (hab : a ≠ b) : IsRep D (repPair D a b) :=
  ⟨(rep_spec D hab).1, rep_congr D (rep_spec D hab).1 hab (rep_spec D hab).2⟩

theorem not_isRep_diag (D : Z → Z → Z → Bool) (a : Z) : ¬ IsRep D (a, a) := fun h => h.1 rfl

/-- the image branchpoint -/
noncomputable def rho (p : Z × Z) : Z × Z := repPair D (g p.1) (g p.2)

theorem rho_isRep {p : Z × Z} (hp : IsRep (pb D g) p) : IsRep D (rho D g p) :=
  isRep_rep (g.injective.ne hp.1)

theorem rho_inj {p q : Z × Z} (hp : IsRep (pb D g) p) (hq : IsRep (pb D g) q)
    (h : rho D g p = rho D g q) : p = q := by
  have e1 := (rep_spec D (g.injective.ne hp.1)).2
  have e2 := (rep_spec D (g.injective.ne hq.1)).2
  unfold rho at h
  rw [h] at e1
  have e : clusterSet (pb D g) p.1 p.2 = clusterSet (pb D g) q.1 q.2 :=
    (cl_pb_iff D g _ _ _ _).mpr (e1.symm.trans e2)
  rw [← hp.2, ← hq.2]; exact rep_congr _ hp.1 hq.1 e

theorem rho_surj {r : Z × Z} (hr : IsRep D r) : ∃ p, IsRep (pb D g) p ∧ rho D g p = r := by
  have hne : g.symm r.1 ≠ g.symm r.2 := g.symm.injective.ne hr.1
  refine ⟨repPair (pb D g) (g.symm r.1) (g.symm r.2), isRep_rep hne, ?_⟩
  have e := (rep_spec (pb D g) hne).2
  rw [cl_pb_iff] at e
  simp only [Equiv.apply_symm_apply] at e
  unfold rho
  rw [rep_congr D (g.injective.ne (rep_spec (pb D g) hne).1) hr.1 e, hr.2]

open Classical in
noncomputable def eRep : {p // IsRep (pb D g) p} ≃ {p // IsRep D p} :=
  Equiv.ofBijective (fun p => ⟨rho D g p.1, rho_isRep D g p.2⟩)
    ⟨fun p q h => Subtype.ext (rho_inj D g p.2 q.2 (congrArg Subtype.val h)),
     fun r => by
      obtain ⟨p, hp, hpr⟩ := rho_surj D g r.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpr⟩⟩

theorem infinite_notRep (D : Z → Z → Z → Bool) : Infinite {p : Z × Z // ¬ IsRep D p} := by
  haveI : Infinite Z := by
    show Infinite (Finset ℚ)
    exact Infinite.of_injective (fun q : ℚ => ({q} : Finset ℚ)) Finset.singleton_injective
  exact Infinite.of_injective (fun a : Z => ⟨(a, a), not_isRep_diag D a⟩)
    (fun a b h => by simpa using congrArg (fun p => p.1.1) h)

open Classical in
noncomputable def eNot : {p // ¬ IsRep (pb D g) p} ≃ {p // ¬ IsRep D p} := by
  haveI := infinite_notRep (pb D g)
  haveI := infinite_notRep D
  letI : Denumerable {p // ¬ IsRep (pb D g) p} := Denumerable.ofEncodableOfInfinite _
  letI : Denumerable {p // ¬ IsRep D p} := Denumerable.ofEncodableOfInfinite _
  exact (Denumerable.eqv _).trans (Denumerable.eqv _).symm

open Classical in
noncomputable def piR : Equiv.Perm (Z × Z) := Equiv.subtypeCongr (eRep D g) (eNot D g)

theorem piR_rep {p : Z × Z} (hp : IsRep (pb D g) p) : piR D g p = rho D g p := by
  classical
  unfold piR
  simp [Equiv.subtypeCongr, Equiv.sumCompl, hp, eRep]
  rfl

open Classical in
noncomputable def flipR (p : Z × Z) : Bool :=
  if IsRep (pb D g) p then
    decide (¬ SS D (clusterSet D (g p.1) (g p.2)) (rho D g p).1 (g p.1)) else false

noncomputable def tauC (c : ℕ × (Z × Z) → Bool) : ℕ × (Z × Z) → Bool :=
  fun i => xor (c (i.1, piR D g i.2)) (flipR D g i.2)

theorem so_pb (hT : IsTreeRel D) (c : ℕ × (Z × Z) → Bool) (j : ℕ) (a b : Z) :
    sampledOrder D c j (g a) (g b) ↔ sampledOrder (pb D g) (tauC D g c) j a b := by
  by_cases hab : a = b
  · subst hab; simp [sampledOrder]
  have hT' : IsTreeRel (pb D g) := hT.comap g.toEmbedding
  have hgab : g a ≠ g b := g.injective.ne hab
  rw [so_iff hT c j hgab, so_iff hT' (tauC D g c) j hab]
  set r' := repPair (pb D g) a b with hr'
  have hrep : IsRep (pb D g) r' := isRep_rep hab
  have hcl : clusterSet (pb D g) r'.1 r'.2 = clusterSet (pb D g) a b := (rep_spec _ hab).2
  have hclD : clusterSet D (g r'.1) (g r'.2) = clusterSet D (g a) (g b) :=
    (cl_pb_iff D g _ _ _ _).mp hcl
  have hrho : rho D g r' = repPair D (g a) (g b) :=
    rep_congr D (g.injective.ne hrep.1) hgab hclD
  have htau : tauC D g c (j, r') = true ↔ (c (j, repPair D (g a) (g b)) = true ↔
      SS D (clusterSet D (g a) (g b)) (repPair D (g a) (g b)).1 (g r'.1)) := by
    unfold tauC flipR
    simp only
    rw [piR_rep D g hrep, if_pos hrep, hclD, hrho]
    by_cases hs : SS D (clusterSet D (g a) (g b)) (repPair D (g a) (g b)).1 (g r'.1) <;>
      cases c (j, repPair D (g a) (g b)) <;> simp [hs]
  rw [htau, ss_pb]
  set K := clusterSet D (g a) (g b)
  have hK : ∃ u v, u ≠ v ∧ K = clusterSet D u v := ⟨g a, g b, hgab, rfl⟩
  have hga : g a ∈ K := mem_cl_left _ _
  have hr1 : (repPair D (g a) (g b)).1 ∈ K := rep1_mem hT hgab
  have hgr : g r'.1 ∈ K := by
    have : r'.1 ∈ clusterSet (pb D g) a b := by rw [← hcl]; exact mem_cl_left _ _
    rw [cl_pb] at this; exact this
  have hx := ss_xor hT hK hga hr1 hgr
  rw [hx]
  by_cases hA : SS D K (g a) (repPair D (g a) (g b)).1 <;>
    by_cases hS : SS D K (repPair D (g a) (g b)).1 (g r'.1) <;> simp [hA, hS]

end Relabel


section Coin

instance fairCoin_prob : IsProbabilityMeasure fairCoin := by
  unfold fairCoin; infer_instance

instance coinMeasure_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  unfold fairCoin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply]

theorem fairCoin_xor (b : Bool) : fairCoin.map (fun x => xor x b) = fairCoin := by
  refine Measure.ext_of_singleton (fun a => ?_)
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a)]
  have : (fun x => xor x b) ⁻¹' {a} = {xor a b} := by
    ext x; cases x <;> cases a <;> cases b <;> simp
  rw [this, fairCoin_singleton, fairCoin_singleton]

theorem coin_reindex (π : Equiv.Perm (ℕ × (Z × Z))) :
    coinMeasure.map (fun c i => c (π i)) = coinMeasure := by
  unfold coinMeasure
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  have hm : Measurable (fun (c : ℕ × (Z × Z) → Bool) i => c (π i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have : (fun (c : ℕ × (Z × Z) → Bool) i => c (π i)) ⁻¹' (Set.pi (↑s) t) =
      Set.pi ↑(s.map π.toEmbedding) (fun i => t (π.symm i)) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image,
      Finset.mem_coe]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩; simpa using h x hx
    · intro h x hx; simpa using h (π x) ⟨x, hx, rfl⟩
  rw [this, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_map]
  simp

theorem coin_xor (f : ℕ × (Z × Z) → Bool) :
    coinMeasure.map (fun c i => xor (c i) (f i)) = coinMeasure := by
  unfold coinMeasure
  rw [Measure.infinitePi_map_pi (fun _ => fairCoin) (fun i => measurable_of_countable (fun x : Bool => xor x (f i)))]
  congr 1; funext i; exact fairCoin_xor _

theorem measurable_tauC (D : Z → Z → Z → Bool) (g : Equiv.Perm Z) : Measurable (tauC D g) :=
  measurable_pi_lambda _ (fun i =>
    (measurable_of_countable (fun x : Bool => xor x (flipR D g i.2))).comp (measurable_pi_apply _))

theorem coin_tau (D : Z → Z → Z → Bool) (g : Equiv.Perm Z) :
    coinMeasure.map (tauC D g) = coinMeasure := by
  let π' : Equiv.Perm (ℕ × (Z × Z)) := Equiv.prodCongr (Equiv.refl ℕ) (piR D g)
  have e : tauC D g = (fun c i => xor (c i) (flipR D g i.2)) ∘ (fun c i => c (π' i)) := by
    funext c i; rfl
  have hg : Measurable (fun (c : ℕ × (Z × Z) → Bool) (i : ℕ × (Z × Z)) => xor (c i) (flipR D g i.2)) :=
    measurable_pi_lambda _ (fun i =>
      (measurable_of_countable (fun x : Bool => xor x (flipR D g i.2))).comp (measurable_pi_apply _))
  have hf : Measurable (fun (c : ℕ × (Z × Z) → Bool) (i : ℕ × (Z × Z)) => c (π' i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  rw [e, ← Measure.map_map hg hf, coin_reindex, coin_xor (fun i => flipR D g i.2)]

end Coin

section Meas

theorem meas_coord (z u v : Z) : Measurable (fun D : Z → Z → Z → Bool => D z u v) :=
  (measurable_pi_apply v).comp ((measurable_pi_apply u).comp (measurable_pi_apply z))

theorem ms_iff {α : Type} [MeasurableSpace α] {P Q : α → Prop} (hP : MeasurableSet {x | P x})
    (hQ : MeasurableSet {x | Q x}) : MeasurableSet {x | P x ↔ Q x} := by
  have : {x | P x ↔ Q x} = ({x | P x} ∩ {x | Q x}) ∪ ({x | P x}ᶜ ∩ {x | Q x}ᶜ) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  rw [this]; exact (hP.inter hQ).union (hP.compl.inter hQ.compl)

theorem ms_mem_cl (z u v : Z) : MeasurableSet {D : Z → Z → Z → Bool | z ∈ clusterSet D u v} := by
  by_cases h : z = u ∨ z = v
  · have : {D : Z → Z → Z → Bool | z ∈ clusterSet D u v} = Set.univ := by
      ext D; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, clusterSet]; tauto
    rw [this]; exact MeasurableSet.univ
  · have : {D : Z → Z → Z → Bool | z ∈ clusterSet D u v} =
        (fun D : Z → Z → Z → Bool => D z u v) ⁻¹' {false} := by
      ext D; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, clusterSet]
      tauto
    rw [this]; exact meas_coord z u v (measurableSet_singleton _)

theorem ms_cl_eq (p q : Z × Z) :
    MeasurableSet {D : Z → Z → Z → Bool | clusterSet D p.1 p.2 = clusterSet D q.1 q.2} := by
  have : {D : Z → Z → Z → Bool | clusterSet D p.1 p.2 = clusterSet D q.1 q.2} =
      ⋂ z : Z, {D | z ∈ clusterSet D p.1 p.2 ↔ z ∈ clusterSet D q.1 q.2} := by
    ext D; simp only [Set.mem_setOf_eq, Set.mem_iInter]; exact Set.ext_iff
  rw [this]
  exact MeasurableSet.iInter (fun z => ms_iff (ms_mem_cl _ _ _) (ms_mem_cl _ _ _))

theorem rep_eq_iff (D : Z → Z → Z → Bool) {a b : Z} (hab : a ≠ b) (p : Z × Z) :
    repPair D a b = p ↔ ((p.1 ≠ p.2 ∧ clusterSet D p.1 p.2 = clusterSet D a b) ∧
      ∀ q : Z × Z, Encodable.encode q < Encodable.encode p →
        ¬ (q.1 ≠ q.2 ∧ clusterSet D q.1 q.2 = clusterSet D a b)) := by
  unfold repPair
  rw [dif_pos hab]
  set s : Set (Z × Z) := {p : Z × Z | p.1 ≠ p.2 ∧ clusterSet D p.1 p.2 = clusterSet D a b}
  have hs : s.Nonempty := ⟨(a, b), hab, rfl⟩
  constructor
  · rintro rfl
    refine ⟨Function.argminOn_mem _ s hs, fun q hq hqs => ?_⟩
    have := Function.argminOn_le (fun p : Z × Z => Encodable.encode p) s (a := q) hqs
    exact absurd hq (not_lt.mpr this)
  · rintro ⟨hp, hmin⟩
    have h1 := Function.argminOn_mem (fun p : Z × Z => Encodable.encode p) s hs
    have h2 := Function.argminOn_le (fun p : Z × Z => Encodable.encode p) s (a := p) hp
    have h3 : ¬ Encodable.encode (Function.argminOn (fun p : Z × Z => Encodable.encode p) s hs) <
        Encodable.encode p := fun hlt => hmin _ hlt h1
    exact Encodable.encode_injective (le_antisymm h2 (not_lt.mp h3))

theorem ms_rep_eq {a b : Z} (hab : a ≠ b) (p : Z × Z) :
    MeasurableSet {D : Z → Z → Z → Bool | repPair D a b = p} := by
  have : {D : Z → Z → Z → Bool | repPair D a b = p} =
      ({D | p.1 ≠ p.2} ∩ {D | clusterSet D p.1 p.2 = clusterSet D (a, b).1 (a, b).2}) ∩
        ⋂ q : Z × Z, {D | Encodable.encode q < Encodable.encode p →
          ¬ (q.1 ≠ q.2 ∧ clusterSet D q.1 q.2 = clusterSet D (a, b).1 (a, b).2)} := by
    ext D; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [rep_eq_iff D hab]
  rw [this]
  refine ((MeasurableSet.const _).inter (ms_cl_eq _ _)).inter (MeasurableSet.iInter (fun q => ?_))
  by_cases hq : Encodable.encode q < Encodable.encode p ∧ q.1 ≠ q.2
  · have : {D : Z → Z → Z → Bool | Encodable.encode q < Encodable.encode p →
        ¬ (q.1 ≠ q.2 ∧ clusterSet D q.1 q.2 = clusterSet D (a, b).1 (a, b).2)} =
        {D | clusterSet D q.1 q.2 = clusterSet D (a, b).1 (a, b).2}ᶜ := by
      ext D; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]; tauto
    rw [this]; exact (ms_cl_eq _ _).compl
  · have : {D : Z → Z → Z → Bool | Encodable.encode q < Encodable.encode p →
        ¬ (q.1 ≠ q.2 ∧ clusterSet D q.1 q.2 = clusterSet D (a, b).1 (a, b).2)} = Set.univ := by
      ext D; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; tauto
    rw [this]; exact MeasurableSet.univ

abbrev Ω0 : Type := (Z → Z → Z → Bool) × (ℕ × (Z × Z) → Bool)

open Classical in
theorem meas_so (j : ℕ) (a b : Z) :
    Measurable (fun ω : Ω0 => decide (sampledOrder ω.1 ω.2 j a b)) := by
  apply measurable_to_bool
  by_cases hab : a = b
  · have : (fun ω : Ω0 => decide (sampledOrder ω.1 ω.2 j a b)) ⁻¹' {true} = ∅ := by
      ext ω; simp [sampledOrder, hab]
    rw [this]; exact MeasurableSet.empty
  have : (fun ω : Ω0 => decide (sampledOrder ω.1 ω.2 j a b)) ⁻¹' {true} =
      ⋃ p : Z × Z, ((Prod.fst ⁻¹' {D | repPair D a b = p}) ∩
        {ω : Ω0 | (a = p.1 ∨ ω.1 p.2 a p.1 = true) ↔ ω.2 (j, p) = true}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_setOf_eq]
    unfold sampledOrder
    exact ⟨fun h => ⟨_, rfl, h.2⟩, fun ⟨p, hp, h⟩ => ⟨hab, by subst hp; exact h⟩⟩
  rw [this]
  refine MeasurableSet.iUnion (fun p => (measurable_fst (ms_rep_eq hab p)).inter (ms_iff ?_ ?_))
  · by_cases hp : a = p.1
    · have : {ω : Ω0 | a = p.1 ∨ ω.1 p.2 a p.1 = true} = Set.univ := by
        ext ω; simp [hp]
      rw [this]; exact MeasurableSet.univ
    · have : {ω : Ω0 | a = p.1 ∨ ω.1 p.2 a p.1 = true} =
          Prod.fst ⁻¹' ((fun D : Z → Z → Z → Bool => D p.2 a p.1) ⁻¹' {true}) := by
        ext ω; simp [hp]
      rw [this]; exact measurable_fst (meas_coord _ _ _ (measurableSet_singleton _))
  · have : {ω : Ω0 | ω.2 (j, p) = true} = Prod.snd ⁻¹' ((fun c : ℕ × (Z × Z) → Bool => c (j, p)) ⁻¹' {true}) := by
      ext ω; simp
    rw [this]; exact measurable_snd ((measurable_pi_apply _) (measurableSet_singleton _))

end Meas

end PhyloCSP.SOIAux

namespace PhyloCSP.SOIAux
open PhyloCSP

theorem pb_eq (D : Z → Z → Z → Bool) (g : Equiv.Perm Z) : pb D g = actRel g⁻¹ D := by
  funext a b c; simp [pb, actRel]

theorem meas_act (g : Equiv.Perm Z) : Measurable (actRel g) :=
  measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun b =>
    measurable_pi_lambda _ (fun c => meas_coord _ _ _)))

open Classical in
theorem meas_Psi (g : Z → Z) :
    Measurable (fun ω : Ω0 => fun (j : ℕ) (a b : Z) => decide (sampledOrder ω.1 ω.2 j (g a) (g b))) :=
  measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun a =>
    measurable_pi_lambda _ (fun b => meas_so j (g a) (g b))))

open Classical in
theorem invariance (μ : Measure (Z → Z → Z → Bool)) [IsProbabilityMeasure μ]
    (htree : ∀ᵐ D ∂μ, IsTreeRel D) (hinv : IsAutInvariant μ) (g : Equiv.Perm Z) (hg : g ∈ AutF) :
    (μ.prod coinMeasure).map (fun ω j a b => decide (sampledOrder ω.1 ω.2 j (g a) (g b))) =
      (μ.prod coinMeasure).map (fun ω j a b => decide (sampledOrder ω.1 ω.2 j a b)) := by
  set Ψ : Ω0 → ℕ → Z → Z → Bool := fun ω j a b => decide (sampledOrder ω.1 ω.2 j a b) with hΨdef
  have hΨ : Measurable Ψ := meas_Psi id
  have hF : Measurable (fun ω : Ω0 => fun (j : ℕ) (a b : Z) =>
      decide (sampledOrder ω.1 ω.2 j (g a) (g b))) := meas_Psi g
  ext S hS
  rw [Measure.map_apply hF hS, Measure.map_apply hΨ hS, Measure.prod_apply (hF hS),
    Measure.prod_apply (hΨ hS)]
  set h : (Z → Z → Z → Bool) → ENNReal := fun E => coinMeasure (Prod.mk E ⁻¹' (Ψ ⁻¹' S)) with hhdef
  have hh : Measurable h := measurable_measure_prodMk_left (hΨ hS)
  have step : ∀ᵐ D ∂μ, coinMeasure (Prod.mk D ⁻¹' ((fun ω : Ω0 => fun (j : ℕ) (a b : Z) =>
      decide (sampledOrder ω.1 ω.2 j (g a) (g b))) ⁻¹' S)) = h (actRel g⁻¹ D) := by
    filter_upwards [htree] with D hT
    have hset : Prod.mk D ⁻¹' ((fun ω : Ω0 => fun (j : ℕ) (a b : Z) =>
        decide (sampledOrder ω.1 ω.2 j (g a) (g b))) ⁻¹' S) =
        tauC D g ⁻¹' (Prod.mk (pb D g) ⁻¹' (Ψ ⁻¹' S)) := by
      ext c
      simp only [Set.mem_preimage]
      have : (fun (j : ℕ) (a b : Z) => decide (sampledOrder (D, c).1 (D, c).2 j (g a) (g b))) =
          Ψ (pb D g, tauC D g c) := by
        funext j a b
        simp only [hΨdef]
        exact decide_eq_decide.mpr (so_pb D g hT c j a b)
      rw [this]
    have hmeas : MeasurableSet (Prod.mk (pb D g) ⁻¹' (Ψ ⁻¹' S)) :=
      measurable_prodMk_left (hΨ hS)
    rw [hset, ← Measure.map_apply (measurable_tauC D g) hmeas, coin_tau, pb_eq]
  rw [lintegral_congr_ae step]
  rw [← lintegral_map hh (meas_act g⁻¹), hinv g⁻¹ (inv_mem hg)]

end PhyloCSP.SOIAux

open PhyloCSP PhyloCSP.SOIAux in
open Classical in
theorem solution (μ : Measure (Z → Z → Z → Bool)) (hμ : IsTransformationOfF μ)
    (hinv : IsAutInvariant μ) :
    haveI : IsProbabilityMeasure μ := hμ.1
    Measurable (fun ω : (Z → Z → Z → Bool) × (ℕ × (Z × Z) → Bool) =>
      fun (j : ℕ) (a b : Z) => decide (sampledOrder ω.1 ω.2 j a b)) ∧
    (∀ D : Z → Z → Z → Bool, IsTreeRel D → ∀ (c : ℕ × (Z × Z) → Bool) (j : ℕ),
      IsStrictTotalOrder Z (sampledOrder D c j)) ∧
    ∀ g ∈ AutF,
      (μ.prod coinMeasure).map (fun ω j a b => decide (sampledOrder ω.1 ω.2 j (g a) (g b))) =
        (μ.prod coinMeasure).map (fun ω j a b => decide (sampledOrder ω.1 ω.2 j a b)) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  exact ⟨meas_Psi id, fun D hT c j => so_order hT c j,
    fun g hg => invariance μ hμ.2 hinv g hg⟩
