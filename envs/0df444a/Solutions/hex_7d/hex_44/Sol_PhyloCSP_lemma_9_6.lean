-- Prove2me | solution 1 for PhyloCSP.lemma_9_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:59.350136+00:00
-- url     : https://prove2.me/submissions/494f4d30-ce90-44bd-ae2c-524d901346b5

import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_6a.hex_72.Def_PhyloCSP_ruleZ
import Mathlib
import Theorems.hex_92.hex_ef.Thm_PhyloCSP_corollary_8_2
import Theorems.hex_e4.hex_6a.Thm_PhyloCSP_deFinetti_contractable

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.L96Aux

/-- prefix below `m` -/
def pre (S : Finset ℚ) (m : WithTop ℚ) : Finset ℚ := S.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < m)

lemma leafJoin_eq (A B : Finset ℚ) : leafJoin A B = ((symmDiff A B).min, pre A (symmDiff A B).min) := rfl

lemma VtxLt_iff (u w : Vtx) : VtxLt u w ↔ w.1 < u.1 ∧ pre u.2 w.1 = w.2 := Iff.rfl

lemma pre_pre_of_le (S : Finset ℚ) {m m' : WithTop ℚ} (h : m' ≤ m) : pre (pre S m) m' = pre S m' := by
  ext a; simp only [pre, Finset.mem_filter]; constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, lt_of_lt_of_le h3 h⟩, h3⟩

lemma pre_symmDiff (S T : Finset ℚ) (m : WithTop ℚ) : pre (symmDiff S T) m = symmDiff (pre S m) (pre T m) := by
  ext a; simp only [pre, Finset.mem_filter, Finset.mem_symmDiff]; tauto

lemma pre_singleton_of_le {c : ℚ} {m : WithTop ℚ} (h : m ≤ (c : WithTop ℚ)) : pre {c} m = ∅ := by
  ext a; simp only [pre, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, h2⟩; exact absurd h2 (not_lt.2 h)

lemma pre_singleton_of_lt {c : ℚ} {m : WithTop ℚ} (h : (c : WithTop ℚ) < m) : pre {c} m = {c} := by
  ext a; simp only [pre, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, _⟩; exact h1
  · rintro rfl; exact ⟨rfl, h⟩

lemma pre_tog_of_le (S : Finset ℚ) {c : ℚ} {m : WithTop ℚ} (h : m ≤ (c : WithTop ℚ)) :
    pre (symmDiff S {c}) m = pre S m := by
  rw [pre_symmDiff, pre_singleton_of_le h]; exact symmDiff_bot _

lemma pre_tog_of_lt (S : Finset ℚ) {c : ℚ} {m : WithTop ℚ} (h : (c : WithTop ℚ) < m) :
    pre (symmDiff S {c}) m = symmDiff (pre S m) {c} := by
  rw [pre_symmDiff, pre_singleton_of_lt h]

lemma symmDiff_tog_tog (A B : Finset ℚ) (c : ℚ) :
    symmDiff (symmDiff A {c}) (symmDiff B {c}) = symmDiff A B := by
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]

lemma symmDiff_tog_left (A B : Finset ℚ) (c : ℚ) :
    symmDiff (symmDiff A {c}) B = symmDiff (symmDiff A B) {c} := by
  rw [symmDiff_assoc, symmDiff_comm ({c} : Finset ℚ) B, ← symmDiff_assoc]

lemma symmDiff_tog_right (A B : Finset ℚ) (c : ℚ) :
    symmDiff A (symmDiff B {c}) = symmDiff (symmDiff A B) {c} := by
  rw [symmDiff_assoc]

/-- if the min of `X` is below `c`, toggling `c` does not change the min -/
lemma min_tog_of_lt (X : Finset ℚ) (c : ℚ) (h : X.min < (c : WithTop ℚ)) :
    (symmDiff X {c}).min = X.min := by
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℚ, X.min = x0 := by
    cases hm : X.min with
    | top => rw [hm] at h; exact absurd h (not_lt.2 le_top)
    | coe x => exact ⟨x, rfl⟩
  rw [hx0] at h ⊢
  have hx0X : x0 ∈ X := Finset.mem_of_min hx0
  have hxc : x0 < c := by exact_mod_cast h
  apply le_antisymm
  · apply Finset.min_le
    rw [Finset.mem_symmDiff]; left; exact ⟨hx0X, by simp [hxc.ne]⟩
  · apply Finset.le_min
    intro y hy
    rw [Finset.mem_symmDiff] at hy
    rcases hy with ⟨hy, _⟩ | ⟨hy, _⟩
    · rw [← hx0]; exact Finset.min_le hy
    · rw [Finset.mem_singleton] at hy; subst hy; exact_mod_cast hxc.le

/-- two sets whose prefixes below `c` differ have symm-diff min below `c` -/
lemma min_lt_of_pre_ne (A B : Finset ℚ) (c : WithTop ℚ) (h : pre A c ≠ pre B c) :
    (symmDiff A B).min < c := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ symmDiff (pre A c) (pre B c) := by
    by_contra hne; push Not at hne
    exact h (symmDiff_eq_bot.1 (Finset.eq_empty_of_forall_notMem hne))
  rw [← pre_symmDiff] at hy
  simp only [pre, Finset.mem_filter] at hy
  exact lt_of_le_of_lt (Finset.min_le hy.1) hy.2

lemma pre_eq_of_le_min (A B : Finset ℚ) {m : WithTop ℚ} (h : m ≤ (symmDiff A B).min) :
    pre A m = pre B m := by
  by_contra hne
  exact absurd (min_lt_of_pre_ne A B m hne) (not_lt.2 h)

/-- criterion for automorphisms -/
lemma mem_AutF_of_vtx (g : Equiv.Perm Z) (φ : Vtx → Vtx) (hφ : Function.Injective φ)
    (hlt : ∀ u w, VtxLt (φ u) (φ w) ↔ VtxLt u w)
    (hj : ∀ A B : Z, leafJoin (g A) (g B) = φ (leafJoin A B)) : g ∈ AutF := by
  intro a b c
  unfold fraisseRel
  simp only [hj, hlt, hφ.eq_iff, g.injective.ne_iff]


/-! ### Toggles -/

def togS (c : ℚ) (Q S : Finset ℚ) : Finset ℚ := if pre S c = Q then symmDiff S {c} else S

lemma pre_togS_c (c : ℚ) (Q S : Finset ℚ) : pre (togS c Q S) c = pre S c := by
  unfold togS; split_ifs
  · exact pre_tog_of_le S le_rfl
  · rfl

lemma togS_invol (c : ℚ) (Q : Finset ℚ) : Function.Involutive (togS c Q) := by
  intro S
  have h1 := pre_togS_c c Q S
  by_cases h2 : pre S c = Q
  · have e1 : togS c Q S = symmDiff S {c} := if_pos h2
    have h3 : pre (togS c Q S) c = Q := h1.trans h2
    rw [show togS c Q (togS c Q S) = symmDiff (togS c Q S) {c} from if_pos h3, e1,
      symmDiff_assoc, symmDiff_self]; exact symmDiff_bot _
  · have e1 : togS c Q S = S := if_neg h2
    rw [e1, e1]

lemma pre_togS_of_lt (c : ℚ) (Q S : Finset ℚ) {m : WithTop ℚ} (h : (c : WithTop ℚ) < m) :
    pre (togS c Q S) m = togS c Q (pre S m) := by
  unfold togS
  rw [pre_pre_of_le S h.le]
  split_ifs
  · exact pre_tog_of_lt S h
  · rfl

lemma pre_togS_of_le (c : ℚ) (Q S : Finset ℚ) {m : WithTop ℚ} (h : m ≤ (c : WithTop ℚ)) :
    pre (togS c Q S) m = pre S m := by
  unfold togS; split_ifs
  · exact pre_tog_of_le S h
  · rfl

def togV (c : ℚ) (Q : Finset ℚ) (u : Vtx) : Vtx :=
  if (c : WithTop ℚ) < u.1 then (u.1, togS c Q u.2) else u

lemma togV_fst (c : ℚ) (Q : Finset ℚ) (u : Vtx) : (togV c Q u).1 = u.1 := by
  unfold togV; split_ifs <;> rfl

lemma togV_invol (c : ℚ) (Q : Finset ℚ) : Function.Involutive (togV c Q) := by
  intro u
  by_cases h1 : (c : WithTop ℚ) < u.1
  · have e1 : togV c Q u = (u.1, togS c Q u.2) := if_pos h1
    rw [e1]; unfold togV; rw [if_pos h1]; simp [togS_invol c Q u.2]
  · have e1 : togV c Q u = u := if_neg h1
    rw [e1, e1]

lemma togV_lt (c : ℚ) (Q : Finset ℚ) (u w : Vtx) : VtxLt (togV c Q u) (togV c Q w) ↔ VtxLt u w := by
  rw [VtxLt_iff, VtxLt_iff, togV_fst, togV_fst]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
    by_cases hw : (c : WithTop ℚ) < w.1
    · have hu : (c : WithTop ℚ) < u.1 := hw.trans h1
      simp only [togV, hu, hw, if_true] at h2
      rw [pre_togS_of_lt c Q _ hw] at h2
      exact (togS_invol c Q).injective h2
    · push Not at hw
      have : togV c Q w = w := by simp [togV, not_lt.2 hw]
      rw [this] at h2
      unfold togV at h2; split_ifs at h2
      · rwa [pre_togS_of_le c Q _ hw] at h2
      · exact h2
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
    by_cases hw : (c : WithTop ℚ) < w.1
    · have hu : (c : WithTop ℚ) < u.1 := hw.trans h1
      simp only [togV, hu, hw, if_true]
      rw [pre_togS_of_lt c Q _ hw, h2]
    · push Not at hw
      have : togV c Q w = w := by simp [togV, not_lt.2 hw]
      rw [this]
      unfold togV; split_ifs
      · rwa [pre_togS_of_le c Q _ hw]
      · exact h2

lemma togS_join (c : ℚ) (Q A B : Finset ℚ) :
    leafJoin (togS c Q A) (togS c Q B) = togV c Q (leafJoin A B) := by
  rw [leafJoin_eq, leafJoin_eq]
  by_cases hA : pre A c = Q <;> by_cases hB : pre B c = Q
  · -- both toggled
    have hAt : togS c Q A = symmDiff A {c} := by simp [togS, hA]
    have hBt : togS c Q B = symmDiff B {c} := by simp [togS, hB]
    rw [hAt, hBt, symmDiff_tog_tog]
    have hcm : (c : WithTop ℚ) ≤ (symmDiff A B).min := by
      by_contra hlt; push Not at hlt
      exact absurd (hA.trans hB.symm) (by
        intro he; exact absurd (pre_eq_of_le_min A B (le_refl _)) (by
          intro _; exact absurd he (by
            intro he2
            obtain ⟨y, hy, hyc⟩ : ∃ y ∈ symmDiff A B, (y : WithTop ℚ) < c := by
              cases hm : (symmDiff A B).min with
              | top => rw [hm] at hlt; exact absurd hlt (not_lt.2 le_top)
              | coe y => exact ⟨y, Finset.mem_of_min hm, by rw [← hm]; exact hlt⟩
            have : y ∈ symmDiff (pre A c) (pre B c) := by
              rw [← pre_symmDiff]; simp only [pre, Finset.mem_filter]; exact ⟨hy, hyc⟩
            rw [he2, symmDiff_self] at this; simp at this)))
    rcases hcm.lt_or_eq with hlt | heq
    · simp only [togV, hlt, if_true, Prod.mk.injEq, true_and]
      rw [pre_tog_of_lt A hlt]
      unfold togS; rw [pre_pre_of_le A hlt.le, if_pos hA]
    · rw [← heq]; simp only [togV, lt_irrefl, if_false]
      rw [pre_tog_of_le A le_rfl]
  · have hAt : togS c Q A = symmDiff A {c} := by simp [togS, hA]
    have hBt : togS c Q B = B := by simp [togS, hB]
    have hm : (symmDiff A B).min < (c : WithTop ℚ) :=
      min_lt_of_pre_ne A B c (by rw [hA]; exact Ne.symm hB)
    rw [hAt, hBt, symmDiff_tog_left, min_tog_of_lt _ _ hm, pre_tog_of_le A hm.le]
    simp [togV, not_lt.2 hm.le]
  · have hAt : togS c Q A = A := by simp [togS, hA]
    have hBt : togS c Q B = symmDiff B {c} := by simp [togS, hB]
    have hm : (symmDiff A B).min < (c : WithTop ℚ) :=
      min_lt_of_pre_ne A B c (by rw [hB]; exact hA)
    rw [hAt, hBt, symmDiff_tog_right, min_tog_of_lt _ _ hm]
    simp [togV, not_lt.2 hm.le]
  · have hAt : togS c Q A = A := by simp [togS, hA]
    have hBt : togS c Q B = B := by simp [togS, hB]
    rw [hAt, hBt]
    unfold togV; split_ifs with h
    · simp only [Prod.mk.injEq, true_and]
      unfold togS; rw [pre_pre_of_le A h.le, if_neg hA]
    · rfl

/-- the toggle automorphism -/
def tog (c : ℚ) (Q : Finset ℚ) : Equiv.Perm Z := Function.Involutive.toPerm (togS c Q) (togS_invol c Q)

lemma tog_apply (c : ℚ) (Q : Finset ℚ) (A : Z) : tog c Q A = togS c Q A := rfl

lemma tog_mem (c : ℚ) (Q : Finset ℚ) : tog c Q ∈ AutF :=
  mem_AutF_of_vtx _ (togV c Q) (togV_invol c Q).injective (togV_lt c Q) (fun A B => togS_join c Q A B)


/-! ### Local order maps -/

def mf (f : ℚ ≃o ℚ) (A : Finset ℚ) : Finset ℚ := A.image f

lemma mem_mf (f : ℚ ≃o ℚ) (A : Finset ℚ) (y : ℚ) : y ∈ mf f A ↔ f.symm y ∈ A := by
  unfold mf; rw [Finset.mem_image]; constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨f.symm y, h, by simp⟩

lemma mf_symm (f : ℚ ≃o ℚ) (A : Finset ℚ) : mf f.symm (mf f A) = A := by
  ext y; rw [mem_mf, mem_mf]; simp

lemma mf_injective (f : ℚ ≃o ℚ) : Function.Injective (mf f) := by
  intro A B h; rw [← mf_symm f A, h, mf_symm]

def wmap (f : ℚ ≃o ℚ) (m : WithTop ℚ) : WithTop ℚ := WithTop.map f m

lemma wmap_lt_iff (f : ℚ ≃o ℚ) (y : ℚ) (m : WithTop ℚ) :
    ((y : ℚ) : WithTop ℚ) < wmap f m ↔ ((f.symm y : ℚ) : WithTop ℚ) < m := by
  cases m with
  | top => simp [wmap]
  | coe m' =>
    simp only [wmap, WithTop.map_coe, WithTop.coe_lt_coe]
    rw [OrderIso.symm_apply_lt]

lemma wmap_strictMono (f : ℚ ≃o ℚ) {m m' : WithTop ℚ} : wmap f m < wmap f m' ↔ m < m' := by
  cases m with
  | top => cases m' <;> simp [wmap]
  | coe a => cases m' with
    | top => simp [wmap]
    | coe b => simp [wmap]

lemma wmap_injective (f : ℚ ≃o ℚ) : Function.Injective (wmap f) := by
  intro m m' h
  rcases lt_trichotomy m m' with h1 | h1 | h1
  · exact absurd h ((wmap_strictMono f).2 h1).ne
  · exact h1
  · exact absurd h ((wmap_strictMono f).2 h1).ne'

lemma mf_symmDiff (f : ℚ ≃o ℚ) (A B : Finset ℚ) : symmDiff (mf f A) (mf f B) = mf f (symmDiff A B) := by
  ext y; simp only [Finset.mem_symmDiff, mem_mf]

lemma min_mf (f : ℚ ≃o ℚ) (X : Finset ℚ) : (mf f X).min = wmap f X.min := by
  cases hm : X.min with
  | top =>
    have : X = ∅ := Finset.min_eq_top.1 hm
    subst this; simp [mf, wmap]
  | coe x =>
    have hx : x ∈ X := Finset.mem_of_min hm
    simp only [wmap, WithTop.map_coe]
    apply le_antisymm
    · apply Finset.min_le; rw [mem_mf]; simpa using hx
    · apply Finset.le_min; intro y hy; rw [mem_mf] at hy
      have := Finset.min_le hy; rw [hm] at this
      have h2 : x ≤ f.symm y := by exact_mod_cast this
      have : f x ≤ y := by rw [← f.le_iff_le] at h2; simpa using h2
      exact_mod_cast this

lemma pre_mf (f : ℚ ≃o ℚ) (A : Finset ℚ) (m : WithTop ℚ) : pre (mf f A) (wmap f m) = mf f (pre A m) := by
  ext y; simp only [pre, Finset.mem_filter, mem_mf, wmap_lt_iff]

def lo (A : Finset ℚ) (s : ℚ) : Finset ℚ := A.filter (fun a => a ≤ s)

lemma lo_symmDiff (A B : Finset ℚ) (s : ℚ) : lo (symmDiff A B) s = symmDiff (lo A s) (lo B s) := by
  ext a; simp only [lo, Finset.mem_filter, Finset.mem_symmDiff]; tauto

section fix
variable {s : ℚ} {f : ℚ ≃o ℚ} (hf : ∀ x ≤ s, f x = x)
include hf

lemma fsymm_fix : ∀ x ≤ s, f.symm x = x := by
  intro x hx; conv_lhs => rw [← hf x hx]
  simp

lemma f_le_iff (x : ℚ) : f x ≤ s ↔ x ≤ s := by
  constructor
  · intro h; by_contra hx; push Not at hx
    have : f s < f x := f.lt_iff_lt.2 hx
    rw [hf s le_rfl] at this; exact absurd h (not_le.2 this)
  · intro h; rw [hf x h]; exact h

lemma lo_mf (A : Finset ℚ) : lo (mf f A) s = lo A s := by
  ext y; simp only [lo, Finset.mem_filter, mem_mf]; constructor
  · rintro ⟨h1, h2⟩; rw [fsymm_fix hf y h2] at h1; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [fsymm_fix hf y h2]; exact ⟨h1, h2⟩

lemma pre_mf_of_le (A : Finset ℚ) {m : WithTop ℚ} (hm : m ≤ (s : WithTop ℚ)) : pre (mf f A) m = pre A m := by
  ext y; simp only [pre, Finset.mem_filter, mem_mf]; constructor
  · rintro ⟨h1, h2⟩
    have : y ≤ s := by exact_mod_cast (h2.trans_le hm).le
    rw [fsymm_fix hf y this] at h1; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have : y ≤ s := by exact_mod_cast (h2.trans_le hm).le
    rw [fsymm_fix hf y this]; exact ⟨h1, h2⟩

lemma wmap_gt (m : WithTop ℚ) (hm : (s : WithTop ℚ) < m) : (s : WithTop ℚ) < wmap f m := by
  cases m with
  | top => simp [wmap]
  | coe a =>
    simp only [wmap, WithTop.map_coe, WithTop.coe_lt_coe] at hm ⊢
    have := f.lt_iff_lt.2 hm; rwa [hf s le_rfl] at this

end fix

/-- if two finsets agree up to `s` and the min of the first is `≤ s`, their mins agree -/
lemma min_eq_of_lo_eq (X X' : Finset ℚ) (s : ℚ) (h : lo X s = lo X' s) (hm : X.min ≤ (s : WithTop ℚ)) :
    X'.min = X.min := by
  obtain ⟨x, hx⟩ : ∃ x : ℚ, X.min = x := by
    cases h' : X.min with
    | top => rw [h'] at hm; simp at hm
    | coe x => exact ⟨x, rfl⟩
  rw [hx] at hm ⊢
  have hxs : x ≤ s := by exact_mod_cast hm
  have hxX : x ∈ X := Finset.mem_of_min hx
  have hxX' : x ∈ X' := by
    have : x ∈ lo X s := by simp [lo, hxX, hxs]
    rw [h] at this; exact (Finset.mem_filter.1 this).1
  apply le_antisymm (Finset.min_le hxX')
  apply Finset.le_min; intro y hy
  by_cases hys : y ≤ s
  · have : y ∈ lo X' s := by simp [lo, hy, hys]
    rw [← h] at this
    have := Finset.min_le (Finset.mem_filter.1 this).1; rwa [hx] at this
  · push Not at hys; exact_mod_cast (hxs.trans hys.le)

lemma min_le_of_lo_ne (A B : Finset ℚ) (s : ℚ) (h : lo A s ≠ lo B s) : (symmDiff A B).min ≤ (s : WithTop ℚ) := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ symmDiff (lo A s) (lo B s) := by
    by_contra hne; push Not at hne
    exact h (symmDiff_eq_bot.1 (Finset.eq_empty_of_forall_notMem hne))
  rw [← lo_symmDiff] at hy
  simp only [lo, Finset.mem_filter] at hy
  exact (Finset.min_le hy.1).trans (by exact_mod_cast hy.2)

lemma lt_min_of_lo_eq (A B : Finset ℚ) (s : ℚ) (h : lo A s = lo B s) : (s : WithTop ℚ) < (symmDiff A B).min := by
  by_contra hle; push Not at hle
  obtain ⟨x, hx⟩ : ∃ x : ℚ, (symmDiff A B).min = x := by
    cases h' : (symmDiff A B).min with
    | top => rw [h'] at hle; simp at hle
    | coe x => exact ⟨x, rfl⟩
  have hxm := Finset.mem_of_min hx
  rw [hx] at hle
  have hxs : x ≤ s := by exact_mod_cast hle
  have : x ∈ lo (symmDiff A B) s := by simp only [lo, Finset.mem_filter]; exact ⟨hxm, hxs⟩
  rw [lo_symmDiff, h, symmDiff_self] at this; simp at this

lemma lo_pre (A : Finset ℚ) (s : ℚ) (m : WithTop ℚ) (h : (s : WithTop ℚ) < m) : lo (pre A m) s = lo A s := by
  ext y; simp only [lo, pre, Finset.mem_filter]; constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, lt_of_le_of_lt (by exact_mod_cast h3) h⟩, h3⟩

def LS (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (A : Finset ℚ) : Finset ℚ := if lo A s = P0 then mf f A else A

def LV (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (u : Vtx) : Vtx :=
  if (s : WithTop ℚ) < u.1 ∧ lo u.2 s = P0 then (wmap f u.1, mf f u.2) else u

section fix2
variable {s : ℚ} {P0 : Finset ℚ} {f : ℚ ≃o ℚ} (hf : ∀ x ≤ s, f x = x)
include hf

lemma hf_symm : ∀ x ≤ s, f.symm x = x := fsymm_fix hf

lemma LS_inv (A : Finset ℚ) : LS s P0 f.symm (LS s P0 f A) = A := by
  unfold LS
  by_cases h : lo A s = P0
  · rw [if_pos h, if_pos ((lo_mf hf A).trans h), mf_symm f A]
  · rw [if_neg h, if_neg h]

lemma LS_inv' (A : Finset ℚ) : LS s P0 f (LS s P0 f.symm A) = A := by
  have := LS_inv (P0 := P0) (hf_symm hf) A; simpa using this

lemma LV_inv (u : Vtx) : LV s P0 f.symm (LV s P0 f u) = u := by
  unfold LV
  by_cases h : (s : WithTop ℚ) < u.1 ∧ lo u.2 s = P0
  · rw [if_pos h, if_pos ⟨wmap_gt hf _ h.1, (lo_mf hf _).trans h.2⟩]
    have e1 : wmap f.symm (wmap f u.1) = u.1 := by
      cases u.1 <;> simp [wmap]
    rw [e1, mf_symm]
  · rw [if_neg h, if_neg h]

lemma LS_join (A B : Finset ℚ) : leafJoin (LS s P0 f A) (LS s P0 f B) = LV s P0 f (leafJoin A B) := by
  rw [leafJoin_eq, leafJoin_eq]
  by_cases hA : lo A s = P0 <;> by_cases hB : lo B s = P0
  · have e1 : LS s P0 f A = mf f A := if_pos hA
    have e2 : LS s P0 f B = mf f B := if_pos hB
    rw [e1, e2, mf_symmDiff, min_mf, pre_mf]
    have hsm : (s : WithTop ℚ) < (symmDiff A B).min := lt_min_of_lo_eq A B s (hA.trans hB.symm)
    unfold LV; rw [if_pos ⟨hsm, (lo_pre A s _ hsm).trans hA⟩]
  · have e1 : LS s P0 f A = mf f A := if_pos hA
    have e2 : LS s P0 f B = B := if_neg hB
    have hm : (symmDiff A B).min ≤ (s : WithTop ℚ) := min_le_of_lo_ne A B s (by rw [hA]; exact Ne.symm hB)
    have hmin : (symmDiff (mf f A) B).min = (symmDiff A B).min :=
      min_eq_of_lo_eq _ _ s (by rw [lo_symmDiff, lo_symmDiff, lo_mf hf]) hm
    rw [e1, e2, hmin, pre_mf_of_le hf A hm]
    unfold LV; rw [if_neg (fun h => absurd h.1 (not_lt.2 hm))]
  · have e1 : LS s P0 f A = A := if_neg hA
    have e2 : LS s P0 f B = mf f B := if_pos hB
    have hm : (symmDiff A B).min ≤ (s : WithTop ℚ) := min_le_of_lo_ne A B s (by rw [hB]; exact hA)
    have hmin : (symmDiff A (mf f B)).min = (symmDiff A B).min :=
      min_eq_of_lo_eq _ _ s (by rw [lo_symmDiff, lo_symmDiff, lo_mf hf]) hm
    rw [e1, e2, hmin]
    unfold LV; rw [if_neg (fun h => absurd h.1 (not_lt.2 hm))]
  · have e1 : LS s P0 f A = A := if_neg hA
    have e2 : LS s P0 f B = B := if_neg hB
    rw [e1, e2]
    unfold LV
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hA ((lo_pre A s _ h1).symm.trans h2)

lemma LV_lt (u w : Vtx) : VtxLt (LV s P0 f u) (LV s P0 f w) ↔ VtxLt u w := by
  rw [VtxLt_iff, VtxLt_iff]
  by_cases hu : (s : WithTop ℚ) < u.1 ∧ lo u.2 s = P0 <;>
    by_cases hw : (s : WithTop ℚ) < w.1 ∧ lo w.2 s = P0
  · have e1 : LV s P0 f u = (wmap f u.1, mf f u.2) := if_pos hu
    have e2 : LV s P0 f w = (wmap f w.1, mf f w.2) := if_pos hw
    rw [e1, e2]; dsimp only
    rw [wmap_strictMono, pre_mf, (mf_injective f).eq_iff]
  · have e1 : LV s P0 f u = (wmap f u.1, mf f u.2) := if_pos hu
    have e2 : LV s P0 f w = w := if_neg hw
    rw [e1, e2]; dsimp only
    by_cases hws : w.1 ≤ (s : WithTop ℚ)
    · rw [pre_mf_of_le hf _ hws]
      have h1 : w.1 < wmap f u.1 := lt_of_le_of_lt hws (wmap_gt hf _ hu.1)
      have h2 : w.1 < u.1 := lt_of_le_of_lt hws hu.1
      simp [h1, h2]
    · push Not at hws
      constructor
      · rintro ⟨_, h2⟩
        exact absurd ⟨hws, by rw [← h2, lo_pre _ s _ hws, lo_mf hf]; exact hu.2⟩ hw
      · rintro ⟨_, h2⟩
        exact absurd ⟨hws, by rw [← h2, lo_pre _ s _ hws]; exact hu.2⟩ hw
  · have e1 : LV s P0 f u = u := if_neg hu
    have e2 : LV s P0 f w = (wmap f w.1, mf f w.2) := if_pos hw
    rw [e1, e2]; dsimp only
    constructor
    · rintro ⟨h1, h2⟩
      have hsu : (s : WithTop ℚ) < u.1 := (wmap_gt hf _ hw.1).trans h1
      exact absurd ⟨hsu, by rw [← lo_pre u.2 s _ (wmap_gt hf _ hw.1), h2, lo_mf hf]; exact hw.2⟩ hu
    · rintro ⟨h1, h2⟩
      exact absurd ⟨hw.1.trans h1, by rw [← lo_pre u.2 s _ hw.1, h2]; exact hw.2⟩ hu
  · have e1 : LV s P0 f u = u := if_neg hu
    have e2 : LV s P0 f w = w := if_neg hw
    rw [e1, e2]

end fix2

/-- the local order automorphism -/
def Lperm (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (hf : ∀ x ≤ s, f x = x) : Equiv.Perm Z where
  toFun := LS s P0 f
  invFun := LS s P0 f.symm
  left_inv := fun A => LS_inv hf A
  right_inv := fun A => LS_inv' hf A

lemma Lperm_apply (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (hf : ∀ x ≤ s, f x = x) (A : Z) :
    Lperm s P0 f hf A = LS s P0 f A := rfl

lemma Lperm_mem (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (hf : ∀ x ≤ s, f x = x) : Lperm s P0 f hf ∈ AutF :=
  mem_AutF_of_vtx _ (LV s P0 f) (Function.LeftInverse.injective (LV_inv hf)) (LV_lt hf)
    (fun A B => LS_join hf A B)


/-! ### Order isomorphisms of ℚ -/

lemma exists_oiso_one (s a b : ℚ) (ha : s < a) (hb : s < b) :
    ∃ f : ℚ ≃o ℚ, (∀ x ≤ s, f x = x) ∧ f a = b := by
  set l : ℚ := (b - s) / (a - s) with hl
  have hlpos : 0 < l := div_pos (by linarith) (by linarith)
  let F : ℚ → ℚ := fun x => if x ≤ s then x else s + (x - s) * l
  let G : ℚ → ℚ := fun y => if y ≤ s then y else s + (y - s) / l
  have hF : StrictMono F := by
    intro x y hxy
    simp only [F]
    split_ifs with h1 h2 h2
    · exact hxy
    · push Not at h2; nlinarith
    · exact absurd (hxy.le.trans h2) h1
    · push Not at h1 h2; nlinarith
  have hFG : Function.RightInverse G F := by
    intro y; simp only [F, G]
    by_cases hy : y ≤ s
    · simp [hy]
    · push Not at hy
      have h1 : ¬ (s + (y - s) / l ≤ s) := by
        push Not; have : 0 < (y - s) / l := div_pos (by linarith) hlpos; linarith
      rw [if_neg (not_le.2 hy), if_neg h1]; field_simp; ring
  refine ⟨StrictMono.orderIsoOfRightInverse F hF G hFG, ?_, ?_⟩
  · intro x hx; show F x = x; simp [F, hx]
  · show F a = b; simp only [F, if_neg (not_le.2 ha), hl]
    have : a - s ≠ 0 := by linarith
    rw [div_eq_mul_inv, mul_comm (b - s), ← mul_assoc, mul_inv_cancel₀ this, one_mul]; ring

lemma exists_oiso (s : ℚ) (t t' : ℕ → ℚ) (ht : StrictMono t) (ht' : StrictMono t') (h0 : s < t 0)
    (h0' : s < t' 0) : ∀ n : ℕ, ∃ f : ℚ ≃o ℚ, (∀ x ≤ s, f x = x) ∧ ∀ i < n, f (t i) = t' i := by
  intro n
  induction n with
  | zero => exact ⟨OrderIso.refl ℚ, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨f, hf1, hf2⟩ := ih
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      obtain ⟨g, hg1, hg2⟩ := exists_oiso_one s (t 0) (t' 0) h0 h0'
      exact ⟨g, hg1, fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hg2⟩
    · have ha : t' (n - 1) < f (t n) := by
        rw [← hf2 (n - 1) (by omega)]; exact f.lt_iff_lt.2 (ht (by omega))
      obtain ⟨g, hg1, hg2⟩ := exists_oiso_one (t' (n - 1)) (f (t n)) (t' n) ha (ht' (by omega))
      refine ⟨f.trans g, ?_, ?_⟩
      · intro x hx
        simp only [OrderIso.trans_apply]
        rw [hf1 x hx]
        apply hg1
        have : s < t' (n-1) := lt_of_lt_of_le h0' (ht'.monotone (Nat.zero_le _))
        linarith
      · intro i hi
        simp only [OrderIso.trans_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · rw [hf2 i hi]; exact hg1 _ (ht'.monotone (by omega))
        · subst hi; exact hg2

end PhyloCSP.L96Aux

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace PhyloCSP.L96Aux

section Real
set_option linter.unusedSectionVars false
variable {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]

lemma intg {f : Ξ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact h x))

lemma sq_integral_le {g : Ξ → ℝ} (hg : Measurable g) (C : ℝ) (h : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set E := ∫ x, g x ∂μ
  have hgi : Integrable g μ := intg hg C h
  have hg2 : Integrable (fun x => g x ^ 2) μ := intg (hg.pow_const 2) (C ^ 2) (fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2)
  have h0 : 0 ≤ ∫ x, (g x - E) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hexp : ∀ x, (g x - E) ^ 2 = g x ^ 2 - 2 * E * g x + E ^ 2 := fun x => by ring
  simp_rw [hexp] at h0
  have i1 : Integrable (fun x => g x ^ 2 - 2 * E * g x) μ := hg2.sub (hgi.const_mul _)
  rw [integral_add i1 (integrable_const _), integral_sub hg2 (hgi.const_mul _),
    integral_const_mul, integral_const] at h0
  simp only [probReal_univ, one_mul, smul_eq_mul] at h0
  have : ∫ a, g a ∂μ = E := rfl
  rw [this] at h0
  nlinarith

/-- the abstract real "conditionally iid" data: indicators `ι i` and the directing value `t` -/
structure RCI (ι : ℕ → Ξ → ℝ) (t : Ξ → ℝ) (μ : Measure Ξ) : Prop where
  mι : ∀ i, Measurable (ι i)
  mt : Measurable t
  ι0 : ∀ i x, 0 ≤ ι i x
  ι1 : ∀ i x, ι i x ≤ 1
  ιsq : ∀ i x, ι i x * ι i x = ι i x
  t0 : ∀ x, 0 ≤ t x
  t1 : ∀ x, t x ≤ 1
  h1 : ∀ i, ∫ x, ι i x ∂μ = ∫ x, t x ∂μ
  h2 : ∀ i j, i ≠ j → ∫ x, ι i x * ι j x ∂μ = ∫ x, t x * t x ∂μ
  h3 : ∀ i, ∫ x, ι i x * t x ∂μ = ∫ x, t x * t x ∂μ

variable {ι : ℕ → Ξ → ℝ} {t : Ξ → ℝ}

lemma RCI.absι (h : RCI ι t μ) (i : ℕ) (x : Ξ) : |ι i x| ≤ 1 := abs_le.2 ⟨by linarith [h.ι0 i x], h.ι1 i x⟩
lemma RCI.abst (h : RCI ι t μ) (x : Ξ) : |t x| ≤ 1 := abs_le.2 ⟨by linarith [h.t0 x], h.t1 x⟩

lemma RCI.intι (h : RCI ι t μ) (i : ℕ) : Integrable (ι i) μ := intg (h.mι i) 1 (h.absι i)
lemma RCI.intt (h : RCI ι t μ) : Integrable t μ := intg h.mt 1 h.abst
lemma RCI.intιι (h : RCI ι t μ) (i j : ℕ) : Integrable (fun x => ι i x * ι j x) μ :=
  intg ((h.mι i).mul (h.mι j)) 1 (fun x => by rw [abs_mul]; nlinarith [h.absι i x, h.absι j x, abs_nonneg (ι i x), abs_nonneg (ι j x)])
lemma RCI.intιt (h : RCI ι t μ) (i : ℕ) : Integrable (fun x => ι i x * t x) μ :=
  intg ((h.mι i).mul h.mt) 1 (fun x => by rw [abs_mul]; nlinarith [h.absι i x, h.abst x, abs_nonneg (ι i x), abs_nonneg (t x)])
lemma RCI.inttt (h : RCI ι t μ) : Integrable (fun x => t x * t x) μ :=
  intg (h.mt.mul h.mt) 1 (fun x => by rw [abs_mul]; nlinarith [h.abst x, abs_nonneg (t x)])

lemma RCI.cross (h : RCI ι t μ) (i j : ℕ) :
    ∫ x, (ι i x - t x) * (ι j x - t x) ∂μ =
      if i = j then (∫ x, t x ∂μ) - ∫ x, t x * t x ∂μ else 0 := by
  have hexp : ∀ x, (ι i x - t x) * (ι j x - t x) =
      ι i x * ι j x - ι i x * t x - (ι j x * t x - t x * t x) := fun x => by ring
  simp_rw [hexp]
  have i1 : Integrable (fun x => ι i x * ι j x - ι i x * t x) μ := (h.intιι i j).sub (h.intιt i)
  have i2 : Integrable (fun x => ι j x * t x - t x * t x) μ := (h.intιt j).sub h.inttt
  rw [integral_sub i1 i2, integral_sub (h.intιι i j) (h.intιt i), integral_sub (h.intιt j) h.inttt, h.h3 i, h.h3 j]
  split_ifs with hij
  · subst hij; simp_rw [h.ιsq]; rw [h.h1]; ring
  · rw [h.h2 i j hij]; ring

lemma RCI.sumsq (h : RCI ι t μ) (N : ℕ) :
    ∫ x, (∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2 ∂μ ≤ N := by
  have hexp : ∀ x, (∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2 =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (ι i x - t x) * (ι j x - t x) := fun x => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  have hint : ∀ i j, Integrable (fun x => (ι i x - t x) * (ι j x - t x)) μ := fun i j =>
    intg (((h.mι i).sub h.mt).mul ((h.mι j).sub h.mt)) 4 (fun x => by
      rw [abs_mul]
      have a1 : |ι i x - t x| ≤ 2 := (abs_sub _ _).trans (by linarith [h.absι i x, h.abst x])
      have a2 : |ι j x - t x| ≤ 2 := (abs_sub _ _).trans (by linarith [h.absι j x, h.abst x])
      nlinarith [abs_nonneg (ι i x - t x), abs_nonneg (ι j x - t x)])
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [fun i => integral_finsetSum (Finset.range N) (fun j _ => hint i j), h.cross]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.1 hi), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : ∫ x, t x ∂μ ≤ 1 := by
    calc ∫ x, t x ∂μ ≤ ∫ _x, (1:ℝ) ∂μ := integral_mono h.intt (integrable_const _) h.t1
      _ = 1 := by simp
  have e2 : 0 ≤ ∫ x, t x * t x ∂μ := integral_nonneg (fun x => mul_self_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

lemma RCI.average (h : RCI ι t μ) {φ : Ξ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (c : ℝ) (hc : ∀ j, ∫ x, φ x * ι j x ∂μ = c) : c = ∫ x, φ x * t x ∂μ := by
  have habsφ : ∀ x, |φ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hφ0 x], hφ1 x⟩
  have intφι : ∀ j, Integrable (fun x => φ x * ι j x) μ := fun j =>
    intg (hφ.mul (h.mι j)) 1 (fun x => by rw [abs_mul]; nlinarith [habsφ x, h.absι j x, abs_nonneg (φ x), abs_nonneg (ι j x)])
  have intφt : Integrable (fun x => φ x * t x) μ :=
    intg (hφ.mul h.mt) 1 (fun x => by rw [abs_mul]; nlinarith [habsφ x, h.abst x, abs_nonneg (φ x), abs_nonneg (t x)])
  set d := c - ∫ x, φ x * t x ∂μ
  have key : ∀ N : ℕ, 1 ≤ N → d ^ 2 ≤ 1 / N := by
    intro N hN
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN
    set g : Ξ → ℝ := fun x => φ x * ∑ i ∈ Finset.range N, (ι i x - t x)
    have hgm : Measurable g := hφ.mul (Finset.measurable_sum _ (fun i _ => (h.mι i).sub h.mt))
    have hsumb : ∀ x, |∑ i ∈ Finset.range N, (ι i x - t x)| ≤ 2 * N := by
      intro x
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range N, |ι i x - t x| ≤ ∑ _i ∈ Finset.range N, (2:ℝ) :=
            Finset.sum_le_sum (fun i _ => (abs_sub _ _).trans (by linarith [h.absι i x, h.abst x]))
        _ = 2 * N := by simp; ring
    have hgb : ∀ x, |g x| ≤ 2 * N := fun x => by
      simp only [g]; rw [abs_mul]; nlinarith [habsφ x, hsumb x, abs_nonneg (φ x), abs_nonneg (∑ i ∈ Finset.range N, (ι i x - t x))]
    have hint_g : ∫ x, g x ∂μ = N * d := by
      simp only [g, Finset.mul_sum]
      have : ∀ i, Integrable (fun x => φ x * (ι i x - t x)) μ := fun i => by
        have := (intφι i).sub intφt; refine this.congr (ae_of_all _ (fun x => ?_)); simp only [Pi.sub_apply]; ring
      rw [integral_finsetSum _ (fun i _ => this i)]
      have e : ∀ i, ∫ x, φ x * (ι i x - t x) ∂μ = d := fun i => by
        have : (fun x => φ x * (ι i x - t x)) = fun x => φ x * ι i x - φ x * t x := by ext x; ring
        rw [this, integral_sub (intφι i) intφt, hc]
      simp_rw [e]; simp
    have hJ := sq_integral_le (μ := μ) hgm (2 * N) hgb
    rw [hint_g] at hJ
    have hle : ∫ x, g x ^ 2 ∂μ ≤ ∫ x, (∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2 ∂μ := by
      apply integral_mono
      · exact intg (hgm.pow_const 2) ((2 * N) ^ 2) (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb x) 2)
      · exact intg ((Finset.measurable_sum _ (fun i _ => (h.mι i).sub h.mt)).pow_const 2) ((2 * N) ^ 2)
          (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsumb x) 2)
      · intro x; simp only [g]; rw [mul_pow]
        have : φ x ^ 2 ≤ 1 := by nlinarith [hφ0 x, hφ1 x]
        nlinarith [sq_nonneg (∑ i ∈ Finset.range N, (ι i x - t x))]
    have hS := h.sumsq N
    have : (N * d) ^ 2 ≤ N := hJ.trans (hle.trans hS)
    rw [le_div_iff₀ hNpos]
    nlinarith
  by_contra hne
  have hd : d ≠ 0 := sub_ne_zero.2 hne
  have hd2 : 0 < d ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / d ^ 2)
  have hN1 : 1 ≤ N := by
    have : (0:ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have := key N hN1
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  rw [le_div_iff₀ hNpos] at this
  rw [div_lt_iff₀ hd2] at hN
  linarith

lemma RCI.sumsqI (h : RCI ι t μ) (N : ℕ) :
    ∫ x, (∑ i ∈ Finset.range N, ι i x) ^ 2 ∂μ = N * ∫ x, t x ∂μ + (N * N - N) * ∫ x, t x * t x ∂μ := by
  have hexp : ∀ x, (∑ i ∈ Finset.range N, ι i x) ^ 2 =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ι i x * ι j x := fun x => by rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h.intιι i j))]
  simp_rw [fun i => integral_finsetSum (Finset.range N) (fun j _ => h.intιι i j)]
  have e : ∀ i j, ∫ x, ι i x * ι j x ∂μ =
      if i = j then ∫ x, t x ∂μ else ∫ x, t x * t x ∂μ := by
    intro i j; split_ifs with hij
    · subst hij; simp_rw [h.ιsq]; exact h.h1 i
    · exact h.h2 i j hij
  simp_rw [e]
  have : ∀ i ∈ Finset.range N, (∑ j ∈ Finset.range N, if i = j then ∫ x, t x ∂μ else ∫ x, t x * t x ∂μ) =
      ∫ x, t x ∂μ + (N - 1) * ∫ x, t x * t x ∂μ := by
    intro i hi
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq (Finset.range N) i, if_pos hi]
    rw [Finset.filter_ne (Finset.range N) i, Finset.card_erase_of_mem hi, Finset.card_range]
    simp only [Finset.card_singleton, one_smul, nsmul_eq_mul]
    have : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 => by simp [h0] at hi)
    rw [Nat.cast_sub this]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma RCI.compare {ι' : ℕ → Ξ → ℝ} {t' : Ξ → ℝ} (h : RCI ι t μ) (h' : RCI ι' t' μ)
    (hm : ∫ x, t x ∂μ = ∫ x, t' x ∂μ) (ha : ∫ x, t x * t x ∂μ = ∫ x, t' x * t' x ∂μ)
    (hmix : ∀ i j, ∫ x, t x * t x ∂μ ≤ ∫ x, ι i x * ι' j x ∂μ) : t =ᵐ[μ] t' := by
  set m := ∫ x, t x ∂μ
  set a := ∫ x, t x * t x ∂μ
  have hm1 : m ≤ 1 := by
    calc m ≤ ∫ _x, (1:ℝ) ∂μ := integral_mono h.intt (integrable_const _) h.t1
      _ = 1 := by simp
  have ha0 : 0 ≤ a := integral_nonneg (fun x => mul_self_nonneg _)
  have hD : Measurable (fun x => (t x - t' x) ^ 2) := (h.mt.sub h'.mt).pow_const 2
  have hDi : Integrable (fun x => (t x - t' x) ^ 2) μ := intg hD 4 (fun x => by
    rw [abs_pow]
    have : |t x - t' x| ≤ 2 := (abs_sub _ _).trans (by linarith [h.abst x, h'.abst x])
    nlinarith [abs_nonneg (t x - t' x)])
  have key : ∀ N : ℕ, 1 ≤ N → ∫ x, (t x - t' x) ^ 2 ∂μ ≤ 12 / N := by
    intro N hN
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN
    set S : Ξ → ℝ := fun x => ∑ i ∈ Finset.range N, ι i x
    set S' : Ξ → ℝ := fun x => ∑ i ∈ Finset.range N, ι' i x
    have mS : Measurable S := Finset.measurable_sum _ (fun i _ => h.mι i)
    have mS' : Measurable S' := Finset.measurable_sum _ (fun i _ => h'.mι i)
    have bS : ∀ x, |S x| ≤ N := fun x => by
      simp only [S]; rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => h.ι0 i x))]
      calc ∑ i ∈ Finset.range N, ι i x ≤ ∑ _i ∈ Finset.range N, (1:ℝ) := Finset.sum_le_sum (fun i _ => h.ι1 i x)
        _ = N := by simp
    have bS' : ∀ x, |S' x| ≤ N := fun x => by
      simp only [S']; rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => h'.ι0 i x))]
      calc ∑ i ∈ Finset.range N, ι' i x ≤ ∑ _i ∈ Finset.range N, (1:ℝ) := Finset.sum_le_sum (fun i _ => h'.ι1 i x)
        _ = N := by simp
    -- the three pieces
    have p1 : ∫ x, (∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2 ∂μ ≤ N := h.sumsq N
    have p3 : ∫ x, (∑ i ∈ Finset.range N, (ι' i x - t' x)) ^ 2 ∂μ ≤ N := h'.sumsq N
    have iSS : Integrable (fun x => S x * S' x) μ := intg (mS.mul mS') (N * N) (fun x => by
      rw [abs_mul]; exact mul_le_mul (bS x) (bS' x) (abs_nonneg _) (Nat.cast_nonneg _))
    have iS2 : Integrable (fun x => S x ^ 2) μ := intg (mS.pow_const 2) (N ^ 2) (fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bS x) 2)
    have iS'2 : Integrable (fun x => S' x ^ 2) μ := intg (mS'.pow_const 2) (N ^ 2) (fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bS' x) 2)
    have hSS : (N:ℝ) * N * a ≤ ∫ x, S x * S' x ∂μ := by
      have : ∀ x, S x * S' x = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ι i x * ι' j x := fun x => by
        simp only [S, S']; rw [Finset.sum_mul_sum]
      have hij : ∀ i j, Integrable (fun x => ι i x * ι' j x) μ := fun i j =>
        intg ((h.mι i).mul (h'.mι j)) 1 (fun x => by
          rw [abs_mul]; nlinarith [h.absι i x, h'.absι j x, abs_nonneg (ι i x), abs_nonneg (ι' j x)])
      simp_rw [this]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
      simp_rw [fun i => integral_finsetSum (Finset.range N) (fun j _ => hij i j)]
      calc (N:ℝ) * N * a = ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range N, a := by simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hmix i j))
    have p2 : ∫ x, (S x - S' x) ^ 2 ∂μ ≤ 2 * N := by
      have e : ∀ x, (S x - S' x) ^ 2 = S x ^ 2 + S' x ^ 2 - 2 * (S x * S' x) := fun x => by ring
      simp_rw [e]
      have i3 : Integrable (fun x => S x ^ 2 + S' x ^ 2) μ := iS2.add iS'2
      rw [integral_sub i3 (iSS.const_mul 2), integral_add iS2 iS'2, integral_const_mul]
      have q1 := h.sumsqI N
      have q2 := h'.sumsqI N
      simp only [S, S'] at q1 q2 ⊢
      rw [q1, q2, ← hm, ← ha]
      nlinarith
    -- combine
    have hpt : ∀ x, (N:ℝ) ^ 2 * (t x - t' x) ^ 2 ≤
        3 * ((∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2 + (S x - S' x) ^ 2 +
          (∑ i ∈ Finset.range N, (ι' i x - t' x)) ^ 2) := by
      intro x
      have e1 : ∑ i ∈ Finset.range N, (ι i x - t x) = S x - N * t x := by
        simp only [S]; rw [Finset.sum_sub_distrib]; simp
      have e2 : ∑ i ∈ Finset.range N, (ι' i x - t' x) = S' x - N * t' x := by
        simp only [S']; rw [Finset.sum_sub_distrib]; simp
      rw [e1, e2]
      nlinarith [sq_nonneg (S x - N * t x - (S x - S' x)), sq_nonneg (S x - S' x - (S' x - N * t' x)),
        sq_nonneg (S x - N * t x + (S' x - N * t' x))]
    have iA : Integrable (fun x => (∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2) μ :=
      intg ((Finset.measurable_sum _ (fun i _ => (h.mι i).sub h.mt)).pow_const 2) ((2*N)^2) (fun x => by
        rw [abs_pow]; apply pow_le_pow_left₀ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ Finset.range N, |ι i x - t x| ≤ ∑ _i ∈ Finset.range N, (2:ℝ) :=
              Finset.sum_le_sum (fun i _ => (abs_sub _ _).trans (by linarith [h.absι i x, h.abst x]))
          _ = 2 * N := by simp; ring)
    have iC : Integrable (fun x => (∑ i ∈ Finset.range N, (ι' i x - t' x)) ^ 2) μ :=
      intg ((Finset.measurable_sum _ (fun i _ => (h'.mι i).sub h'.mt)).pow_const 2) ((2*N)^2) (fun x => by
        rw [abs_pow]; apply pow_le_pow_left₀ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ Finset.range N, |ι' i x - t' x| ≤ ∑ _i ∈ Finset.range N, (2:ℝ) :=
              Finset.sum_le_sum (fun i _ => (abs_sub _ _).trans (by linarith [h'.absι i x, h'.abst x]))
          _ = 2 * N := by simp; ring)
    have iB : Integrable (fun x => (S x - S' x) ^ 2) μ := intg ((mS.sub mS').pow_const 2) ((2*N)^2) (fun x => by
      rw [abs_pow]; apply pow_le_pow_left₀ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [bS x, bS' x]))
    have iAB : Integrable (fun x => (∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2 + (S x - S' x) ^ 2) μ := iA.add iB
    have iABC : Integrable (fun x => (∑ i ∈ Finset.range N, (ι i x - t x)) ^ 2 + (S x - S' x) ^ 2 +
        (∑ i ∈ Finset.range N, (ι' i x - t' x)) ^ 2) μ := iAB.add iC
    have hI := integral_mono (hDi.const_mul ((N:ℝ)^2)) (iABC.const_mul 3) hpt
    rw [integral_const_mul, integral_const_mul, integral_add iAB iC, integral_add iA iB] at hI
    rw [le_div_iff₀ hNpos]
    nlinarith
  have hzero : ∫ x, (t x - t' x) ^ 2 ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg (fun x => sq_nonneg _))
    by_contra hpos; push Not at hpos
    obtain ⟨N, hN⟩ := exists_nat_gt (12 / ∫ x, (t x - t' x) ^ 2 ∂μ)
    have hN1 : 1 ≤ N := by
      have : (0:ℝ) < N := lt_trans (by positivity) hN
      exact_mod_cast this
    have := key N hN1
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
    rw [le_div_iff₀ hNpos] at this
    rw [div_lt_iff₀ hpos] at hN
    linarith
  have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (t x - t' x)) hDi).1 hzero
  filter_upwards [this] with x hx
  simp only [Pi.zero_apply] at hx
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx
  linarith

end Real


section Bridge
set_option linter.unusedSectionVars false
variable {Ξ β : Type} [MeasurableSpace Ξ] [MeasurableSpace β]

def CondIID (μ : Measure Ξ) (V : ℕ → Ξ → β) (θ : Ξ → Measure β) : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ), Function.Injective k → ∀ A : Fin n → Set β, (∀ i, MeasurableSet (A i)) →
    ∀ W : Set (Measure β), MeasurableSet W →
      μ {ξ | θ ξ ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} = ∫⁻ ξ in {ξ | θ ξ ∈ W}, ∏ i, θ ξ (A i) ∂μ

variable {μ : Measure Ξ} [IsProbabilityMeasure μ]

lemma toReal_int (f : Ξ → ℝ≥0∞) (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) :
    ∫ x, (f x).toReal ∂μ = (∫⁻ x, f x ∂μ).toReal :=
  integral_toReal hf.aemeasurable (ae_of_all _ (fun x => (h1 x).trans_lt ENNReal.one_lt_top))

noncomputable def eind (V : ℕ → Ξ → β) (B : Set β) (i : ℕ) (ξ : Ξ) : ℝ≥0∞ := (V i ⁻¹' B).indicator 1 ξ

variable {V : ℕ → Ξ → β} {θ : Ξ → Measure β}

lemma eind_le (B : Set β) (i : ℕ) (ξ : Ξ) : eind V B i ξ ≤ 1 := by
  unfold eind; by_cases h : ξ ∈ V i ⁻¹' B <;> simp [h]

lemma meas_eind (hV : ∀ i, Measurable (V i)) {B : Set β} (hB : MeasurableSet B) (i : ℕ) :
    Measurable (eind V B i) := (measurable_const.indicator (hV i hB))

lemma CondIID.one (hc : CondIID μ V θ) (i : ℕ) {B : Set β} (hB : MeasurableSet B) {W : Set (Measure β)}
    (hW : MeasurableSet W) :
    μ {ξ | θ ξ ∈ W ∧ V i ξ ∈ B} = ∫⁻ ξ in {ξ | θ ξ ∈ W}, θ ξ B ∂μ := by
  have := hc 1 (fun _ => i) (fun a b _ => Subsingleton.elim a b) (fun _ => B) (fun _ => hB) W hW
  simp only [Fin.prod_univ_one, Fin.forall_fin_one] at this
  exact this

lemma CondIID.two (hc : CondIID μ V θ) {i j : ℕ} (hij : i ≠ j) {B : Set β} (hB : MeasurableSet B) :
    μ (V i ⁻¹' B ∩ V j ⁻¹' B) = ∫⁻ ξ, θ ξ B * θ ξ B ∂μ := by
  have hk : Function.Injective (![i, j] : Fin 2 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have := hc 2 ![i, j] hk (fun _ => B) (fun _ => hB) Set.univ MeasurableSet.univ
  simp only [Set.mem_univ, true_and, Fin.prod_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.ofPred_true, Measure.restrict_univ] at this
  rw [← this]; rfl

lemma CondIID.J (hc : CondIID μ V θ) (hV : ∀ i, Measurable (V i)) (hθ : Measurable θ) (i : ℕ) {B : Set β}
    (hB : MeasurableSet B) :
    ∫⁻ ξ, eind V B i ξ * θ ξ B ∂μ = ∫⁻ ξ, θ ξ B * θ ξ B ∂μ := by
  have hm : Measurable (fun m : Measure β => m B) := Measure.measurable_coe hB
  have heq : (μ.restrict (V i ⁻¹' B)).map θ = (μ.map θ).withDensity (fun m => m B) := by
    ext W hW
    rw [Measure.map_apply hθ hW, Measure.restrict_apply (hθ hW), withDensity_apply _ hW,
      setLIntegral_map hW hm hθ]
    exact hc.one i hB hW
  have e1 : ∫⁻ m, m B ∂((μ.restrict (V i ⁻¹' B)).map θ) = ∫⁻ ξ, eind V B i ξ * θ ξ B ∂μ := by
    rw [lintegral_map hm hθ]
    unfold eind
    rw [← lintegral_indicator (hV i hB)]
    congr 1; ext ξ; by_cases h : ξ ∈ V i ⁻¹' B <;> simp [h]
  have e2 : ∫⁻ m, m B ∂((μ.map θ).withDensity (fun m => m B)) = ∫⁻ ξ, θ ξ B * θ ξ B ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hm, lintegral_map (hm.mul hm) hθ]; rfl
  rw [← e1, heq, e2]

lemma CondIID.rci (hc : CondIID μ V θ) (hV : ∀ i, Measurable (V i)) (hθ : Measurable θ)
    (hθp : ∀ ξ, IsProbabilityMeasure (θ ξ)) {B : Set β} (hB : MeasurableSet B) :
    RCI (fun i ξ => (eind V B i ξ).toReal) (fun ξ => (θ ξ B).toReal) μ := by
  have hm : Measurable (fun ξ => θ ξ B) := (Measure.measurable_coe hB).comp hθ
  have hθ1 : ∀ ξ, θ ξ B ≤ 1 := fun ξ => prob_le_one
  have hmul_le : ∀ (a b : ℝ≥0∞), a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (by simp)
  refine ⟨fun i => (meas_eind hV hB i).ennreal_toReal, hm.ennreal_toReal, fun i x => ENNReal.toReal_nonneg,
    fun i x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using eind_le B i x), ?_,
    fun x => ENNReal.toReal_nonneg, fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hθ1 x),
    ?_, ?_, ?_⟩
  · intro i x; unfold eind; by_cases h : x ∈ V i ⁻¹' B <;> simp [h]
  · intro i
    rw [toReal_int _ (meas_eind hV hB i) (eind_le B i), toReal_int _ hm hθ1]
    congr 1
    unfold eind; rw [lintegral_indicator_one (hV i hB)]
    have := hc.one i hB MeasurableSet.univ
    simp only [Set.mem_univ, true_and, Set.ofPred_true, Measure.restrict_univ] at this
    exact this
  · intro i j hij
    have e : ∀ ξ, (eind V B i ξ).toReal * (eind V B j ξ).toReal = (eind V B i ξ * eind V B j ξ).toReal :=
      fun ξ => (ENNReal.toReal_mul).symm
    have e2 : ∀ ξ, (θ ξ B).toReal * (θ ξ B).toReal = (θ ξ B * θ ξ B).toReal := fun ξ => (ENNReal.toReal_mul).symm
    simp_rw [e, e2]
    rw [toReal_int (fun ξ => eind V B i ξ * eind V B j ξ) ((meas_eind hV hB i).mul (meas_eind hV hB j)) (fun ξ => hmul_le _ _ (eind_le B i ξ) (eind_le B j ξ)),
      toReal_int (fun ξ => θ ξ B * θ ξ B) (hm.mul hm) (fun ξ => hmul_le _ _ (hθ1 ξ) (hθ1 ξ))]
    congr 1
    rw [← hc.two hij hB, ← lintegral_indicator_one ((hV i hB).inter (hV j hB))]
    congr 1; ext ξ; unfold eind
    by_cases h1 : ξ ∈ V i ⁻¹' B <;> by_cases h2 : ξ ∈ V j ⁻¹' B <;> simp [h1, h2, Set.indicator]
  · intro i
    have e : ∀ ξ, (eind V B i ξ).toReal * (θ ξ B).toReal = (eind V B i ξ * θ ξ B).toReal :=
      fun ξ => (ENNReal.toReal_mul).symm
    have e2 : ∀ ξ, (θ ξ B).toReal * (θ ξ B).toReal = (θ ξ B * θ ξ B).toReal := fun ξ => (ENNReal.toReal_mul).symm
    simp_rw [e, e2]
    rw [toReal_int (fun ξ => eind V B i ξ * θ ξ B) ((meas_eind hV hB i).mul hm) (fun ξ => hmul_le _ _ (eind_le B i ξ) (hθ1 ξ)),
      toReal_int (fun ξ => θ ξ B * θ ξ B) (hm.mul hm) (fun ξ => hmul_le _ _ (hθ1 ξ) (hθ1 ξ)), hc.J hV hθ i hB]


lemma lint_le_one (f : Ξ → ℝ≥0∞) (h1 : ∀ x, f x ≤ 1) : ∫⁻ x, f x ∂μ ≤ 1 :=
  (lintegral_mono h1).trans (by simp)

lemma CondIID.average (hc : CondIID μ V θ) (hV : ∀ i, Measurable (V i)) (hθ : Measurable θ)
    (hθp : ∀ ξ, IsProbabilityMeasure (θ ξ)) {B : Set β} (hB : MeasurableSet B)
    {Φ : Ξ → ℝ≥0∞} (hΦ : Measurable Φ) (hΦ1 : ∀ ξ, Φ ξ ≤ 1) (c : ℝ≥0∞)
    (hcj : ∀ j, ∫⁻ ξ, Φ ξ * eind V B j ξ ∂μ = c) : c = ∫⁻ ξ, Φ ξ * θ ξ B ∂μ := by
  have hr := hc.rci hV hθ hθp hB
  have hmul_le : ∀ (a b : ℝ≥0∞), a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (by simp)
  have hm : Measurable (fun ξ => θ ξ B) := (Measure.measurable_coe hB).comp hθ
  have key := hr.average hΦ.ennreal_toReal (fun x => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hΦ1 x)) c.toReal (fun j => by
      have e : ∀ ξ, (Φ ξ).toReal * (eind V B j ξ).toReal = (Φ ξ * eind V B j ξ).toReal :=
        fun ξ => (ENNReal.toReal_mul).symm
      simp_rw [e]
      rw [toReal_int (fun ξ => Φ ξ * eind V B j ξ) (hΦ.mul (meas_eind hV hB j))
        (fun ξ => hmul_le _ _ (hΦ1 ξ) (eind_le B j ξ)), hcj])
  have e : ∀ ξ, (Φ ξ).toReal * (θ ξ B).toReal = (Φ ξ * θ ξ B).toReal := fun ξ => (ENNReal.toReal_mul).symm
  simp_rw [e] at key
  rw [toReal_int (fun ξ => Φ ξ * θ ξ B) (hΦ.mul hm) (fun ξ => hmul_le _ _ (hΦ1 ξ) prob_le_one)] at key
  have hc1 : c ≠ ⊤ := by
    rw [← hcj 0]; exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (lint_le_one _ (fun ξ => hmul_le _ _ (hΦ1 ξ) (eind_le B 0 ξ)))
  have hc2 : ∫⁻ ξ, Φ ξ * θ ξ B ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (lint_le_one _ (fun ξ => hmul_le _ _ (hΦ1 ξ) prob_le_one))
  exact (ENNReal.toReal_eq_toReal_iff' hc1 hc2).1 key

/-- a countable generating π-system -/
lemma exists_countable_pi [MeasurableSpace.CountablyGenerated β] :
    ∃ C : Set (Set β), C.Countable ∧ IsPiSystem C ∧ (‹MeasurableSpace β› = MeasurableSpace.generateFrom C) ∧
      ∀ s ∈ C, MeasurableSet s := by
  set G := insert Set.univ (MeasurableSpace.countableGeneratingSet β)
  have hG : G.Countable := (MeasurableSpace.countable_countableGeneratingSet).insert _
  obtain ⟨g, hg⟩ := hG.exists_eq_range ⟨Set.univ, Set.mem_insert _ _⟩
  have hgm : ∀ i, MeasurableSet (g i) := by
    intro i
    have : g i ∈ G := by rw [hg]; exact ⟨i, rfl⟩
    rcases this with h | h
    · rw [h]; exact MeasurableSet.univ
    · exact MeasurableSpace.measurableSet_countableGeneratingSet h
  refine ⟨Set.range (fun s : Finset ℕ => ⋂ i ∈ s, g i), Set.countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union]
    constructor
    · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨h1, h2⟩ i (hi | hi)
      · exact h1 i hi
      · exact h2 i hi
  · apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := β)]
      apply MeasurableSpace.generateFrom_mono
      intro a ha
      have : a ∈ G := Set.mem_insert_of_mem _ ha
      rw [hg] at this
      obtain ⟨i, rfl⟩ := this
      exact ⟨{i}, by simp⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s, rfl⟩
      exact Finset.measurableSet_biInter s (fun i _ => hgm i)
  · rintro _ ⟨s, rfl⟩
    exact Finset.measurableSet_biInter s (fun i _ => hgm i)

lemma CondIID.compare [MeasurableSpace.CountablyGenerated β] {V' : ℕ → Ξ → β} {θ' : Ξ → Measure β}
    (hc : CondIID μ V θ) (hV : ∀ i, Measurable (V i)) (hθ : Measurable θ)
    (hθp : ∀ ξ, IsProbabilityMeasure (θ ξ))
    (hc' : CondIID μ V' θ') (hV' : ∀ i, Measurable (V' i)) (hθ' : Measurable θ')
    (hθp' : ∀ ξ, IsProbabilityMeasure (θ' ξ))
    (hmarg : ∀ B, MeasurableSet B → μ (V 0 ⁻¹' B) = μ (V' 0 ⁻¹' B))
    (hpair : ∀ B, MeasurableSet B → μ (V 0 ⁻¹' B ∩ V 1 ⁻¹' B) = μ (V' 0 ⁻¹' B ∩ V' 1 ⁻¹' B))
    (hmix : ∀ B, MeasurableSet B → ∀ i j, μ (V 0 ⁻¹' B ∩ V 1 ⁻¹' B) ≤ μ (V i ⁻¹' B ∩ V' j ⁻¹' B)) :
    ∀ᵐ ξ ∂μ, θ ξ = θ' ξ := by
  have hB : ∀ B, MeasurableSet B → ∀ᵐ ξ ∂μ, θ ξ B = θ' ξ B := by
    intro B hBm
    have r := hc.rci hV hθ hθp hBm
    have r' := hc'.rci hV' hθ' hθp' hBm
    -- real facts
    have I1 : ∀ (W : ℕ → Ξ → β) (hW : ∀ i, Measurable (W i)) i, ∫ ξ, (eind W B i ξ).toReal ∂μ = (μ (W i ⁻¹' B)).toReal := by
      intro W hW i
      rw [toReal_int _ (meas_eind hW hBm i) (eind_le B i)]; unfold eind; rw [lintegral_indicator_one (hW i hBm)]
    have I2 : ∀ (W W' : ℕ → Ξ → β) (hW : ∀ i, Measurable (W i)) (hW' : ∀ i, Measurable (W' i)) i j,
        ∫ ξ, (eind W B i ξ).toReal * (eind W' B j ξ).toReal ∂μ = (μ (W i ⁻¹' B ∩ W' j ⁻¹' B)).toReal := by
      intro W W' hW hW' i j
      have e : ∀ ξ, (eind W B i ξ).toReal * (eind W' B j ξ).toReal = (eind W B i ξ * eind W' B j ξ).toReal :=
        fun ξ => (ENNReal.toReal_mul).symm
      simp_rw [e]
      rw [toReal_int (fun ξ => eind W B i ξ * eind W' B j ξ) ((meas_eind hW hBm i).mul (meas_eind hW' hBm j))
        (fun ξ => (mul_le_mul' (eind_le B i ξ) (eind_le B j ξ)).trans (by simp))]
      rw [← lintegral_indicator_one ((hW i hBm).inter (hW' j hBm))]
      congr 2; ext ξ; unfold eind
      by_cases h1 : ξ ∈ W i ⁻¹' B <;> by_cases h2 : ξ ∈ W' j ⁻¹' B <;> simp [h1, h2, Set.indicator]
    have hm : ∫ ξ, (θ ξ B).toReal ∂μ = ∫ ξ, (θ' ξ B).toReal ∂μ := by
      rw [← r.h1 0, ← r'.h1 0, I1 V hV, I1 V' hV', hmarg B hBm]
    have ha : ∫ ξ, (θ ξ B).toReal * (θ ξ B).toReal ∂μ = ∫ ξ, (θ' ξ B).toReal * (θ' ξ B).toReal ∂μ := by
      rw [← r.h2 0 1 (by norm_num), ← r'.h2 0 1 (by norm_num), I2 V V hV hV, I2 V' V' hV' hV', hpair B hBm]
    have hmx : ∀ i j, ∫ ξ, (θ ξ B).toReal * (θ ξ B).toReal ∂μ ≤
        ∫ ξ, (eind V B i ξ).toReal * (eind V' B j ξ).toReal ∂μ := by
      intro i j
      rw [← r.h2 0 1 (by norm_num), I2 V V hV hV, I2 V V' hV hV']
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hmix B hBm i j)
    have := r.compare r' hm ha hmx
    filter_upwards [this] with ξ hξ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hξ
  obtain ⟨C, hCc, hCpi, hCgen, hCm⟩ := exists_countable_pi (β := β)
  have hall : ∀ᵐ ξ ∂μ, ∀ s : C, θ ξ s = θ' ξ s := by
    have : Countable C := hCc.to_subtype
    rw [ae_all_iff]; intro s; exact hB s (hCm s s.2)
  filter_upwards [hall] with ξ hξ
  exact ext_of_generate_finite C hCgen hCpi (fun s hs => hξ ⟨s, hs⟩) (by simp)

lemma CondIID.transfer {Y : ℕ → Ξ → β} (Λ : (ℕ → β) → Measure β) (hΛ : Measurable Λ)
    (hY : ∀ i, Measurable (Y i)) (hV : ∀ i, Measurable (V i))
    (hc : CondIID μ Y (fun ξ => Λ (fun n => Y n ξ)))
    (hlaw : μ.map (fun ξ n => V n ξ) = μ.map (fun ξ n => Y n ξ)) :
    CondIID μ V (fun ξ => Λ (fun n => V n ξ)) := by
  intro n k hk A hA W hW
  have mY : Measurable (fun ξ n => Y n ξ) := measurable_pi_lambda _ hY
  have mV : Measurable (fun ξ n => V n ξ) := measurable_pi_lambda _ hV
  have hE : MeasurableSet {v : ℕ → β | Λ v ∈ W ∧ ∀ i, v (k i) ∈ A i} := by
    have : {v : ℕ → β | Λ v ∈ W ∧ ∀ i, v (k i) ∈ A i} = {v | Λ v ∈ W} ∩ ⋂ i, (fun v : ℕ → β => v (k i)) ⁻¹' A i := by
      ext v; simp
    rw [this]
    exact (hΛ hW).inter (MeasurableSet.iInter (fun i => (measurable_pi_apply (k i)) (hA i)))
  have hF : MeasurableSet {v : ℕ → β | Λ v ∈ W} := hΛ hW
  have hg : Measurable (fun v : ℕ → β => ∏ i, Λ v (A i)) :=
    Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hA i)).comp hΛ)
  have e1 : μ {ξ | Λ (fun n => V n ξ) ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} =
      μ.map (fun ξ n => V n ξ) {v : ℕ → β | Λ v ∈ W ∧ ∀ i, v (k i) ∈ A i} := by
    rw [Measure.map_apply mV hE]; rfl
  have e2 : μ {ξ | Λ (fun n => Y n ξ) ∈ W ∧ ∀ i, Y (k i) ξ ∈ A i} =
      μ.map (fun ξ n => Y n ξ) {v : ℕ → β | Λ v ∈ W ∧ ∀ i, v (k i) ∈ A i} := by
    rw [Measure.map_apply mY hE]; rfl
  have e3 : ∫⁻ ξ in {ξ | Λ (fun n => V n ξ) ∈ W}, ∏ i, Λ (fun n => V n ξ) (A i) ∂μ =
      ∫⁻ v in {v : ℕ → β | Λ v ∈ W}, ∏ i, Λ v (A i) ∂(μ.map (fun ξ n => V n ξ)) := by
    rw [setLIntegral_map hF hg mV]; rfl
  have e4 : ∫⁻ ξ in {ξ | Λ (fun n => Y n ξ) ∈ W}, ∏ i, Λ (fun n => Y n ξ) (A i) ∂μ =
      ∫⁻ v in {v : ℕ → β | Λ v ∈ W}, ∏ i, Λ v (A i) ∂(μ.map (fun ξ n => Y n ξ)) := by
    rw [setLIntegral_map hF hg mY]; rfl
  show μ {ξ | Λ (fun n => V n ξ) ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} = _
  rw [e1, e3, hlaw, ← e2, ← e4]
  exact hc n k hk A hA W hW

lemma CondIID.congr_ae {θ' : Ξ → Measure β} (hc : CondIID μ V θ) (h : ∀ᵐ ξ ∂μ, θ ξ = θ' ξ) :
    CondIID μ V θ' := by
  intro n k hk A hA W hW
  have h1 : {ξ | θ' ξ ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} =ᵐ[μ] {ξ | θ ξ ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} := by
    filter_upwards [h] with ξ hξ
    change (θ' ξ ∈ W ∧ _) = (θ ξ ∈ W ∧ _); rw [hξ]
  have h2 : {ξ | θ' ξ ∈ W} =ᵐ[μ] {ξ | θ ξ ∈ W} := by
    filter_upwards [h] with ξ hξ
    change (θ' ξ ∈ W) = (θ ξ ∈ W); rw [hξ]
  rw [measure_congr h1, hc n k hk A hA W hW, setLIntegral_congr h2.symm]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (by filter_upwards [h] with ξ hξ; rw [hξ])

lemma CondIID.reindex (hc : CondIID μ V θ) (k0 : ℕ → ℕ) (hk0 : Function.Injective k0) :
    CondIID μ (fun n => V (k0 n)) θ := by
  intro n k hk A hA W hW
  exact hc n (k0 ∘ k) (hk0.comp hk) A hA W hW


lemma law_eq_of_fin {W Y : ℕ → Ξ → β} (hW : ∀ i, Measurable (W i)) (hY : ∀ i, Measurable (Y i))
    (h : ∀ n, μ.map (fun ξ (i : Fin n) => W i ξ) = μ.map (fun ξ (i : Fin n) => Y i ξ)) :
    μ.map (fun ξ n => W n ξ) = μ.map (fun ξ n => Y n ξ) := by
  have mW : Measurable (fun ξ n => W n ξ) := measurable_pi_lambda _ hW
  have mY : Measurable (fun ξ n => Y n ξ) := measurable_pi_lambda _ hY
  have : IsProbabilityMeasure (μ.map (fun ξ n => W n ξ)) := Measure.isProbabilityMeasure_map mW.aemeasurable
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ => β)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by rw [Measure.map_apply mW MeasurableSet.univ,
      Measure.map_apply mY MeasurableSet.univ]; simp)
  intro t ht
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
  set n := s.sup id + 1
  have hsn : ∀ i ∈ s, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let F : (Fin n → β) → (∀ i : s, β) := fun v i => v ⟨i.1, hsn i.1 i.2⟩
  have hF : Measurable F := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have e : ∀ (Z : ℕ → Ξ → β), (fun ξ n => Z n ξ) ⁻¹' cylinder s S =
      (fun ξ (i : Fin n) => Z i ξ) ⁻¹' (F ⁻¹' S) := by
    intro Z; ext ξ; simp only [cylinder, F, Set.mem_preimage]; rfl
  rw [Measure.map_apply mW (MeasurableSet.cylinder s hS), Measure.map_apply mY (MeasurableSet.cylinder s hS),
    e, e]
  have mWn : Measurable (fun ξ (i : Fin n) => W i ξ) := measurable_pi_lambda _ (fun i => hW i)
  have mYn : Measurable (fun ξ (i : Fin n) => Y i ξ) := measurable_pi_lambda _ (fun i => hY i)
  rw [← Measure.map_apply mWn (hF hS), ← Measure.map_apply mYn (hF hS), h n]

end Bridge

end PhyloCSP.L96Aux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory
open scoped ENNReal

namespace PhyloCSP.L96Aux

abbrev SS := ℕ × ℕ → Bool

def flipS (s : SS) : SS := fun i => !s i

lemma flipS_flipS (s : SS) : flipS (flipS s) = s := by funext i; simp [flipS]

lemma measurable_flipS : Measurable flipS :=
  measurable_pi_lambda _ (fun i => (measurable_from_top (f := fun b : Bool => !b)).comp (measurable_pi_apply i))

abbrev XiT (K : Type) := (Z → K) × (Z → Z → SS)

section Setup
set_option linter.unusedSectionVars false
variable {K : Type} [MeasurableSpace K]

def act (g : Equiv.Perm Z) (ξ : XiT K) : XiT K := (fun x => ξ.1 (g x), fun a b => ξ.2 (g a) (g b))

lemma meas_c1 (x : Z) : Measurable (fun ξ : XiT K => ξ.1 x) := (measurable_pi_apply x).comp measurable_fst
lemma meas_c2 (a b : Z) : Measurable (fun ξ : XiT K => ξ.2 a b) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_snd)

lemma measurable_act (g : Equiv.Perm Z) : Measurable (act (K := K) g) :=
  Measurable.prodMk (measurable_pi_lambda _ (fun x => meas_c1 (g x)))
    (measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun b => meas_c2 (g a) (g b))))

def Compat (ρ : Z → Z → SS) : Prop :=
  ∀ a b a' b' : Z, a ≠ b → a' ≠ b' →
      leafJoin a b = leafJoin a' b' →
      ρ a' b' = if a = a' ∨ VtxLt (leafJoin a a') (leafJoin a b)
        then ρ a b else fun i => !(ρ a b i)

lemma Compat.same {ρ : Z → Z → SS} (h : Compat ρ) {a b a' b' : Z} (h1 : a ≠ b) (h2 : a' ≠ b')
    (h3 : leafJoin a b = leafJoin a' b') (h4 : a = a' ∨ VtxLt (leafJoin a a') (leafJoin a b)) :
    ρ a' b' = ρ a b := by
  have := h a b a' b' h1 h2 h3; rw [this, if_pos h4]

lemma Compat.flip {ρ : Z → Z → SS} (h : Compat ρ) {a b a' b' : Z} (h1 : a ≠ b) (h2 : a' ≠ b')
    (h3 : leafJoin a b = leafJoin a' b') (h4 : ¬ (a = a' ∨ VtxLt (leafJoin a a') (leafJoin a b))) :
    ρ a' b' = flipS (ρ a b) := by
  have := h a b a' b' h1 h2 h3; rw [this, if_neg h4]; rfl

def spine (P : Finset ℚ) (t : ℕ → ℚ) (n : ℕ) (ξ : XiT K) : SS := ξ.2 ((insert (t n) P : Finset ℚ) : Z) P

def Yseq (n : ℕ) (ξ : XiT K) : SS := spine ∅ (fun n => (n : ℚ) + 1) n ξ

def seqf {β : Type} (V : ℕ → XiT K → β) (ξ : XiT K) : ℕ → β := fun n => V n ξ

lemma meas_spine (P : Finset ℚ) (t : ℕ → ℚ) (n : ℕ) : Measurable (spine (K := K) P t n) := meas_c2 _ _

lemma meas_seqf {β : Type} [MeasurableSpace β] {V : ℕ → XiT K → β} (hV : ∀ n, Measurable (V n)) :
    Measurable (seqf V) := measurable_pi_lambda _ hV

end Setup

/-! ### Finset facts -/

lemma symmDiff_singleton_of_notMem {X : Finset ℚ} {c : ℚ} (h : c ∉ X) : symmDiff X {c} = insert c X := by
  ext y; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
    · exact Or.inr h1
    · exact Or.inl rfl
  · rintro (rfl | h1)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨h1, fun h2 => h (h2 ▸ h1)⟩

lemma pre_eq_self {X : Finset ℚ} {m : WithTop ℚ} (h : ∀ q ∈ X, (q : WithTop ℚ) < m) : pre X m = X := by
  ext y; simp only [pre, Finset.mem_filter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h y h1⟩⟩

lemma pre_insert_big {X : Finset ℚ} {c t : ℚ} (hX : ∀ q ∈ X, q < c) (ht : c < t) :
    pre (insert t X) c = X := by
  ext y; simp only [pre, Finset.mem_filter, Finset.mem_insert, WithTop.coe_lt_coe]
  constructor
  · rintro ⟨rfl | h1, h2⟩
    · exact absurd h2 (not_lt.2 ht.le)
    · exact h1
  · intro h1; exact ⟨Or.inr h1, hX y h1⟩

lemma togS_base {X : Finset ℚ} {c : ℚ} (hX : ∀ q ∈ X, q < c) : togS c X X = insert c X := by
  have hc : c ∉ X := fun h => lt_irrefl _ (hX c h)
  unfold togS; rw [if_pos (pre_eq_self (fun q hq => by exact_mod_cast hX q hq)), symmDiff_singleton_of_notMem hc]

lemma togS_top {X : Finset ℚ} {c t : ℚ} (hX : ∀ q ∈ X, q < c) (ht : c < t) :
    togS c X (insert t X) = insert t (insert c X) := by
  have hc : c ∉ insert t X := by
    simp only [Finset.mem_insert, not_or]; exact ⟨ht.ne, fun h => lt_irrefl _ (hX c h)⟩
  unfold togS; rw [if_pos (pre_insert_big hX ht), symmDiff_singleton_of_notMem hc, Finset.insert_comm]

lemma lo_single_big {s p : ℚ} (h : s < p) : lo {p} s = ∅ := by
  ext y; simp only [lo, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro rfl; exact not_le.2 h

lemma lo_empty (s : ℚ) : lo ∅ s = ∅ := by simp [lo]

lemma mf_single (f : ℚ ≃o ℚ) (p : ℚ) : mf f {p} = {f p} := by simp [mf]
lemma mf_empty (f : ℚ ≃o ℚ) : mf f ∅ = ∅ := by simp [mf]


/-! ### Compatibility consequences -/

lemma pre_lo (A : Finset ℚ) (s : ℚ) (m : WithTop ℚ) (hm : m ≤ (s : WithTop ℚ)) : pre (lo A s) m = pre A m := by
  ext y; simp only [pre, lo, Finset.mem_filter]; constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    have : (y : WithTop ℚ) < s := lt_of_lt_of_le h3 hm
    exact_mod_cast this.le

lemma rho_lo {ρ : Z → Z → SS} (h : Compat ρ) {a b a' b' : Finset ℚ} (hab : a ≠ b) (s : ℚ)
    (hm : (symmDiff a b).min ≤ (s : WithTop ℚ))
    (ha : lo a' s = lo a s) (hb : lo b' s = lo b s) : ρ a' b' = ρ a b := by
  have hlo : lo (symmDiff a b) s = lo (symmDiff a' b') s := by
    rw [lo_symmDiff, lo_symmDiff, ha, hb]
  have hmin : (symmDiff a' b').min = (symmDiff a b).min :=
    min_eq_of_lo_eq _ _ s hlo hm
  have hab' : a' ≠ b' := by
    intro he
    have : lo a s = lo b s := by rw [← ha, ← hb, he]
    exact absurd (lt_min_of_lo_eq _ _ s this) (not_lt.2 hm)
  have hpre : pre a' (symmDiff a b).min = pre a (symmDiff a b).min := by
    rw [← pre_lo a' s _ hm, ha, pre_lo a s _ hm]
  have hj : leafJoin a b = leafJoin a' b' := by
    rw [leafJoin_eq, leafJoin_eq, hmin, hpre]
  have hlt : (s : WithTop ℚ) < (symmDiff a a').min := lt_min_of_lo_eq _ _ s ha.symm
  refine h.same hab hab' hj (Or.inr ?_)
  rw [VtxLt_iff, leafJoin_eq, leafJoin_eq]
  exact ⟨lt_of_le_of_lt hm hlt, pre_pre_of_le _ (lt_of_le_of_lt hm hlt).le⟩

lemma leafJoin_comm (a b : Finset ℚ) : leafJoin a b = leafJoin b a := by
  rw [leafJoin_eq, leafJoin_eq, symmDiff_comm b a]
  congr 1
  exact pre_eq_of_le_min a b le_rfl

lemma rho_swap {ρ : Z → Z → SS} (h : Compat ρ) {a b : Finset ℚ} (hab : a ≠ b) : ρ a b = flipS (ρ b a) := by
  refine h.flip hab.symm hab (leafJoin_comm b a) ?_
  rintro (he | hv)
  · exact hab he.symm
  · rw [VtxLt_iff] at hv
    rw [leafJoin_comm b a] at hv
    exact lt_irrefl _ hv.1

/-! ### Invariant measures -/

section Inv
variable {K : Type} [MeasurableSpace K] {μ : Measure (XiT K)}

def InvM (μ : Measure (XiT K)) : Prop := ∀ g ∈ AutF, μ.map (act g) = μ

lemma InvM.mp (hμ : InvM μ) {g : Equiv.Perm Z} (hg : g ∈ AutF) : MeasurePreserving (act g) μ μ :=
  ⟨measurable_act g, hμ g hg⟩

lemma InvM.lint (hμ : InvM μ) {g : Equiv.Perm Z} (hg : g ∈ AutF) {f : XiT K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (act g ξ) ∂μ = ∫⁻ ξ, f ξ ∂μ := by
  rw [← lintegral_map hf (measurable_act g), hμ g hg]

lemma InvM.ae (hμ : InvM μ) {g : Equiv.Perm Z} (hg : g ∈ AutF) {p : XiT K → Prop}
    (h : ∀ᵐ ξ ∂μ, p ξ) : ∀ᵐ ξ ∂μ, p (act g ξ) := (hμ.mp hg).quasiMeasurePreserving.ae h

lemma InvM.meas (hμ : InvM μ) {g : Equiv.Perm Z} (hg : g ∈ AutF) {S : Set (XiT K)} (hS : MeasurableSet S) :
    μ (act g ⁻¹' S) = μ S := by
  rw [← Measure.map_apply (measurable_act g) hS, hμ g hg]

lemma InvM.mapc (hμ : InvM μ) {g : Equiv.Perm Z} (hg : g ∈ AutF) {γ : Type} [MeasurableSpace γ]
    {F : XiT K → γ} (hF : Measurable F) : μ.map (fun ξ => F (act g ξ)) = μ.map F := by
  rw [show (fun ξ => F (act g ξ)) = F ∘ act g from rfl, ← Measure.map_map hF (measurable_act g), hμ g hg]

lemma CondIID.actg (hμ : InvM μ) {g : Equiv.Perm Z} (hg : g ∈ AutF) {β : Type} [MeasurableSpace β]
    {V : ℕ → XiT K → β} {θ : XiT K → Measure β} (hc : CondIID μ V θ) (hV : ∀ n, Measurable (V n))
    (hθ : Measurable θ) : CondIID μ (fun n ξ => V n (act g ξ)) (fun ξ => θ (act g ξ)) := by
  intro n k hk A hA W hW
  have hSeq : {ξ | θ ξ ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} = θ ⁻¹' W ∩ ⋂ i, V (k i) ⁻¹' A i := by
    ext ξ; simp
  have hS : MeasurableSet {ξ | θ ξ ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} := by
    rw [hSeq]; exact (hθ hW).inter (MeasurableSet.iInter fun i => hV (k i) (hA i))
  have e1 : {ξ | θ (act g ξ) ∈ W ∧ ∀ i, V (k i) (act g ξ) ∈ A i} =
      act g ⁻¹' {ξ | θ ξ ∈ W ∧ ∀ i, V (k i) ξ ∈ A i} := rfl
  rw [e1, hμ.meas hg hS, hc n k hk A hA W hW]
  have hWm : MeasurableSet {ξ | θ ξ ∈ W} := hθ hW
  have hf : Measurable (fun ξ => ∏ i, θ ξ (A i)) :=
    Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hA i)).comp hθ)
  rw [← lintegral_indicator hWm]
  rw [show {ξ | (fun ξ => θ (act g ξ)) ξ ∈ W} = act g ⁻¹' {ξ | θ ξ ∈ W} from rfl,
    ← lintegral_indicator (measurable_act g hWm), ← hμ.lint hg (hf.indicator hWm)]
  rfl

end Inv

/-! ### Spine laws -/

lemma lo_ins_empty {s p : ℚ} (h : s < p) : lo (insert p ∅) s = ∅ := by
  ext y; constructor
  · intro hy; simp only [lo, Finset.mem_filter, Finset.mem_insert] at hy
    rcases hy with ⟨rfl | h1, h2⟩
    · exact absurd h2 (not_le.2 h)
    · simp at h1
  · intro hy; simp at hy

lemma LS_ins {s p : ℚ} (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (h : s < p) :
    LS s P0 f (insert p ∅) = if (∅ : Finset ℚ) = P0 then insert (f p) ∅ else insert p ∅ := by
  unfold LS; rw [lo_ins_empty h]
  split_ifs <;> simp [mf]

lemma LS_empty (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) : LS s P0 f ∅ = ∅ := by
  unfold LS; split_ifs <;> simp [mf]

lemma extend_mono (n : ℕ) (k : Fin n → ℚ) (hk : StrictMono k) :
    ∃ t : ℕ → ℚ, StrictMono t ∧ ∀ i : Fin n, t i = k i := by
  set C : ℚ := ∑ i, |k i| + 1
  have hC : ∀ i, k i < C := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |k i|) (fun j _ => abs_nonneg (k j)) (Finset.mem_univ i)
    have h2 := le_abs_self (k i)
    linarith
  refine ⟨fun j => if h : j < n then k ⟨j, h⟩ else C + j, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro j
    by_cases h1 : j + 1 < n
    · have h2 : j < n := by omega
      simp only [dif_pos h1, dif_pos h2]
      exact hk (Fin.mk_lt_mk.2 (by omega))
    · by_cases h2 : j < n
      · simp only [dif_neg h1, dif_pos h2]
        have := hC ⟨j, h2⟩
        have : (0:ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by positivity
        linarith
      · simp only [dif_neg h1, dif_neg h2]; push_cast; linarith
  · intro i; simp

section Spine0
variable {K : Type} [MeasurableSpace K] {μ : Measure (XiT K)} [IsProbabilityMeasure μ]

lemma spine0_fin (hμ : InvM μ) (t : ℕ → ℚ) (ht : StrictMono t) (n : ℕ) :
    μ.map (fun ξ (i : Fin n) => spine ∅ t i ξ) = μ.map (fun ξ (i : Fin n) => Yseq (K := K) i ξ) := by
  set s : ℚ := min (t 0) 1 - 1
  have h0 : s < t 0 := by have := min_le_left (t 0) 1; linarith
  have h0' : s < ((0:ℕ):ℚ) + 1 := by have := min_le_right (t 0) 1; simp only [Nat.cast_zero, zero_add]; linarith
  have hY : StrictMono (fun i : ℕ => (i:ℚ) + 1) := fun a b h => by simp only [add_lt_add_iff_right]; exact_mod_cast h
  obtain ⟨f, hf, hft⟩ := exists_oiso s (fun i : ℕ => (i:ℚ)+1) t hY ht h0' h0 n
  have hmono : ∀ i : ℕ, s < (i:ℚ) + 1 := fun i => lt_of_lt_of_le h0' (by simp)
  have key : (fun ξ (i : Fin n) => spine ∅ t i ξ) =
      (fun ξ (i : Fin n) => Yseq (K := K) i ξ) ∘ act (Lperm s ∅ f hf) := by
    funext ξ i
    show ξ.2 ((insert (t i) ∅ : Finset ℚ)) (∅ : Finset ℚ) =
      ξ.2 (LS s ∅ f ((insert (((i:ℕ):ℚ) + 1) ∅ : Finset ℚ))) (LS s ∅ f (∅ : Finset ℚ))
    rw [LS_ins _ _ (hmono i), if_pos rfl, LS_empty, hft i i.2]
  rw [key, ← Measure.map_map (g := fun ξ (i : Fin n) => Yseq (K := K) i ξ)
    (measurable_pi_lambda _ (fun i => meas_spine _ _ _)) (measurable_act _),
    hμ _ (Lperm_mem s ∅ f hf)]

lemma spine0_law (hμ : InvM μ) (t : ℕ → ℚ) (ht : StrictMono t) :
    μ.map (fun ξ n => spine ∅ t n ξ) = μ.map (fun ξ n => Yseq (K := K) n ξ) :=
  law_eq_of_fin (fun i => meas_spine _ _ _) (fun i => meas_spine _ _ _) (spine0_fin hμ t ht)

lemma Y_contr (hμ : InvM μ) (n : ℕ) (k : Fin n → ℕ) (hk : StrictMono k) :
    μ.map (fun ξ (i : Fin n) => Yseq (K := K) (k i) ξ) = μ.map (fun ξ (i : Fin n) => Yseq (K := K) i ξ) := by
  obtain ⟨t, ht, hti⟩ := extend_mono n (fun i => (k i : ℚ) + 1)
    (fun a b h => by simp only [add_lt_add_iff_right]; exact_mod_cast hk h)
  rw [← spine0_fin hμ t ht n]
  congr 1; funext ξ i
  show ξ.2 ((insert ((k i : ℕ) + 1 : ℚ) ∅ : Finset ℚ)) (∅ : Finset ℚ) = ξ.2 ((insert (t i) ∅ : Finset ℚ)) (∅ : Finset ℚ)
  rw [hti i]

lemma law_one' {V Y : ℕ → XiT K → SS} (hV : ∀ n, Measurable (V n)) (hY : ∀ n, Measurable (Y n))
    (hlaw : μ.map (fun ξ n => V n ξ) = μ.map (fun ξ n => Y n ξ)) (i : ℕ) {B : Set SS} (hB : MeasurableSet B) :
    μ (V i ⁻¹' B) = μ (Y i ⁻¹' B) := by
  have h1 := congrArg (fun ν : Measure (ℕ → SS) => ν ((fun u : ℕ → SS => u i) ⁻¹' B)) hlaw
  rwa [Measure.map_apply (measurable_pi_lambda _ hV) (measurable_pi_apply i hB),
    Measure.map_apply (measurable_pi_lambda _ hY) (measurable_pi_apply i hB)] at h1

lemma law_pair' {V Y : ℕ → XiT K → SS} (hV : ∀ n, Measurable (V n)) (hY : ∀ n, Measurable (Y n))
    (hlaw : μ.map (fun ξ n => V n ξ) = μ.map (fun ξ n => Y n ξ)) (i j : ℕ) {B : Set SS} (hB : MeasurableSet B) :
    μ (V i ⁻¹' B ∩ V j ⁻¹' B) = μ (Y i ⁻¹' B ∩ Y j ⁻¹' B) := by
  have hm : MeasurableSet ((fun u : ℕ → SS => u i) ⁻¹' B ∩ (fun u : ℕ → SS => u j) ⁻¹' B) :=
    (measurable_pi_apply i hB).inter (measurable_pi_apply j hB)
  have h1 := congrArg (fun ν : Measure (ℕ → SS) => ν ((fun u : ℕ → SS => u i) ⁻¹' B ∩ (fun u : ℕ → SS => u j) ⁻¹' B)) hlaw
  rwa [Measure.map_apply (measurable_pi_lambda _ hV) hm,
    Measure.map_apply (measurable_pi_lambda _ hY) hm] at h1

end Spine0


lemma pre_empty (m : WithTop ℚ) : pre ∅ m = ∅ := by simp [pre]

/-! ### The directing measure κ of the spine -/

section Kappa
variable {K : Type} [MeasurableSpace K] {μ : Measure (XiT K)} [IsProbabilityMeasure μ]
  {ΛS : (ℕ → SS) → Measure SS}

structure SetupS (μ : Measure (XiT K)) (ΛS : (ℕ → SS) → Measure SS) : Prop where
  inv : InvM μ
  comp : ∀ᵐ ξ ∂μ, Compat ξ.2
  meas : Measurable ΛS
  prob : ∀ x, IsProbabilityMeasure (ΛS x)
  ciid : CondIID μ Yseq (fun ξ => ΛS (fun n => Yseq n ξ))

def DS (ΛS : (ℕ → SS) → Measure SS) (P : Finset ℚ) (t : ℕ → ℚ) (ξ : XiT K) : Measure SS :=
  ΛS (fun n => spine P t n ξ)

def kap (ΛS : (ℕ → SS) → Measure SS) (ξ : XiT K) : Measure SS := ΛS (fun n => Yseq n ξ)

def pp (p : ℚ) (ξ : XiT K) : SS := ξ.2 ((insert p ∅ : Finset ℚ)) (∅ : Finset ℚ)

lemma DS_meas (hS : SetupS μ ΛS) (P : Finset ℚ) (t : ℕ → ℚ) : Measurable (DS (K := K) ΛS P t) :=
  hS.meas.comp (measurable_pi_lambda _ (fun n => meas_spine _ _ _))

lemma kap_meas (hS : SetupS μ ΛS) : Measurable (kap (K := K) ΛS) := DS_meas hS ∅ _

lemma hY1 : StrictMono (fun n : ℕ => (n : ℚ) + 1) :=
  fun a b h => by simp only [add_lt_add_iff_right]; exact_mod_cast h

lemma ciid_D0 (hS : SetupS μ ΛS) {t : ℕ → ℚ} (ht : StrictMono t) :
    CondIID μ (spine ∅ t) (DS ΛS ∅ t) :=
  CondIID.transfer ΛS hS.meas (fun n => meas_spine _ _ _) (fun n => meas_spine _ _ _) hS.ciid
    (spine0_law hS.inv t ht)

lemma pt2_lt (hS : SetupS μ ΛS) {p q : ℚ} (hpq : p < q) {B : Set SS} (hB : MeasurableSet B) :
    μ (pp p ⁻¹' B ∩ pp q ⁻¹' B) = μ (Yseq 0 ⁻¹' B ∩ Yseq 1 ⁻¹' B) := by
  set t : ℕ → ℚ := fun n => if n = 0 then p else q + n - 1 with htdef
  have ht : StrictMono t := by
    apply strictMono_nat_of_lt_succ; intro n
    rcases n with _ | n
    · simp [htdef]; linarith
    · simp [htdef]
      try linarith
  have h := law_pair' (fun n => meas_spine _ _ _) (fun n => meas_spine _ _ _) (spine0_law hS.inv t ht) 0 1 hB
  have e0 : spine ∅ t 0 = pp (K := K) p := by funext ξ; simp [spine, pp, t]
  have e1 : spine ∅ t 1 = pp (K := K) q := by funext ξ; simp [spine, pp, t]
  rw [e0, e1] at h; exact h

lemma pt2 (hS : SetupS μ ΛS) (p q : ℚ) {B : Set SS} (hB : MeasurableSet B) :
    μ (Yseq 0 ⁻¹' B ∩ Yseq 1 ⁻¹' B) ≤ μ (pp p ⁻¹' B ∩ pp q ⁻¹' B) := by
  rcases lt_trichotomy p q with h | rfl | h
  · rw [pt2_lt hS h hB]
  · rw [Set.inter_self]
    set t : ℕ → ℚ := fun n => p + n with htdef
    have ht : StrictMono t := fun a b h => by simp only [htdef, add_lt_add_iff_left]; exact_mod_cast h
    have h1 := law_one' (fun n => meas_spine _ _ _) (fun n => meas_spine _ _ _) (spine0_law hS.inv t ht) 0 hB
    have e0 : spine ∅ t 0 = pp (K := K) p := by funext ξ; simp [spine, pp, t]
    rw [e0] at h1
    rw [h1]; exact measure_mono Set.inter_subset_left
  · rw [Set.inter_comm (pp p ⁻¹' B), pt2_lt hS h hB]

lemma compareS (hS : SetupS μ ΛS) {t t' : ℕ → ℚ} (ht : StrictMono t) (ht' : StrictMono t') :
    ∀ᵐ ξ ∂μ, DS ΛS ∅ t ξ = DS ΛS ∅ t' ξ := by
  have hl := spine0_law hS.inv t ht
  have hl' := spine0_law hS.inv t' ht'
  have hm : ∀ n, Measurable (spine (K := K) ∅ t n) := fun n => meas_spine _ _ _
  have hm' : ∀ n, Measurable (spine (K := K) ∅ t' n) := fun n => meas_spine _ _ _
  have hY : ∀ n, Measurable (Yseq (K := K) n) := fun n => meas_spine _ _ _
  refine CondIID.compare (ciid_D0 hS ht) hm (DS_meas hS _ _) (fun _ => hS.prob _) (ciid_D0 hS ht') hm'
    (DS_meas hS _ _) (fun _ => hS.prob _) ?_ ?_ ?_
  · intro B hB; rw [law_one' hm hY hl 0 hB, law_one' hm' hY hl' 0 hB]
  · intro B hB; rw [law_pair' hm hY hl 0 1 hB, law_pair' hm' hY hl' 0 1 hB]
  · intro B hB i j; rw [law_pair' hm hY hl 0 1 hB]; exact pt2 hS (t i) (t' j) hB

lemma K1 (hS : SetupS μ ΛS) {t : ℕ → ℚ} (ht : StrictMono t) : ∀ᵐ ξ ∂μ, DS ΛS ∅ t ξ = kap ΛS ξ :=
  compareS hS ht hY1

lemma ciid_spine0 (hS : SetupS μ ΛS) {t : ℕ → ℚ} (ht : StrictMono t) : CondIID μ (spine ∅ t) (kap ΛS) :=
  (ciid_D0 hS ht).congr_ae (K1 hS ht)

lemma K2 (hS : SetupS μ ΛS) (c : ℚ) {t : ℕ → ℚ} (ht : StrictMono t) (hc : c < t 0) :
    ∀ᵐ ξ ∂μ, DS ΛS (insert c ∅) t ξ = kap ΛS ξ := by
  set q : ℕ → ℚ := fun n => c - 1 / ((n:ℚ) + 1) with hqdef
  have hq : StrictMono q := by
    apply strictMono_nat_of_lt_succ; intro n
    simp only [hqdef]; push_cast
    have : 1 / ((n:ℚ) + 1 + 1) < 1 / ((n:ℚ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hqc : ∀ n, q n < c := fun n => by
    simp only [hqdef]; have : (0:ℚ) < 1 / ((n:ℚ)+1) := by positivity
    linarith
  have hct : ∀ n, c < t n := fun n => hc.trans_le (ht.monotone (Nat.zero_le n))
  have ha : ∀ᵐ ξ ∂μ, DS ΛS ∅ q (act (tog c ∅) ξ) = DS ΛS ∅ q ξ := by
    filter_upwards [hS.comp] with ξ hξ
    simp only [DS]; congr 1; funext n
    show ξ.2 (togS c ∅ (insert (q n) ∅)) (togS c ∅ ∅) = ξ.2 (insert (q n) ∅ : Finset ℚ) (∅ : Finset ℚ)
    have e1 : togS c ∅ (insert (q n) ∅) = insert (q n) ∅ := by
      unfold togS
      rw [pre_eq_self (by intro x hx; simp at hx; subst hx; exact_mod_cast hqc n), if_neg (by simp)]
    rw [e1, togS_base (by simp)]
    refine rho_lo hξ (a := insert (q n) ∅) (b := ∅) (by simp) (q n) ?_ rfl ?_
    · have : symmDiff (insert (q n) ∅ : Finset ℚ) ∅ = insert (q n) ∅ := symmDiff_bot _
      rw [this]; exact Finset.min_le (by simp)
    · rw [lo_ins_empty (hqc n), lo_empty]
  have hb : ∀ ξ : XiT K, DS ΛS (insert c ∅) t ξ = DS ΛS ∅ t (act (tog c ∅) ξ) := by
    intro ξ; simp only [DS]; congr 1; funext n
    show ξ.2 (insert (t n) (insert c ∅) : Finset ℚ) (insert c ∅ : Finset ℚ) = ξ.2 (togS c ∅ (insert (t n) ∅)) (togS c ∅ ∅)
    rw [togS_top (X := ∅) (by simp) (hct n), togS_base (by simp)]
  have hc2 := hS.inv.ae (tog_mem c ∅) (compareS hS hq ht)
  filter_upwards [ha, hc2, K1 hS hq] with ξ h1 h2 h3
  rw [hb, ← h2, h1, h3]

lemma I1 (hS : SetupS μ ΛS) (c : ℚ) (Q : Finset ℚ) :
    ∀ᵐ ξ ∂μ, kap ΛS (act (tog c Q) ξ) = kap ΛS ξ := by
  obtain ⟨m, hm⟩ := exists_nat_gt c
  set t : ℕ → ℚ := fun n => (n:ℚ) + m + 1 with htdef
  have ht : StrictMono t := fun a b h => by
    simp only [htdef]
    have : (a:ℚ) < b := by exact_mod_cast h
    linarith
  have htc : ∀ n, c < t n := fun n => by
    simp only [htdef]
    have : (0:ℚ) ≤ n := n.cast_nonneg
    linarith
  have h1 := hS.inv.ae (tog_mem c Q) (K1 hS ht)
  by_cases hQ : Q = ∅
  · subst hQ
    filter_upwards [h1, K2 hS c ht (htc 0)] with ξ h1 h2
    rw [← h1, ← h2]; simp only [DS]; congr 1; funext n
    show ξ.2 (togS c ∅ (insert (t n) ∅)) (togS c ∅ ∅) = ξ.2 (insert (t n) (insert c ∅) : Finset ℚ) (insert c ∅ : Finset ℚ)
    rw [togS_top (X := ∅) (by simp) (htc n), togS_base (by simp)]
  · filter_upwards [h1, K1 hS ht] with ξ h1 h2
    rw [← h1, ← h2]; simp only [DS]; congr 1; funext n
    show ξ.2 (togS c Q (insert (t n) ∅)) (togS c Q ∅) = ξ.2 (insert (t n) ∅ : Finset ℚ) (∅ : Finset ℚ)
    unfold togS
    rw [pre_insert_big (X := ∅) (by simp) (htc n), pre_empty, if_neg (fun h => hQ h.symm), if_neg (fun h => hQ h.symm)]

lemma I2 (hS : SetupS μ ΛS) (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (hf : ∀ x ≤ s, f x = x) :
    ∀ᵐ ξ ∂μ, kap ΛS (act (Lperm s P0 f hf) ξ) = kap ΛS ξ := by
  obtain ⟨m, hm⟩ := exists_nat_gt s
  set t : ℕ → ℚ := fun n => (n:ℚ) + m + 1 with htdef
  have ht : StrictMono t := fun a b h => by
    simp only [htdef]
    have : (a:ℚ) < b := by exact_mod_cast h
    linarith
  have hts : ∀ n, s < t n := fun n => by
    simp only [htdef]
    have : (0:ℚ) ≤ n := n.cast_nonneg
    linarith
  have h1 := hS.inv.ae (Lperm_mem s P0 f hf) (K1 hS ht)
  by_cases hP : (∅ : Finset ℚ) = P0
  · have ht' : StrictMono (fun n => f (t n)) := f.strictMono.comp ht
    filter_upwards [h1, K1 hS ht'] with ξ h1 h2
    rw [← h1, ← h2]; simp only [DS]; congr 1; funext n
    show ξ.2 (LS s P0 f (insert (t n) ∅)) (LS s P0 f ∅) = ξ.2 (insert (f (t n)) ∅ : Finset ℚ) (∅ : Finset ℚ)
    rw [LS_ins _ _ (hts n), if_pos hP, LS_empty]
  · filter_upwards [h1, K1 hS ht] with ξ h1 h2
    rw [← h1, ← h2]; simp only [DS]; congr 1; funext n
    show ξ.2 (LS s P0 f (insert (t n) ∅)) (LS s P0 f ∅) = ξ.2 (insert (t n) ∅ : Finset ℚ) (∅ : Finset ℚ)
    rw [LS_ins _ _ (hts n), if_neg hP, LS_empty]

lemma ciid_spine (hS : SetupS μ ΛS) (P : Finset ℚ) :
    ∀ t : ℕ → ℚ, StrictMono t → (∀ q ∈ P, q < t 0) → CondIID μ (spine P t) (kap ΛS) := by
  refine Finset.induction_on_max P ?_ ?_
  · intro t ht _; exact ciid_spine0 hS ht
  · intro c P hP ih t ht hPt
    have hct : ∀ n, c < t n := fun n =>
      (hPt c (Finset.mem_insert_self _ _)).trans_le (ht.monotone (Nat.zero_le n))
    have h := (ih t ht (fun q hq => hPt q (Finset.mem_insert_of_mem hq))).actg hS.inv (tog_mem c P)
      (fun n => meas_spine _ _ _) (kap_meas hS)
    have e : (fun n ξ => spine P t n (act (tog c P) ξ)) = spine (K := K) (insert c P) t := by
      funext n ξ
      show ξ.2 (togS c P (insert (t n) P)) (togS c P P) = ξ.2 (insert (t n) (insert c P) : Finset ℚ) (insert c P : Finset ℚ)
      rw [togS_top hP (hct n), togS_base hP]
    rw [e] at h
    exact h.congr_ae (I1 hS c P)

end Kappa

end PhyloCSP.L96Aux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory
open scoped ENNReal

namespace PhyloCSP.L96Aux

instance instCountableZ : Countable Z := inferInstanceAs (Countable (Finset ℚ))
instance instEncodableZ : Encodable Z := inferInstanceAs (Encodable (Finset ℚ))
instance instInfiniteZ : Infinite Z := inferInstanceAs (Infinite (Finset ℚ))

noncomputable def eZ : ℕ ≃ Z := (@Denumerable.eqv Z (Denumerable.ofEncodableOfInfinite Z)).symm

lemma exists_perm_ext (n : ℕ) (k : Fin n → ℕ) (hk : Function.Injective k) :
    ∃ σ : Equiv.Perm ℕ, {x | σ x ≠ x}.Finite ∧ ∀ i : Fin n, σ i = k i := by
  classical
  set N : ℕ := n + ∑ i, k i + 1 with hN
  have hkN : ∀ i, k i < N := fun i => by
    have := Finset.single_le_sum (f := fun i => k i) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hnN : n < N := by omega
  let f : Fin N → Fin N := fun j => if h : (j:ℕ) < n then ⟨k ⟨j, h⟩, hkN _⟩ else j
  let s : Finset (Fin N) := Finset.univ.filter (fun j => (j:ℕ) < n)
  have hinj : Set.InjOn f s := by
    intro a ha b hb hab
    simp only [s, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only [f, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
    have := hk hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset (Fin N)))
    (by simp) (Finset.subset_univ _) hinj
  let π : Equiv.Perm (Fin N) := g.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))
  refine ⟨π.viaFintypeEmbedding Fin.valEmbedding, ?_, ?_⟩
  · apply (Set.finite_lt_nat N).subset
    intro x hx
    by_contra hxN
    simp only [Set.mem_ofPred_eq, not_lt] at hx hxN
    apply hx
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    simp only [Set.mem_range, Fin.valEmbedding_apply, not_exists]
    intro j hj; have := j.2; omega
  · intro i
    have hi : (⟨i, by omega⟩ : Fin N) ∈ s := by simp [s]
    have h1 := Equiv.Perm.viaFintypeEmbedding_apply_image π Fin.valEmbedding ⟨i, by omega⟩
    simp only [Fin.valEmbedding_apply] at h1
    rw [h1]
    simp only [π, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
    rw [hg _ hi]
    simp [f]

lemma exists_permZ (n : ℕ) (k : Fin n → ℕ) (hk : Function.Injective k) :
    ∃ σ : Equiv.Perm Z, {x | σ x ≠ x}.Finite ∧ ∀ i : Fin n, σ (eZ i) = eZ (k i) := by
  obtain ⟨σ, hσ, hσk⟩ := exists_perm_ext n k hk
  refine ⟨eZ.permCongr σ, ?_, ?_⟩
  · apply (hσ.image eZ).subset
    intro x hx
    refine ⟨eZ.symm x, ?_, by simp⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro h; apply hx; simp [Equiv.permCongr_apply, h]
  · intro i; simp [Equiv.permCongr_apply, hσk]

section Alpha
variable {K : Type} [MeasurableSpace K] [StandardBorelSpace K] {μ : Measure (XiT K)} [IsProbabilityMeasure μ]

lemma X_contr (hμ : InvM μ) (n : ℕ) (k : Fin n → ℕ) (hk : StrictMono k) :
    μ.map (fun ξ (i : Fin n) => ξ.1 (eZ (k i))) = μ.map (fun ξ (i : Fin n) => ξ.1 (eZ i)) := by
  obtain ⟨σ, hσ, hσk⟩ := exists_permZ n k hk.injective
  have hinv : ∀ g ∈ AutF, μ.map (fun ξ x => (fun x ξ => (ξ : XiT K).1 x) (g x) ξ) =
      μ.map (fun ξ x => (fun x ξ => (ξ : XiT K).1 x) x ξ) := fun g hg => hμ.mapc hg measurable_fst
  have hex := corollary_8_2 μ (fun x ξ => (ξ : XiT K).1 x) (fun x => meas_c1 x) hinv σ hσ
  have hproj : Measurable (fun (u : Z → K) (i : Fin n) => u (eZ i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have e1 : (fun ξ (i : Fin n) => (ξ : XiT K).1 (eZ (k i))) =
      (fun (u : Z → K) (i : Fin n) => u (eZ i)) ∘ (fun ξ x => (fun x ξ => (ξ : XiT K).1 x) (σ x) ξ) := by
    funext ξ i; simp [hσk]
  have e2 : (fun ξ (i : Fin n) => (ξ : XiT K).1 (eZ i)) =
      (fun (u : Z → K) (i : Fin n) => u (eZ i)) ∘ (fun ξ x => (fun x ξ => (ξ : XiT K).1 x) x ξ) := rfl
  rw [e1, e2, ← Measure.map_map hproj (measurable_pi_lambda _ (fun x => meas_c1 _)),
    ← Measure.map_map hproj (measurable_pi_lambda _ (fun x => meas_c1 _)), hex]

structure SetupK (μ : Measure (XiT K)) (ΛK : (ℕ → K) → Measure K) : Prop where
  meas : Measurable ΛK
  prob : ∀ x, IsProbabilityMeasure (ΛK x)
  inv : ∀ k : ℕ → ℕ, Function.Injective k →
    ∀ᵐ ξ ∂μ, ΛK (fun i => (ξ : XiT K).1 (eZ (k i))) = ΛK (fun i => ξ.1 (eZ i))
  ciid : CondIID μ (fun i (ξ : XiT K) => ξ.1 (eZ i)) (fun ξ => ΛK (fun i => ξ.1 (eZ i)))

noncomputable def alph (ΛK : (ℕ → K) → Measure K) (ξ : XiT K) : Measure K := ΛK (fun i => ξ.1 (eZ i))

variable {ΛK : (ℕ → K) → Measure K}

lemma alph_meas (hK : SetupK μ ΛK) : Measurable (alph ΛK) :=
  hK.meas.comp (measurable_pi_lambda _ (fun i => meas_c1 _))

lemma alph_inv (hK : SetupK μ ΛK) (g : Equiv.Perm Z) : ∀ᵐ ξ ∂μ, alph ΛK (act g ξ) = alph ΛK ξ := by
  have := hK.inv (fun i => eZ.symm (g (eZ i))) (by intro a b h; simpa using h)
  filter_upwards [this] with ξ h
  simpa [alph, act] using h

end Alpha

section Avg
variable {K : Type} [MeasurableSpace K] {μ : Measure (XiT K)} [IsProbabilityMeasure μ]

lemma avg_step {β : Type} [MeasurableSpace β] (hμ : InvM μ) {V : ℕ → XiT K → β} {θ : XiT K → Measure β}
    (hc : CondIID μ V θ) (hV : ∀ n, Measurable (V n)) (hθ : Measurable θ)
    (hθp : ∀ ξ, IsProbabilityMeasure (θ ξ))
    {B : Set β} (hB : MeasurableSet B) {Φ : XiT K → ℝ≥0∞} (hΦ : Measurable Φ) (hΦ1 : ∀ ξ, Φ ξ ≤ 1)
    {Y : XiT K → β} (hY : Measurable Y) (g : ℕ → Equiv.Perm Z) (hg : ∀ j, g j ∈ AutF)
    (hΦg : ∀ j, ∀ᵐ ξ ∂μ, Φ (act (g j) ξ) = Φ ξ) (hYg : ∀ j, ∀ᵐ ξ ∂μ, Y (act (g j) ξ) = V j ξ) :
    ∫⁻ ξ, Φ ξ * B.indicator 1 (Y ξ) ∂μ = ∫⁻ ξ, Φ ξ * θ ξ B ∂μ := by
  apply hc.average hV hθ hθp hB hΦ hΦ1
  intro j
  have hm : Measurable (fun ξ => Φ ξ * B.indicator 1 (Y ξ)) :=
    hΦ.mul ((measurable_one.indicator hB).comp hY)
  rw [← hμ.lint (hg j) hm]
  apply lintegral_congr_ae
  filter_upwards [hΦg j, hYg j] with ξ h1 h2
  rw [h1, h2]; rfl

end Avg

/-! ### Finset helpers -/

lemma togS_far {c : ℚ} {x y : Finset ℚ} (hy : ∀ q ∈ y, q < c) (hne : y ≠ x) : togS c x y = y := by
  unfold togS; rw [pre_eq_self (fun q hq => by exact_mod_cast hy q hq), if_neg hne]

lemma lo_togS {c s : ℚ} (Q y : Finset ℚ) (hs : s < c) : lo (togS c Q y) s = lo y s := by
  unfold togS; split_ifs
  · rw [lo_symmDiff, lo_single_big hs]; exact symmDiff_bot _
  · rfl

lemma min_le_bound {a b : Finset ℚ} (hab : a ≠ b) (M : ℚ) (ha : ∀ q ∈ a, q ≤ M) (hb : ∀ q ∈ b, q ≤ M) :
    (symmDiff a b).min ≤ (M : WithTop ℚ) := by
  obtain ⟨q, hq⟩ : ∃ q, q ∈ symmDiff a b := by
    by_contra hne; push Not at hne
    exact hab (symmDiff_eq_bot.1 (Finset.eq_empty_of_forall_notMem hne))
  refine (Finset.min_le hq).trans ?_
  have : q ≤ M := by
    rcases Finset.mem_symmDiff.1 hq with ⟨h, _⟩ | ⟨h, _⟩
    · exact ha q h
    · exact hb q h
  exact_mod_cast this

lemma exists_bound (S : Finset (Finset ℚ)) : ∃ M : ℚ, ∀ y ∈ S, ∀ q ∈ y, q ≤ M := by
  refine ⟨∑ y ∈ S, ∑ q ∈ y, |q|, fun y hy q hq => ?_⟩
  have h1 : |q| ≤ ∑ q ∈ y, |q| := Finset.single_le_sum (f := fun q => |q|) (fun _ _ => abs_nonneg _) hq
  have h2 : ∑ q ∈ y, |q| ≤ ∑ y ∈ S, ∑ q ∈ y, |q| :=
    Finset.single_le_sum (f := fun y => ∑ q ∈ y, |q|) (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hy
  linarith [le_abs_self q]

lemma exists_sep (E : Finset ℚ) (r : ℚ) : ∃ s : ℚ, s < r ∧ ∀ q ∈ E, q < r → q < s := by
  classical
  by_cases hE : (E.filter (· < r)).Nonempty
  · set m := (E.filter (· < r)).max' hE
    have hm : m < r := (Finset.mem_filter.1 (Finset.max'_mem _ hE)).2
    refine ⟨(m + r) / 2, by linarith, fun q hq hqr => ?_⟩
    have : q ≤ m := Finset.le_max' _ q (Finset.mem_filter.2 ⟨hq, hqr⟩)
    linarith
  · refine ⟨r - 1, by linarith, fun q hq hqr => ?_⟩
    exact absurd ⟨q, Finset.mem_filter.2 ⟨hq, hqr⟩⟩ hE

lemma lo_mf_at (f : ℚ ≃o ℚ) (A : Finset ℚ) (r : ℚ) : lo (mf f A) (f r) = mf f (lo A r) := by
  ext y; simp only [lo, Finset.mem_filter, mem_mf]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← f.le_iff_le]; simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← f.le_iff_le] at h2; simpa using h2⟩

lemma mf_fix {f : ℚ ≃o ℚ} {s : ℚ} (hf : ∀ x ≤ s, f x = x) (A : Finset ℚ) (hA : ∀ q ∈ A, q ≤ s) :
    mf f A = A := by
  ext y; rw [mem_mf]; constructor
  · intro h; have h2 := hf _ (hA _ h); rw [f.apply_symm_apply] at h2; rw [h2]; exact h
  · intro h; rw [fsymm_fix hf _ (hA y h)]; exact h

lemma lo_LS {f : ℚ ≃o ℚ} {s : ℚ} (hf : ∀ x ≤ s, f x = x) (P0 y : Finset ℚ) : lo (LS s P0 f y) s = lo y s := by
  unfold LS; split_ifs
  · exact lo_mf hf y
  · rfl


lemma pre_eq_lo {y : Finset ℚ} {r s : ℚ} (hy : ∀ q ∈ y, q < r → q < s) (hsr : s < r) : pre y r = lo y s := by
  ext q; simp only [pre, lo, Finset.mem_filter, WithTop.coe_lt_coe]; constructor
  · rintro ⟨hq, hqr⟩; exact ⟨hq, (hy q hq hqr).le⟩
  · rintro ⟨hq, hqs⟩; exact ⟨hq, lt_of_le_of_lt hqs hsr⟩

lemma le_min_of_pre_eq (A B : Finset ℚ) (m : WithTop ℚ) (h : pre A m = pre B m) : m ≤ (symmDiff A B).min := by
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx⟩ : ∃ x : ℚ, (symmDiff A B).min = x := by
    cases h' : (symmDiff A B).min with
    | top => rw [h'] at hlt; exact absurd hlt not_top_lt
    | coe x => exact ⟨x, rfl⟩
  have hxm := Finset.mem_of_min hx
  rw [hx] at hlt
  have : x ∈ pre (symmDiff A B) m := by simp only [pre, Finset.mem_filter]; exact ⟨hxm, hlt⟩
  rw [pre_symmDiff, h, symmDiff_self] at this; simp at this

lemma lo_eq_self {A : Finset ℚ} {s : ℚ} (h : ∀ q ∈ A, q ≤ s) : lo A s = A := by
  ext q; simp only [lo, Finset.mem_filter]; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h q h1⟩⟩

lemma lo_eq_insert_pre {a : Finset ℚ} {r : ℚ} (hra : r ∈ a) : lo a r = insert r (pre a r) := by
  ext q; simp only [lo, pre, Finset.mem_filter, Finset.mem_insert, WithTop.coe_lt_coe]; constructor
  · rintro ⟨hq, hqr⟩
    rcases hqr.lt_or_eq with h | h
    · exact Or.inr ⟨hq, h⟩
    · exact Or.inl h
  · rintro (rfl | ⟨hq, hqr⟩)
    · exact ⟨hra, le_rfl⟩
    · exact ⟨hq, hqr.le⟩

lemma lo_eq_pre {b : Finset ℚ} {r : ℚ} (hrb : r ∉ b) : lo b r = pre b r := by
  ext q; simp only [lo, pre, Finset.mem_filter, WithTop.coe_lt_coe]; constructor
  · rintro ⟨hq, hqr⟩
    rcases hqr.lt_or_eq with h | h
    · exact ⟨hq, h⟩
    · subst h; exact absurd hq hrb
  · rintro ⟨hq, hqr⟩; exact ⟨hq, hqr.le⟩

lemma mf_insert (f : ℚ ≃o ℚ) (x : ℚ) (A : Finset ℚ) : mf f (insert x A) = insert (f x) (mf f A) := by
  simp [mf, Finset.image_insert]

/-! ### Items and products -/

section Items
variable {K : Type} [MeasurableSpace K]

noncomputable def cInd (c : Finset ℚ × Set K) (ξ : XiT K) : ℝ≥0∞ := c.2.indicator 1 (ξ.1 c.1)
noncomputable def sInd (p : (Finset ℚ × Finset ℚ) × Set SS) (ξ : XiT K) : ℝ≥0∞ := p.2.indicator 1 (ξ.2 p.1.1 p.1.2)
noncomputable def prodC (L : List (Finset ℚ × Set K)) (ξ : XiT K) : ℝ≥0∞ := (L.map (fun c => cInd c ξ)).prod
noncomputable def prodS (L : List ((Finset ℚ × Finset ℚ) × Set SS)) (ξ : XiT K) : ℝ≥0∞ := (L.map (fun p => sInd p ξ)).prod

lemma prodC_cons (c : Finset ℚ × Set K) (L : List (Finset ℚ × Set K)) (ξ : XiT K) :
    prodC (c :: L) ξ = cInd c ξ * prodC L ξ := by simp [prodC]
lemma prodS_cons (p : (Finset ℚ × Finset ℚ) × Set SS) (L : List ((Finset ℚ × Finset ℚ) × Set SS)) (ξ : XiT K) :
    prodS (p :: L) ξ = sInd p ξ * prodS L ξ := by simp [prodS]

lemma ind_le {α : Type} (A : Set α) (x : α) : A.indicator (1 : α → ℝ≥0∞) x ≤ 1 := by
  by_cases h : x ∈ A <;> simp [Set.indicator, h]

lemma prodC_le (L : List (Finset ℚ × Set K)) (ξ : XiT K) : prodC L ξ ≤ 1 := by
  induction L with
  | nil => simp [prodC]
  | cons c L ih => rw [prodC_cons]; exact mul_le_one' (ind_le _ _) ih

lemma prodS_le (L : List ((Finset ℚ × Finset ℚ) × Set SS)) (ξ : XiT K) : prodS L ξ ≤ 1 := by
  induction L with
  | nil => simp [prodS]
  | cons c L ih => rw [prodS_cons]; exact mul_le_one' (ind_le _ _) ih

lemma meas_prodC (L : List (Finset ℚ × Set K)) (hL : ∀ c ∈ L, MeasurableSet c.2) :
    Measurable (prodC (K := K) L) := by
  induction L with
  | nil => exact (measurable_const : Measurable (fun _ : XiT K => (1:ℝ≥0∞)))
  | cons c L ih =>
    have e : prodC (K := K) (c :: L) = fun ξ => cInd c ξ * prodC L ξ := funext (prodC_cons c L)
    rw [e]
    exact (((measurable_one.indicator (hL c (List.mem_cons_self ..))).comp (meas_c1 _))).mul
      (ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)))

lemma meas_prodS (L : List ((Finset ℚ × Finset ℚ) × Set SS)) (hL : ∀ c ∈ L, MeasurableSet c.2) :
    Measurable (prodS (K := K) L) := by
  induction L with
  | nil => exact (measurable_const : Measurable (fun _ : XiT K => (1:ℝ≥0∞)))
  | cons c L ih =>
    have e : prodS (K := K) (c :: L) = fun ξ => sInd c ξ * prodS L ξ := funext (prodS_cons c L)
    rw [e]
    exact (((measurable_one.indicator (hL c (List.mem_cons_self ..))).comp (meas_c2 _ _))).mul
      (ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)))

lemma prodC_act {g : Equiv.Perm Z} {ξ : XiT K} (L : List (Finset ℚ × Set K))
    (h : ∀ c ∈ L, ξ.1 (g c.1) = ξ.1 c.1) : prodC L (act g ξ) = prodC L ξ := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [prodC_cons, prodC_cons, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    congr 1
    show c.2.indicator 1 (ξ.1 (g c.1)) = c.2.indicator 1 (ξ.1 c.1)
    rw [h c (List.mem_cons_self ..)]

lemma prodS_act {g : Equiv.Perm Z} {ξ : XiT K} (L : List ((Finset ℚ × Finset ℚ) × Set SS))
    (h : ∀ p ∈ L, ξ.2 (g p.1.1) (g p.1.2) = ξ.2 p.1.1 p.1.2) : prodS L (act g ξ) = prodS L ξ := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [prodS_cons, prodS_cons, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    congr 1
    show c.2.indicator 1 (ξ.2 (g c.1.1) (g c.1.2)) = c.2.indicator 1 (ξ.2 c.1.1 c.1.2)
    rw [h c (List.mem_cons_self ..)]

structure GoodH (μ : Measure (XiT K)) (H : XiT K → ℝ≥0∞) : Prop where
  meas : Measurable H
  le1 : ∀ ξ, H ξ ≤ 1
  htog : ∀ (c : ℚ) (Q : Finset ℚ), ∀ᵐ ξ ∂μ, H (act (tog c Q) ξ) = H ξ
  hlp : ∀ (s : ℚ) (P0 : Finset ℚ) (f : ℚ ≃o ℚ) (hf : ∀ x ≤ s, f x = x),
    ∀ᵐ ξ ∂μ, H (act (Lperm s P0 f hf) ξ) = H ξ

end Items

section Nu
variable {K : Type} [MeasurableSpace K] {μ : Measure (XiT K)} [IsProbabilityMeasure μ]
  {ΛS : (ℕ → SS) → Measure SS}

noncomputable def nu (ΛS : (ℕ → SS) → Measure SS) (ξ : XiT K) : Measure SS :=
  (2⁻¹ : ℝ≥0∞) • (kap ΛS ξ + (kap ΛS ξ).map flipS)

lemma nu_apply (ΛS : (ℕ → SS) → Measure SS) (ξ : XiT K) {B : Set SS} (hB : MeasurableSet B) :
    nu ΛS ξ B = 2⁻¹ * (kap ΛS ξ B + kap ΛS ξ (flipS ⁻¹' B)) := by
  simp only [nu, Measure.smul_apply, Measure.add_apply, Measure.map_apply measurable_flipS hB, smul_eq_mul]

lemma flip_flip_pre (B : Set SS) : flipS ⁻¹' (flipS ⁻¹' B) = B := by
  ext s; simp [flipS_flipS]

lemma nu_flip (ΛS : (ℕ → SS) → Measure SS) (ξ : XiT K) {B : Set SS} (hB : MeasurableSet B) :
    nu ΛS ξ (flipS ⁻¹' B) = nu ΛS ξ B := by
  rw [nu_apply _ _ (measurable_flipS hB), nu_apply _ _ hB, flip_flip_pre, add_comm]

lemma nu_meas (hS : SetupS μ ΛS) : Measurable (nu (K := K) ΛS) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [nu_apply _ _ hB]
  exact (((Measure.measurable_coe hB).comp (kap_meas hS)).add
    ((Measure.measurable_coe (measurable_flipS hB)).comp (kap_meas hS))).const_mul _

lemma nu_prob (hS : SetupS μ ΛS) (ξ : XiT K) : IsProbabilityMeasure (nu ΛS ξ) := by
  constructor
  rw [nu_apply _ _ MeasurableSet.univ, Set.preimage_univ]
  have h1 : kap ΛS ξ Set.univ = 1 := (hS.prob _).measure_univ
  rw [h1, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

lemma nu_le (hS : SetupS μ ΛS) (ξ : XiT K) (B : Set SS) : nu ΛS ξ B ≤ 1 := by
  have := nu_prob hS ξ; exact prob_le_one

lemma GoodH.mul_nu (hS : SetupS μ ΛS) {H : XiT K → ℝ≥0∞} (hH : GoodH μ H) {B : Set SS} (hB : MeasurableSet B) :
    GoodH μ (fun ξ => H ξ * nu ΛS ξ B) where
  meas := hH.meas.mul ((Measure.measurable_coe hB).comp (nu_meas hS))
  le1 := fun ξ => mul_le_one' (hH.le1 ξ) (nu_le hS ξ B)
  htog := fun c Q => by
    filter_upwards [hH.htog c Q, I1 hS c Q] with ξ h1 h2
    show H _ * nu ΛS _ B = H ξ * nu ΛS ξ B
    rw [h1]; unfold nu; rw [h2]
  hlp := fun s P0 f hf => by
    filter_upwards [hH.hlp s P0 f hf, I2 hS s P0 f hf] with ξ h1 h2
    show H _ * nu ΛS _ B = H ξ * nu ΛS ξ B
    rw [h1]; unfold nu; rw [h2]

end Nu

section AlphaGood
variable {K : Type} [MeasurableSpace K] [StandardBorelSpace K] {μ : Measure (XiT K)} [IsProbabilityMeasure μ]
  {ΛK : (ℕ → K) → Measure K}

lemma GoodH.mul_alph (hK : SetupK μ ΛK) {H : XiT K → ℝ≥0∞} (hH : GoodH μ H) {A : Set K} (hA : MeasurableSet A) :
    GoodH μ (fun ξ => H ξ * alph ΛK ξ A) where
  meas := hH.meas.mul ((Measure.measurable_coe hA).comp (alph_meas hK))
  le1 := fun ξ => by
    have := hK.prob (fun i => ξ.1 (eZ i))
    exact mul_le_one' (hH.le1 ξ) (show ΛK (fun i => ξ.1 (eZ i)) A ≤ 1 from prob_le_one)
  htog := fun c Q => by
    filter_upwards [hH.htog c Q, alph_inv hK (tog c Q)] with ξ h1 h2
    show H _ * alph ΛK _ A = H ξ * alph ΛK ξ A
    rw [h1, h2]
  hlp := fun s P0 f hf => by
    filter_upwards [hH.hlp s P0 f hf, alph_inv hK (Lperm s P0 f hf)] with ξ h1 h2
    show H _ * alph ΛK _ A = H ξ * alph ΛK ξ A
    rw [h1, h2]

end AlphaGood

end PhyloCSP.L96Aux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory
open scoped ENNReal

namespace PhyloCSP.L96Aux

section Steps
variable {K : Type} [MeasurableSpace K] [StandardBorelSpace K] {μ : Measure (XiT K)} [IsProbabilityMeasure μ]
  {ΛS : (ℕ → SS) → Measure SS} {ΛK : (ℕ → K) → Measure K}

lemma stepC (hS : SetupS μ ΛS) (hK : SetupK μ ΛK) {H : XiT K → ℝ≥0∞} (hH : GoodH μ H)
    (x : Finset ℚ) {A : Set K} (hA : MeasurableSet A) (rest : List (Finset ℚ × Set K))
    (hrest : ∀ c ∈ rest, MeasurableSet c.2) (Ls : List ((Finset ℚ × Finset ℚ) × Set SS))
    (hLsB : ∀ p ∈ Ls, MeasurableSet p.2)
    (hx : ∀ c ∈ rest, c.1 ≠ x) (hLs : ∀ p ∈ Ls, p.1.1 ≠ p.1.2) :
    ∫⁻ ξ, (H ξ * prodC rest ξ * prodS Ls ξ) * A.indicator 1 (ξ.1 x) ∂μ =
      ∫⁻ ξ, (H ξ * prodC rest ξ * prodS Ls ξ) * alph ΛK ξ A ∂μ := by
  classical
  obtain ⟨M, hM⟩ := exists_bound (insert x ((rest.map Prod.fst).toFinset ∪
    (Ls.map (fun p => p.1.1)).toFinset ∪ (Ls.map (fun p => p.1.2)).toFinset))
  have hMx : ∀ q ∈ x, q ≤ M := hM x (Finset.mem_insert_self _ _)
  have hMc : ∀ c ∈ rest, ∀ q ∈ c.1, q ≤ M := fun c hc => hM c.1 (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨c, hc, rfl⟩)))))
  have hMa : ∀ p ∈ Ls, ∀ q ∈ p.1.1, q ≤ M := fun p hp => hM p.1.1 (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩)))))
  have hMb : ∀ p ∈ Ls, ∀ q ∈ p.1.2, q ≤ M := fun p hp => hM p.1.2 (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩))))
  set cc : ℕ → ℚ := fun j => M + 1 + j with hcc
  have hccM : ∀ j, M < cc j := fun j => by
    simp only [hcc]; have : (0:ℚ) ≤ j := j.cast_nonneg
    linarith
  set k : ℕ → ℕ := fun j => eZ.symm ((insert (cc j) x : Finset ℚ)) with hkdef
  have hk : Function.Injective k := by
    intro i j hij
    have h1 : (insert (cc i) x : Finset ℚ) = insert (cc j) x := eZ.symm.injective hij
    have h2 : cc i ∈ (insert (cc j) x : Finset ℚ) := h1 ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 h2 with h3 | h3
    · have : (i:ℚ) = j := by simp only [hcc] at h3; linarith
      exact_mod_cast this
    · exact absurd (hMx _ h3) (not_le.2 (hccM i))
  have hc := hK.ciid.reindex k hk
  have hΦm : Measurable (fun ξ => H ξ * prodC rest ξ * prodS Ls ξ) :=
    (hH.meas.mul (meas_prodC rest hrest)).mul (meas_prodS Ls hLsB)
  have hΦ1 : ∀ ξ, H ξ * prodC rest ξ * prodS Ls ξ ≤ 1 := fun ξ =>
    mul_le_one' (mul_le_one' (hH.le1 ξ) (prodC_le _ _)) (prodS_le _ _)
  refine avg_step hS.inv hc (fun j => meas_c1 _) (alph_meas hK) (fun ξ => hK.prob _) hA hΦm hΦ1
    (meas_c1 x) (fun j => tog (cc j) x) (fun j => tog_mem _ _) ?_ ?_
  · intro j
    filter_upwards [hH.htog (cc j) x, hS.comp] with ξ h1 h2
    have hc1 : ∀ c ∈ rest, ξ.1 (tog (cc j) x c.1) = ξ.1 c.1 := fun c hc => by
      show ξ.1 (togS (cc j) x c.1) = ξ.1 c.1
      rw [togS_far (fun q hq => (hMc c hc q hq).trans_lt (hccM j)) (hx c hc)]
    have hc2 : ∀ p ∈ Ls, ξ.2 (tog (cc j) x p.1.1) (tog (cc j) x p.1.2) = ξ.2 p.1.1 p.1.2 := fun p hp => by
      show ξ.2 (togS (cc j) x p.1.1) (togS (cc j) x p.1.2) = ξ.2 p.1.1 p.1.2
      exact rho_lo h2 (hLs p hp) M (min_le_bound (hLs p hp) M (hMa p hp) (hMb p hp))
        (lo_togS _ _ (hccM j)) (lo_togS _ _ (hccM j))
    show H _ * prodC rest _ * prodS Ls _ = H ξ * prodC rest ξ * prodS Ls ξ
    rw [h1, prodC_act rest hc1, prodS_act Ls hc2]
  · intro j; refine Filter.Eventually.of_forall (fun ξ => ?_)
    show ξ.1 (togS (cc j) x x) = ξ.1 (eZ (eZ.symm (insert (cc j) x : Finset ℚ)))
    rw [togS_base (fun q hq => (hMx q hq).trans_lt (hccM j))]
    exact congrArg (fun z : Z => ξ.1 z) (eZ.apply_symm_apply _).symm

lemma coreS (hS : SetupS μ ΛS) {H : XiT K → ℝ≥0∞} (hH : GoodH μ H)
    (a b : Finset ℚ) (hab : a ≠ b) (r : ℚ) (hr : (symmDiff a b).min = (r : WithTop ℚ)) (hra : r ∈ a)
    (Ls : List ((Finset ℚ × Finset ℚ) × Set SS)) (hLsB : ∀ p ∈ Ls, MeasurableSet p.2)
    (hLs1 : ∀ p ∈ Ls, p.1.1 ≠ p.1.2) (hLs2 : ∀ p ∈ Ls, leafJoin p.1.1 p.1.2 ≠ leafJoin a b)
    (hLs3 : ∀ p ∈ Ls, (leafJoin p.1.1 p.1.2).1 ≤ (r : WithTop ℚ)) {B : Set SS} (hB : MeasurableSet B) :
    ∫⁻ ξ, (H ξ * prodS Ls ξ) * B.indicator 1 (ξ.2 a b) ∂μ = ∫⁻ ξ, (H ξ * prodS Ls ξ) * nu ΛS ξ B ∂μ := by
  classical
  set P := pre a r with hP
  have hrb : r ∉ b := by
    intro h
    have : r ∉ symmDiff a b := by simp [Finset.mem_symmDiff, hra, h]
    exact this (Finset.mem_of_min hr)
  have hPb : pre b r = P := (pre_eq_of_le_min a b (le_of_eq hr.symm)).symm
  have hPr : ∀ q ∈ P, q < r := fun q hq => by
    have := (Finset.mem_filter.1 hq).2; exact_mod_cast this
  have hPa : ∀ q ∈ P, q ∈ a := fun q hq => (Finset.mem_filter.1 hq).1
  -- separator
  obtain ⟨s, hsr, hs⟩ := exists_sep (a ∪ b ∪ ((Ls.map (fun p => p.1.1 ∪ p.1.2)).toFinset.sup id)) r
  have hsa : ∀ q ∈ a, q < r → q < s := fun q hq => hs q (by simp [hq])
  have hsb : ∀ q ∈ b, q < r → q < s := fun q hq => hs q (by simp [hq])
  have hsp : ∀ p ∈ Ls, (∀ q ∈ p.1.1, q < r → q < s) ∧ (∀ q ∈ p.1.2, q < r → q < s) := by
    intro p hp
    have hmem : p.1.1 ∪ p.1.2 ∈ (Ls.map (fun p => p.1.1 ∪ p.1.2)).toFinset :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, rfl⟩)
    have hsub := Finset.le_sup (f := id) hmem
    refine ⟨fun q hq => hs q ?_, fun q hq => hs q ?_⟩
    · exact Finset.mem_union_right _ (hsub (Finset.mem_union_left _ hq))
    · exact Finset.mem_union_right _ (hsub (Finset.mem_union_right _ hq))
  have hPs : ∀ q ∈ P, q ≤ s := fun q hq => (hsa q (hPa q hq) (hPr q hq)).le
  have hloa : lo a s = P := by rw [← pre_eq_lo hsa hsr]
  have hlob : lo b s = P := by rw [← pre_eq_lo hsb hsr, hPb]
  -- other pairs
  have hother : ∀ p ∈ Ls, (symmDiff p.1.1 p.1.2).min ≤ (s : WithTop ℚ) ∨
      (lo p.1.1 s = lo p.1.2 s ∧ lo p.1.1 s ≠ P) := by
    intro p hp
    by_cases hm : (symmDiff p.1.1 p.1.2).min ≤ (s : WithTop ℚ)
    · exact Or.inl hm
    · right
      have heq : lo p.1.1 s = lo p.1.2 s := by
        by_contra hne; exact hm (min_le_of_lo_ne _ _ s hne)
      refine ⟨heq, fun hPeq => ?_⟩
      have h1 : pre p.1.1 r = P := by rw [pre_eq_lo (hsp p hp).1 hsr, hPeq]
      have h2 : pre p.1.2 r = P := by rw [pre_eq_lo (hsp p hp).2 hsr, ← heq, hPeq]
      have hge := le_min_of_pre_eq p.1.1 p.1.2 r (h1.trans h2.symm)
      have hle : (symmDiff p.1.1 p.1.2).min ≤ (r : WithTop ℚ) := hLs3 p hp
      have hmr : (symmDiff p.1.1 p.1.2).min = (r : WithTop ℚ) := le_antisymm hle hge
      apply hLs2 p hp
      rw [leafJoin_eq, leafJoin_eq, hmr, hr, h1]
  set Φ : XiT K → ℝ≥0∞ := fun ξ => H ξ * prodS Ls ξ with hΦdef
  have hΦm : Measurable Φ := hH.meas.mul (meas_prodS Ls hLsB)
  have hΦ1 : ∀ ξ, Φ ξ ≤ 1 := fun ξ => mul_le_one' (hH.le1 ξ) (prodS_le _ _)
  -- κ part
  choose f hf hfr using fun j : ℕ => exists_oiso_one s r (r + j) hsr
    (by have : (0:ℚ) ≤ j := j.cast_nonneg
        linarith)
  have hKey : ∀ B' : Set SS, MeasurableSet B' →
      ∫⁻ ξ, Φ ξ * B'.indicator 1 (ξ.2 a b) ∂μ = ∫⁻ ξ, Φ ξ * kap ΛS ξ B' ∂μ := by
    intro B' hB'
    have ht : StrictMono (fun j : ℕ => r + j) := fun i j h => by
      simp only [add_lt_add_iff_left]; exact_mod_cast h
    have hPt : ∀ q ∈ P, q < r + ((0:ℕ):ℚ) := fun q hq => by simp only [Nat.cast_zero, add_zero]; exact hPr q hq
    refine avg_step hS.inv (ciid_spine hS P (fun j : ℕ => r + j) ht hPt) (fun n => meas_spine _ _ _)
      (kap_meas hS) (fun ξ => hS.prob _) hB' hΦm hΦ1 (meas_c2 a b) (fun j => Lperm s P (f j) (hf j))
      (fun j => Lperm_mem _ _ _ _) ?_ ?_
    · intro j
      filter_upwards [hH.hlp s P (f j) (hf j), hS.comp] with ξ h1 h2
      have hc2 : ∀ p ∈ Ls, ξ.2 (Lperm s P (f j) (hf j) p.1.1) (Lperm s P (f j) (hf j) p.1.2) =
          ξ.2 p.1.1 p.1.2 := fun p hp => by
        show ξ.2 (LS s P (f j) p.1.1) (LS s P (f j) p.1.2) = ξ.2 p.1.1 p.1.2
        rcases hother p hp with hm | ⟨heq, hne⟩
        · exact rho_lo h2 (hLs1 p hp) s hm (lo_LS (hf j) _ _) (lo_LS (hf j) _ _)
        · unfold LS; rw [if_neg hne, if_neg (heq ▸ hne)]
      show H _ * prodS Ls _ = H ξ * prodS Ls ξ
      rw [h1, prodS_act Ls hc2]
    · intro j
      filter_upwards [hS.comp] with ξ h2
      show ξ.2 (LS s P (f j) a) (LS s P (f j) b) = ξ.2 (insert (r + j) P : Finset ℚ) P
      have hLa : LS s P (f j) a = mf (f j) a := by unfold LS; rw [if_pos hloa]
      have hLb : LS s P (f j) b = mf (f j) b := by unfold LS; rw [if_pos hlob]
      have hj0 : (0:ℚ) ≤ j := j.cast_nonneg
      have hnot : r + j ∉ P := fun h => by have := hPr _ h; linarith
      have hne' : (insert (r + j) P : Finset ℚ) ≠ P := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
      have hmin' : (symmDiff (insert (r + j) P) P).min ≤ ((r + j : ℚ) : WithTop ℚ) :=
        Finset.min_le (Finset.mem_symmDiff.2 (Or.inl ⟨Finset.mem_insert_self _ _, hnot⟩))
      rw [hLa, hLb]
      refine rho_lo h2 hne' (r + j) hmin' ?_ ?_
      · rw [lo_eq_self (A := insert (r + j) P) (fun q hq => by
          rcases Finset.mem_insert.1 hq with rfl | hq
          · exact le_rfl
          · have := hPr q hq; linarith)]
        rw [show r + (j:ℚ) = f j r from (hfr j).symm, lo_mf_at, lo_eq_insert_pre hra, mf_insert,
          mf_fix (hf j) _ hPs]
      · rw [lo_eq_self (A := P) (fun q hq => by have := hPr q hq; linarith)]
        rw [show r + (j:ℚ) = f j r from (hfr j).symm, lo_mf_at, lo_eq_pre hrb, hPb, mf_fix (hf j) _ hPs]
  -- flip part
  have hF : ∫⁻ ξ, Φ ξ * B.indicator 1 (ξ.2 a b) ∂μ =
      ∫⁻ ξ, Φ ξ * (flipS ⁻¹' B).indicator 1 (ξ.2 a b) ∂μ := by
    have hm : Measurable (fun ξ => Φ ξ * B.indicator 1 (ξ.2 a b)) :=
      hΦm.mul ((measurable_one.indicator hB).comp (meas_c2 a b))
    rw [← hS.inv.lint (tog_mem r P) hm]
    apply lintegral_congr_ae
    filter_upwards [hH.htog r P, hS.comp] with ξ h1 h2
    have hc2 : ∀ p ∈ Ls, ξ.2 (tog r P p.1.1) (tog r P p.1.2) = ξ.2 p.1.1 p.1.2 := fun p hp => by
      show ξ.2 (togS r P p.1.1) (togS r P p.1.2) = ξ.2 p.1.1 p.1.2
      rcases hother p hp with hm | ⟨heq, hne⟩
      · exact rho_lo h2 (hLs1 p hp) s hm (lo_togS _ _ hsr) (lo_togS _ _ hsr)
      · unfold togS
        rw [pre_eq_lo (hsp p hp).1 hsr, pre_eq_lo (hsp p hp).2 hsr, if_neg hne, if_neg (heq ▸ hne)]
    have hab' : symmDiff a {r} ≠ symmDiff b {r} := by
      intro h; apply hab
      have := congrArg (fun X => symmDiff X {r}) h
      simpa [symmDiff_symmDiff_cancel_right] using this
    have hj : leafJoin a b = leafJoin (symmDiff a {r}) (symmDiff b {r}) := by
      rw [leafJoin_eq, leafJoin_eq, symmDiff_tog_tog, pre_tog_of_le a (le_of_eq hr)]
    have hneg : ¬ (a = symmDiff a {r} ∨ VtxLt (leafJoin a (symmDiff a {r})) (leafJoin a b)) := by
      rintro (h | h)
      · have : r ∈ symmDiff a {r} := by rw [← h]; exact hra
        simp [Finset.mem_symmDiff, hra] at this
      · rw [VtxLt_iff, leafJoin_eq, leafJoin_eq, symmDiff_symmDiff_cancel_left, Finset.min_singleton, hr] at h
        exact lt_irrefl _ h.1
    have hρ : ξ.2 (tog r P a) (tog r P b) = flipS (ξ.2 a b) := by
      show ξ.2 (togS r P a) (togS r P b) = flipS (ξ.2 a b)
      unfold togS
      rw [if_pos hP.symm, if_pos hPb]
      exact h2.flip hab hab' hj hneg
    show H _ * prodS Ls _ * B.indicator 1 (ξ.2 (tog r P a) (tog r P b)) =
      H ξ * prodS Ls ξ * (flipS ⁻¹' B).indicator 1 (ξ.2 a b)
    rw [h1, prodS_act Ls hc2, hρ]
    rfl
  have hK1 := hKey B hB
  have hK2 := hKey (flipS ⁻¹' B) (measurable_flipS hB)
  have hmk : ∀ B' : Set SS, MeasurableSet B' → Measurable (fun ξ => Φ ξ * kap ΛS ξ B') :=
    fun B' hB' => hΦm.mul ((Measure.measurable_coe hB').comp (kap_meas hS))
  calc ∫⁻ ξ, Φ ξ * B.indicator 1 (ξ.2 a b) ∂μ
      = 2⁻¹ * ∫⁻ ξ, Φ ξ * B.indicator 1 (ξ.2 a b) ∂μ +
          2⁻¹ * ∫⁻ ξ, Φ ξ * (flipS ⁻¹' B).indicator 1 (ξ.2 a b) ∂μ := by
        rw [← hF, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    _ = 2⁻¹ * ∫⁻ ξ, Φ ξ * kap ΛS ξ B ∂μ + 2⁻¹ * ∫⁻ ξ, Φ ξ * kap ΛS ξ (flipS ⁻¹' B) ∂μ := by
        rw [hK1, hK2]
    _ = ∫⁻ ξ, Φ ξ * nu ΛS ξ B ∂μ := by
        rw [← lintegral_const_mul _ (hmk B hB), ← lintegral_const_mul _ (hmk _ (measurable_flipS hB)),
          ← lintegral_add_left ((hmk B hB).const_mul _)]
        congr 1; funext ξ; rw [nu_apply _ _ hB]; ring

lemma stepS (hS : SetupS μ ΛS) {H : XiT K → ℝ≥0∞} (hH : GoodH μ H)
    (a b : Finset ℚ) (hab : a ≠ b)
    (Ls : List ((Finset ℚ × Finset ℚ) × Set SS)) (hLsB : ∀ p ∈ Ls, MeasurableSet p.2)
    (hLs1 : ∀ p ∈ Ls, p.1.1 ≠ p.1.2) (hLs2 : ∀ p ∈ Ls, leafJoin p.1.1 p.1.2 ≠ leafJoin a b)
    (hLs3 : ∀ p ∈ Ls, (leafJoin p.1.1 p.1.2).1 ≤ (leafJoin a b).1) {B : Set SS} (hB : MeasurableSet B) :
    ∫⁻ ξ, (H ξ * prodS Ls ξ) * B.indicator 1 (ξ.2 a b) ∂μ = ∫⁻ ξ, (H ξ * prodS Ls ξ) * nu ΛS ξ B ∂μ := by
  obtain ⟨q, hq⟩ : ∃ q, q ∈ symmDiff a b := by
    by_contra hne; push Not at hne
    exact hab (symmDiff_eq_bot.1 (Finset.eq_empty_of_forall_notMem hne))
  obtain ⟨r, hr⟩ := Finset.min_of_mem hq
  have hrab : r ∈ symmDiff a b := Finset.mem_of_min hr
  have hv1 : (leafJoin a b).1 = (r : WithTop ℚ) := hr
  have hLs3' : ∀ p ∈ Ls, (leafJoin p.1.1 p.1.2).1 ≤ (r : WithTop ℚ) := fun p hp => hv1 ▸ hLs3 p hp
  rcases Finset.mem_symmDiff.1 hrab with ⟨hra, _⟩ | ⟨hrb, hra⟩
  · exact coreS hS hH a b hab r hr hra Ls hLsB hLs1 hLs2 hLs3' hB
  · have hr' : (symmDiff b a).min = (r : WithTop ℚ) := by rw [symmDiff_comm]; exact hr
    have h := coreS hS hH b a hab.symm r hr' hrb Ls hLsB hLs1
      (fun p hp => by rw [leafJoin_comm b a]; exact hLs2 p hp) hLs3' (measurable_flipS hB)
    have e1 : ∫⁻ ξ, (H ξ * prodS Ls ξ) * B.indicator 1 (ξ.2 a b) ∂μ =
        ∫⁻ ξ, (H ξ * prodS Ls ξ) * (flipS ⁻¹' B).indicator 1 (ξ.2 b a) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hS.comp] with ξ h2
      rw [rho_swap h2 hab]; rfl
    rw [e1, h]
    congr 1; funext ξ; rw [nu_flip _ _ hB]

noncomputable def prodA (ΛK : (ℕ → K) → Measure K) (L : List (Finset ℚ × Set K)) (ξ : XiT K) : ℝ≥0∞ :=
  (L.map (fun c => alph ΛK ξ c.2)).prod
noncomputable def prodN (ΛS : (ℕ → SS) → Measure SS) (L : List ((Finset ℚ × Finset ℚ) × Set SS))
    (ξ : XiT K) : ℝ≥0∞ := (L.map (fun p => nu ΛS ξ p.2)).prod

lemma mainS (hS : SetupS μ ΛS) : ∀ (N : ℕ) (Ls : List ((Finset ℚ × Finset ℚ) × Set SS)), Ls.length = N →
    (∀ p ∈ Ls, MeasurableSet p.2) → (∀ p ∈ Ls, p.1.1 ≠ p.1.2) →
    Ls.Pairwise (fun p q => leafJoin p.1.1 p.1.2 ≠ leafJoin q.1.1 q.1.2) →
    ∀ H, GoodH μ H → ∫⁻ ξ, H ξ * prodS Ls ξ ∂μ = ∫⁻ ξ, H ξ * prodN ΛS Ls ξ ∂μ := by
  intro N
  induction N with
  | zero =>
    intro Ls hl _ _ _ H _
    rw [List.length_eq_zero_iff.1 hl]; simp [prodS, prodN]
  | succ N ih =>
    intro Ls hl hB h1 h2 H hH
    classical
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos (by omega : 0 < Ls.length)
    obtain ⟨p0, hp0, hmax⟩ := Ls.toFinset.exists_max_image (fun p => (leafJoin p.1.1 p.1.2).1)
      ⟨x0, List.mem_toFinset.2 hx0⟩
    rw [List.mem_toFinset] at hp0
    have hperm := List.perm_cons_erase hp0
    have hsub : ∀ p ∈ Ls.erase p0, p ∈ Ls := fun p hp => List.mem_of_mem_erase hp
    have hpw := (hperm.pairwise_iff (fun h => Ne.symm h)).1 h2
    rw [List.pairwise_cons] at hpw
    have hlen : (Ls.erase p0).length = N := by rw [List.length_erase_of_mem hp0, hl]; rfl
    have eS : ∀ ξ : XiT K, prodS Ls ξ = sInd p0 ξ * prodS (Ls.erase p0) ξ := fun ξ => by
      unfold prodS; rw [(hperm.map (fun p => sInd p ξ)).prod_eq]; simp
    have eN : ∀ ξ : XiT K, prodN ΛS Ls ξ = nu ΛS ξ p0.2 * prodN ΛS (Ls.erase p0) ξ := fun ξ => by
      unfold prodN; rw [(hperm.map (fun p => nu ΛS ξ p.2)).prod_eq]; simp
    have hstep := stepS hS hH p0.1.1 p0.1.2 (h1 p0 hp0) (Ls.erase p0) (fun p hp => hB p (hsub p hp))
      (fun p hp => h1 p (hsub p hp)) (fun p hp => (hpw.1 p hp).symm)
      (fun p hp => hmax p (List.mem_toFinset.2 (hsub p hp))) (hB p0 hp0)
    have hIH := ih (Ls.erase p0) hlen (fun p hp => hB p (hsub p hp)) (fun p hp => h1 p (hsub p hp)) hpw.2
      (fun ξ => H ξ * nu ΛS ξ p0.2) (hH.mul_nu hS (hB p0 hp0))
    calc ∫⁻ ξ, H ξ * prodS Ls ξ ∂μ
        = ∫⁻ ξ, (H ξ * prodS (Ls.erase p0) ξ) * p0.2.indicator 1 (ξ.2 p0.1.1 p0.1.2) ∂μ := by
          congr 1; funext ξ; rw [eS]; unfold sInd; ring
      _ = ∫⁻ ξ, (H ξ * prodS (Ls.erase p0) ξ) * nu ΛS ξ p0.2 ∂μ := hstep
      _ = ∫⁻ ξ, (H ξ * nu ΛS ξ p0.2) * prodS (Ls.erase p0) ξ ∂μ := by congr 1; funext ξ; ring
      _ = ∫⁻ ξ, (H ξ * nu ΛS ξ p0.2) * prodN ΛS (Ls.erase p0) ξ ∂μ := hIH
      _ = ∫⁻ ξ, H ξ * prodN ΛS Ls ξ ∂μ := by congr 1; funext ξ; rw [eN]; ring

lemma mainC (hS : SetupS μ ΛS) (hK : SetupK μ ΛK) (Ls : List ((Finset ℚ × Finset ℚ) × Set SS))
    (hLsB : ∀ p ∈ Ls, MeasurableSet p.2) (hLs1 : ∀ p ∈ Ls, p.1.1 ≠ p.1.2)
    (hLs2 : Ls.Pairwise (fun p q => leafJoin p.1.1 p.1.2 ≠ leafJoin q.1.1 q.1.2)) :
    ∀ (Lc : List (Finset ℚ × Set K)), (∀ c ∈ Lc, MeasurableSet c.2) → Lc.Pairwise (fun c d => c.1 ≠ d.1) →
    ∀ H, GoodH μ H → ∫⁻ ξ, H ξ * prodC Lc ξ * prodS Ls ξ ∂μ =
      ∫⁻ ξ, H ξ * prodA ΛK Lc ξ * prodN ΛS Ls ξ ∂μ := by
  intro Lc
  induction Lc with
  | nil =>
    intro _ _ H hH
    have e1 : ∀ ξ, prodC (K := K) [] ξ = 1 := fun _ => rfl
    have e2 : ∀ ξ, prodA (K := K) ΛK [] ξ = 1 := fun _ => rfl
    simp only [e1, e2, mul_one]
    exact mainS hS _ Ls rfl hLsB hLs1 hLs2 H hH
  | cons c rest ih =>
    intro hB hpw H hH
    rw [List.pairwise_cons] at hpw
    have hstep := stepC hS hK hH c.1 (hB c (List.mem_cons_self ..)) rest
      (fun d hd => hB d (List.mem_cons_of_mem _ hd)) Ls hLsB (fun d hd => (hpw.1 d hd).symm) hLs1
    have hIH := ih (fun d hd => hB d (List.mem_cons_of_mem _ hd)) hpw.2 (fun ξ => H ξ * alph ΛK ξ c.2)
      (hH.mul_alph hK (hB c (List.mem_cons_self ..)))
    calc ∫⁻ ξ, H ξ * prodC (c :: rest) ξ * prodS Ls ξ ∂μ
        = ∫⁻ ξ, (H ξ * prodC rest ξ * prodS Ls ξ) * c.2.indicator 1 (ξ.1 c.1) ∂μ := by
          congr 1; funext ξ; rw [prodC_cons]; unfold cInd; ring
      _ = ∫⁻ ξ, (H ξ * prodC rest ξ * prodS Ls ξ) * alph ΛK ξ c.2 ∂μ := hstep
      _ = ∫⁻ ξ, (H ξ * alph ΛK ξ c.2) * prodC rest ξ * prodS Ls ξ ∂μ := by congr 1; funext ξ; ring
      _ = ∫⁻ ξ, (H ξ * alph ΛK ξ c.2) * prodA ΛK rest ξ * prodN ΛS Ls ξ ∂μ := hIH
      _ = ∫⁻ ξ, H ξ * prodA ΛK (c :: rest) ξ * prodN ΛS Ls ξ ∂μ := by
          congr 1; funext ξ; simp only [prodA, List.map_cons, List.prod_cons]; ring

end Steps

end PhyloCSP.L96Aux

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory
open scoped ENNReal

namespace PhyloCSP.L96Aux

def CompatAt (a b a' b' : Z) (ρ : Z → Z → SS) : Prop :=
  a ≠ b → a' ≠ b' → leafJoin a b = leafJoin a' b' →
      ρ a' b' = if a = a' ∨ VtxLt (leafJoin a a') (leafJoin a b) then ρ a b else fun i => !(ρ a b i)

lemma meas_compatAt {K : Type} [MeasurableSpace K] (a b a' b' : Z) :
    MeasurableSet {ξ : XiT K | CompatAt a b a' b' ξ.2} := by
  by_cases h : a ≠ b ∧ a' ≠ b' ∧ leafJoin a b = leafJoin a' b'
  · have e : {ξ : XiT K | CompatAt a b a' b' ξ.2} = {ξ : XiT K | ξ.2 a' b' =
        if a = a' ∨ VtxLt (leafJoin a a') (leafJoin a b) then ξ.2 a b else fun i => !(ξ.2 a b i)} := by
      ext ξ; simp only [Set.mem_ofPred_eq, CompatAt]
      exact ⟨fun hh => hh h.1 h.2.1 h.2.2, fun hh _ _ _ => hh⟩
    rw [e]
    exact measurableSet_eq_fun (meas_c2 a' b')
      (Measurable.ite (MeasurableSet.const _) (meas_c2 a b) (measurable_flipS.comp (meas_c2 a b)))
  · have e : {ξ : XiT K | CompatAt a b a' b' ξ.2} = Set.univ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, CompatAt]
      intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ h
    rw [e]; exact MeasurableSet.univ

lemma meas_compat {K : Type} [MeasurableSpace K] : MeasurableSet {ξ : XiT K | Compat ξ.2} := by
  have : {ξ : XiT K | Compat ξ.2} = ⋂ (a : Z) (b : Z) (a' : Z) (b' : Z), {ξ : XiT K | CompatAt a b a' b' ξ.2} := by
    ext ξ; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [this]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun a' =>
    MeasurableSet.iInter fun b' => meas_compatAt a b a' b'

open Classical in
lemma prod_indicator_one {ι α : Type} [Fintype ι] (A : ι → Set α) (y : ι → α) :
    ∏ i, (A i).indicator (1 : α → ℝ≥0∞) (y i) = if ∀ i, y i ∈ A i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one (fun i _ => by simp [h i])
  · push Not at h; obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem lemma_9_6_aux {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] [StandardBorelSpace K]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → Z → K) (R : Ω → Z → Z → ℕ × ℕ → Bool) (hU : Measurable U) (hR : Measurable R)
    (hinv : ∀ g ∈ AutF,
      P.map (fun ω => ((fun x => U ω (g x)), (fun a b => R ω (g a) (g b)))) =
        P.map (fun ω => (U ω, R ω)))
    (hcompat : ∀ᵐ ω ∂P, ∀ a b a' b' : Z, a ≠ b → a' ≠ b' →
      leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') →
      R ω a' b' = if a = a' ∨ VtxLt (leafJoin (zSet a) (zSet a')) (leafJoin (zSet a) (zSet b))
        then R ω a b else fun i => !(R ω a b i)) :
    ∃ (α : Ω → Measure K) (ν : Ω → Measure (ℕ × ℕ → Bool)),
      Measurable α ∧ Measurable ν ∧
      (∀ ω, IsProbabilityMeasure (α ω)) ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ ω, (ν ω).map (fun s i => !s i) = ν ω) ∧
      ∀ (n m : ℕ) (x : Fin n ↪ Z) (p : Fin m → Z × Z), (∀ k, (p k).1 ≠ (p k).2) →
        (∀ k l, k ≠ l → leafJoin (zSet (p k).1) (zSet (p k).2) ≠
          leafJoin (zSet (p l).1) (zSet (p l).2)) →
        ∀ (A : Fin n → Set K) (B : Fin m → Set (ℕ × ℕ → Bool)),
          (∀ i, MeasurableSet (A i)) → (∀ k, MeasurableSet (B k)) →
          ∀ W : Set (Measure K × Measure (ℕ × ℕ → Bool)), MeasurableSet W →
            P {ω | (α ω, ν ω) ∈ W ∧ (∀ i, U ω (x i) ∈ A i) ∧ ∀ k, R ω (p k).1 (p k).2 ∈ B k} =
              ∫⁻ ω in {ω | (α ω, ν ω) ∈ W}, (∏ i, α ω (A i)) * ∏ k, ν ω (B k) ∂P := by
  set Ψ : Ω → XiT K := fun ω => (U ω, R ω) with hΨ
  have hΨm : Measurable Ψ := hU.prodMk hR
  set μ : Measure (XiT K) := P.map Ψ with hμdef
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hΨm.aemeasurable
  have hμ : InvM μ := by
    intro g hg
    rw [hμdef, Measure.map_map (measurable_act g) hΨm]
    exact hinv g hg
  have hcomp : ∀ᵐ ξ ∂μ, Compat ξ.2 := (ae_map_iff hΨm.aemeasurable meas_compat).2 hcompat
  obtain ⟨ΛS, hΛSm, hΛSp, -, hΛSb⟩ := deFinetti_contractable μ (fun n ξ => Yseq (K := K) n ξ)
    (fun n => meas_spine _ _ _) (fun n k hk => Y_contr hμ n k hk)
  have hS : SetupS μ ΛS := ⟨hμ, hcomp, hΛSm, hΛSp, hΛSb⟩
  obtain ⟨ΛK, hΛKm, hΛKp, hΛKc, hΛKb⟩ := deFinetti_contractable μ (fun i (ξ : XiT K) => ξ.1 (eZ i))
    (fun i => meas_c1 _) (fun n k hk => X_contr hμ n k hk)
  have hK : SetupK μ ΛK := ⟨hΛKm, hΛKp, hΛKc, hΛKb⟩
  refine ⟨fun ω => alph ΛK (Ψ ω), fun ω => nu ΛS (Ψ ω), (alph_meas hK).comp hΨm, (nu_meas hS).comp hΨm,
    fun ω => hK.prob _, fun ω => nu_prob hS _, ?_, ?_⟩
  · intro ω
    ext B hB
    show ((nu ΛS (Ψ ω)).map flipS) B = _
    rw [Measure.map_apply measurable_flipS hB]
    exact nu_flip _ _ hB
  · intro n m x p hp hpd A B hA hB W hW
    set Lc : List (Finset ℚ × Set K) := List.ofFn (fun i => ((x i : Finset ℚ), A i)) with hLc
    set Ls : List ((Finset ℚ × Finset ℚ) × Set SS) :=
      List.ofFn (fun k => ((((p k).1 : Finset ℚ), ((p k).2 : Finset ℚ)), B k)) with hLs
    have hWm : MeasurableSet {ξ : XiT K | (alph ΛK ξ, nu ΛS ξ) ∈ W} :=
      ((alph_meas hK).prodMk (nu_meas hS)) hW
    set H : XiT K → ℝ≥0∞ := {ξ : XiT K | (alph ΛK ξ, nu ΛS ξ) ∈ W}.indicator 1 with hHdef
    have hH : GoodH μ H := by
      refine ⟨measurable_one.indicator hWm, fun ξ => ind_le _ _, fun c Q => ?_, fun s P0 f hf => ?_⟩
      · filter_upwards [alph_inv hK (tog c Q), I1 hS c Q] with ξ h1 h2
        have h3 : nu ΛS (act (tog c Q) ξ) = nu ΛS ξ := by unfold nu; rw [h2]
        simp only [hHdef]
        by_cases hx : ξ ∈ {ξ : XiT K | (alph ΛK ξ, nu ΛS ξ) ∈ W}
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by simpa [h1, h3] using hx)]; rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by simpa [h1, h3] using hx)]
      · filter_upwards [alph_inv hK (Lperm s P0 f hf), I2 hS s P0 f hf] with ξ h1 h2
        have h3 : nu ΛS (act (Lperm s P0 f hf) ξ) = nu ΛS ξ := by unfold nu; rw [h2]
        simp only [hHdef]
        by_cases hx : ξ ∈ {ξ : XiT K | (alph ΛK ξ, nu ΛS ξ) ∈ W}
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by simpa [h1, h3] using hx)]; rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by simpa [h1, h3] using hx)]
    have hLcB : ∀ c ∈ Lc, MeasurableSet c.2 := by
      intro c hc; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc; exact hA i
    have hLcpw : Lc.Pairwise (fun c d => c.1 ≠ d.1) :=
      List.pairwise_ofFn.2 (fun i j hij => x.injective.ne hij.ne)
    have hLsB : ∀ q ∈ Ls, MeasurableSet q.2 := by
      intro q hq; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hq; exact hB k
    have hLs1 : ∀ q ∈ Ls, q.1.1 ≠ q.1.2 := by
      intro q hq; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hq; exact hp k
    have hLs2 : Ls.Pairwise (fun q q' => leafJoin q.1.1 q.1.2 ≠ leafJoin q'.1.1 q'.1.2) :=
      List.pairwise_ofFn.2 (fun k l hkl => hpd k l hkl.ne)
    have hmain := mainC hS hK Ls hLsB hLs1 hLs2 Lc hLcB hLcpw H hH
    have eC : ∀ ξ : XiT K, prodC Lc ξ = ∏ i, (A i).indicator 1 (ξ.1 (x i)) := fun ξ => by
      simp only [hLc, prodC, List.map_ofFn, List.prod_ofFn]; rfl
    have eS : ∀ ξ : XiT K, prodS Ls ξ = ∏ k, (B k).indicator 1 (ξ.2 (p k).1 (p k).2) := fun ξ => by
      simp only [hLs, prodS, List.map_ofFn, List.prod_ofFn]; rfl
    have eA : ∀ ξ : XiT K, prodA ΛK Lc ξ = ∏ i, alph ΛK ξ (A i) := fun ξ => by
      simp only [hLc, prodA, List.map_ofFn, List.prod_ofFn]; rfl
    have eN : ∀ ξ : XiT K, prodN ΛS Ls ξ = ∏ k, nu ΛS ξ (B k) := fun ξ => by
      simp only [hLs, prodN, List.map_ofFn, List.prod_ofFn]; rfl
    set S : Set (XiT K) := {ξ | (alph ΛK ξ, nu ΛS ξ) ∈ W ∧ (∀ i, ξ.1 (x i) ∈ A i) ∧
      ∀ k, ξ.2 (p k).1 (p k).2 ∈ B k} with hSdef
    have hSm : MeasurableSet S := by
      have : S = {ξ : XiT K | (alph ΛK ξ, nu ΛS ξ) ∈ W} ∩ ((⋂ i, (fun ξ : XiT K => ξ.1 (x i)) ⁻¹' A i) ∩
          ⋂ k, (fun ξ : XiT K => ξ.2 (p k).1 (p k).2) ⁻¹' B k) := by
        ext ξ; simp [hSdef]
      rw [this]
      exact hWm.inter ((MeasurableSet.iInter fun i => meas_c1 _ (hA i)).inter
        (MeasurableSet.iInter fun k => meas_c2 _ _ (hB k)))
    have hpt : ∀ ξ, S.indicator 1 ξ = H ξ * prodC Lc ξ * prodS Ls ξ := fun ξ => by
      rw [eC, eS, prod_indicator_one, prod_indicator_one (fun k => B k) (fun k => ξ.2 (p k).1 (p k).2)]
      simp only [hHdef, hSdef, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases h1 : (alph ΛK ξ, nu ΛS ξ) ∈ W <;> by_cases h2 : ∀ i, ξ.1 (x i) ∈ A i <;>
        by_cases h3 : ∀ k, ξ.2 (p k).1 (p k).2 ∈ B k <;> simp [h1, h2, h3]
    have hfm : Measurable (fun ξ : XiT K => (∏ i, alph ΛK ξ (A i)) * ∏ k, nu ΛS ξ (B k)) :=
      (Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hA i)).comp (alph_meas hK))).mul
        (Finset.measurable_prod _ (fun k _ => (Measure.measurable_coe (hB k)).comp (nu_meas hS)))
    calc P {ω | (alph ΛK (Ψ ω), nu ΛS (Ψ ω)) ∈ W ∧ (∀ i, U ω (x i) ∈ A i) ∧ ∀ k, R ω (p k).1 (p k).2 ∈ B k}
        = μ S := by rw [hμdef, Measure.map_apply hΨm hSm]; rfl
      _ = ∫⁻ ξ, S.indicator 1 ξ ∂μ := (lintegral_indicator_one hSm).symm
      _ = ∫⁻ ξ, H ξ * prodC Lc ξ * prodS Ls ξ ∂μ := by congr 1; funext ξ; exact hpt ξ
      _ = ∫⁻ ξ, H ξ * prodA ΛK Lc ξ * prodN ΛS Ls ξ ∂μ := hmain
      _ = ∫⁻ ξ in {ξ : XiT K | (alph ΛK ξ, nu ΛS ξ) ∈ W},
            (∏ i, alph ΛK ξ (A i)) * ∏ k, nu ΛS ξ (B k) ∂μ := by
          rw [← lintegral_indicator hWm]
          congr 1; funext ξ
          rw [eA, eN]
          simp only [hHdef]
          by_cases hx : ξ ∈ {ξ : XiT K | (alph ΛK ξ, nu ΛS ξ) ∈ W}
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
      _ = _ := by rw [hμdef, setLIntegral_map hWm hfm hΨm]; rfl

end PhyloCSP.L96Aux

open PhyloCSP in
theorem solution {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K] [StandardBorelSpace K]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → Z → K) (R : Ω → Z → Z → ℕ × ℕ → Bool) (hU : Measurable U) (hR : Measurable R)
    (hinv : ∀ g ∈ AutF,
      P.map (fun ω => ((fun x => U ω (g x)), (fun a b => R ω (g a) (g b)))) =
        P.map (fun ω => (U ω, R ω)))
    (hcompat : ∀ᵐ ω ∂P, ∀ a b a' b' : Z, a ≠ b → a' ≠ b' →
      leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') →
      R ω a' b' = if a = a' ∨ VtxLt (leafJoin (zSet a) (zSet a')) (leafJoin (zSet a) (zSet b))
        then R ω a b else fun i => !(R ω a b i)) :
    ∃ (α : Ω → Measure K) (ν : Ω → Measure (ℕ × ℕ → Bool)),
      Measurable α ∧ Measurable ν ∧
      (∀ ω, IsProbabilityMeasure (α ω)) ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ ω, (ν ω).map (fun s i => !s i) = ν ω) ∧
      ∀ (n m : ℕ) (x : Fin n ↪ Z) (p : Fin m → Z × Z), (∀ k, (p k).1 ≠ (p k).2) →
        (∀ k l, k ≠ l → leafJoin (zSet (p k).1) (zSet (p k).2) ≠
          leafJoin (zSet (p l).1) (zSet (p l).2)) →
        ∀ (A : Fin n → Set K) (B : Fin m → Set (ℕ × ℕ → Bool)),
          (∀ i, MeasurableSet (A i)) → (∀ k, MeasurableSet (B k)) →
          ∀ W : Set (Measure K × Measure (ℕ × ℕ → Bool)), MeasurableSet W →
            P {ω | (α ω, ν ω) ∈ W ∧ (∀ i, U ω (x i) ∈ A i) ∧ ∀ k, R ω (p k).1 (p k).2 ∈ B k} =
              ∫⁻ ω in {ω | (α ω, ν ω) ∈ W}, (∏ i, α ω (A i)) * ∏ k, ν ω (B k) ∂P :=
  PhyloCSP.L96Aux.lemma_9_6_aux P U R hU hR hinv hcompat
