-- Prove2me | solution 2 for FoundationsML.ModelSelection.srm_learning_guarantee_v2
-- status  : ACCEPTED   (disprove)
-- author  : @Jie Luo
-- created : 2026-12-12T18:26:48.221476+00:00
-- url     : https://prove2.me/submissions/a5e8aa99-eac9-45cb-a365-401a9b06ef39

import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Mathlib
import Theorems.hex_10.hex_7a.Thm_FoundationsML_MultiClass_binary_class_rademacher_le_sqrt_log_patterns

section

open MeasureTheory
open FoundationsML.ModelSelection Set Classical
noncomputable section
set_option autoImplicit false

namespace M6
set_option linter.all false
set_option maxHeartbeats 1000000

variable {Y : Type} [LinearOrder Y]

def sign (b : Bool) : ℝ := if b then 1 else -1

def initials (a : Bool → Option Y) (x : Bool × Y) : Bool :=
  match a x.1 with
  | none => true
  | some u => decide (x.2 < u)

def family (Y : Type) [LinearOrder Y] (d : ℕ) : Set (Bool × Y → ℝ) :=
  {f | ∃ (a : Bool → Option Y) (E : Finset (Bool × Y)), E.card ≤ d ∧
    (∀ x, f x = 1 ∨ f x = -1) ∧ ∀ x, x ∉ E → f x = sign (initials a x)}

lemma pm (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]
lemma mem {Y : Type} [LinearOrder Y] (a : Bool → Option Y) (d : ℕ) :
    (fun x => sign (initials a x)) ∈ family Y d :=
  ⟨a,∅,by simp,fun _ => pm _,fun _ _ => rfl⟩
lemma nonempty (Y : Type) [LinearOrder Y] (d : ℕ) : (family Y d).Nonempty :=
  ⟨_, mem (fun _ => none) d⟩
lemma binary {d : ℕ} {f : Bool × Y → ℝ} (hf : f ∈ family Y d) (x : Bool × Y) :
    f x = 1 ∨ f x = -1 := by
  obtain ⟨_,_,_,hf,_⟩ := hf
  exact hf x
end M6
end
end
section
open MeasureTheory FoundationsML.ModelSelection Set Classical
noncomputable section
set_option autoImplicit false

namespace M6
set_option linter.all false
set_option maxHeartbeats 1200000

variable {Y : Type} [LinearOrder Y] {m d : ℕ}
abbrev I (m : ℕ) := Fin m
abbrev Signs (m : ℕ) := Fin m → Bool
abbrev Data (m : ℕ) (Y : Type) := Fin m → Bool × Y
def rep (S : Data m Y) (i : Fin m) :=
  (Finset.univ.filter (fun j => S j = S i)).min' ⟨i,by simp⟩

def same (S U : Data m Y) :=
  (∀ i j, S i = S j ↔ U i = U j) ∧ ∀ i, (S i).1 = (U i).1

def vote (S : Data m Y) (σ : Signs m) (i : Fin m) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j => S j = S i), if σ j then (1:ℤ) else -1

def active (S : Data m Y) (σ : Signs m) :=
  Finset.univ.filter fun i => rep S i=i ∧ vote S σ i ≠ 0

def weight (S : Data m Y) (σ : Signs m) (i : Fin m) := (vote S σ i).natAbs

def label (S : Data m Y) (σ : Signs m) (i : Fin m) := decide (0 < vote S σ i)

variable {S U : Data m Y} {σ : Signs m} {i j : Fin m}

lemma rep_eq (S : Data m Y) (i : Fin m) : S (rep S i) = S i :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j => S j = S i)) ⟨i,by simp⟩)).2

lemma rep_same (e : S i = S j) : rep S i = rep S j := by
  unfold rep;congr 1;simp [e]

@[simp] lemma rep_rep (S : Data m Y) (i : Fin m) : rep S (rep S i) = rep S i :=
  rep_same (rep_eq _ _)

lemma active_spec (h : i ∈ active S σ) : rep S i=i ∧ vote S σ i ≠ 0 := (Finset.mem_filter.mp h).2

lemma active_inj (S : Data m Y) (σ : Signs m) : Set.InjOn S (active S σ) := by
  intro i hi j hj e
  exact (active_spec hi).1.symm.trans ((rep_same e).trans (active_spec hj).1)

lemma rep_congr (h : same S U) : rep S = rep U := by
  funext i
  unfold rep
  congr 1
  ext j
  simp [h.1]

lemma vote_congr (h : same S U) (σ : Signs m) : vote S σ = vote U σ := by
  funext i
  simp [vote,h.1]

lemma active_congr (h : same S U) (σ : Signs m) : active S σ = active U σ := by
  simp [active,rep_congr h,vote_congr h]


lemma rep_class (hi : rep S i=i) :
    Finset.univ.filter (fun j => rep S j = i) = Finset.univ.filter (fun j => S j = S i) := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro e
    exact (rep_eq S j).symm.trans (congrArg S e)
  exact fun e => (rep_same e).trans hi

lemma weight_pos (hi : i ∈ active S σ) : 0 < weight S σ i :=
  Int.natAbs_pos.mpr (active_spec hi).2

lemma vote_bound (S : Data m Y) (σ : Signs m) (i : Fin m) :
    weight S σ i ≤ (Finset.univ.filter (fun j => S j = S i)).card := by
  unfold weight vote
  refine (Int.natAbs_sum_le _ _).trans ?_
  simp [apply_ite Int.natAbs]

lemma total_weight (S : Data m Y) (σ : Signs m) : (∑ i ∈ active S σ, weight S σ i) ≤ m := by
  let w := fun i => (Finset.univ.filter (fun j => rep S j = i)).card
  have e : (∑ i : Fin m, w i) = m := by
    simpa [w] using Finset.sum_fiberwise Finset.univ (rep S) (fun _ => (1:ℕ))
  refine le_trans (b:=∑ i ∈ active S σ, w i) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    unfold w
    rw [rep_class (active_spec hi).1]
    exact vote_bound _ _ _
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans e.le

def score (S : Data m Y) (σ : Signs m) (f : Bool × Y → ℝ) :=
  ∑ i : Fin m, sign (σ i) * f (S i)
def bad (S : Data m Y) (σ : Signs m) (f : Bool × Y → ℝ) :=
  (active S σ).filter fun i => f (S i) ≠ sign (label S σ i)
def cost (w : Fin m → ℕ) (A : Finset (Fin m)) := ∑ i ∈ A, w i

lemma collapse (S : Data m Y) (σ : Signs m) (f : Bool × Y → ℝ) :
    score S σ f = ∑ i ∈ active S σ, (vote S σ i : ℝ) * f (S i) := by
  unfold score active
  rw [←Finset.sum_fiberwise (g:=rep S),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : rep S i=i
  · rw [rep_class he]
    have h₁ : ∑ j ∈ Finset.univ.filter (fun j => S j=S i), sign (σ j) * f (S j) =
        (vote S σ i : ℝ) * f (S i) := by
      unfold vote
      rw [Int.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
      simp [sign]
    rw [h₁]
    by_cases h : vote S σ i=0 <;> simp [he,h]
  have h₁ : Finset.univ.filter (fun j => rep S j=i) = ∅ := by
    ext j; simp; intro hh; exact he (by rw [←hh,rep_rep])
  simp [h₁,he]

lemma score_formula {f : Bool × Y → ℝ} (hf : f ∈ family Y d) :
    score S σ f = (cost (weight S σ) (active S σ) : ℝ) - 2*(cost (weight S σ) (bad S σ f) : ℝ) := by
  unfold cost bad
  rw [collapse,Finset.sum_filter,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  unfold label weight
  rcases lt_or_gt_of_ne (active_spec hi).2 with e|e
  · rw [decide_eq_false (not_lt.mpr e.le)]
    have ht : ((vote S σ i).natAbs : ℝ) = -(vote S σ i : ℝ) := by
      norm_cast; rw [←Int.cast_natCast]; exact congrArg (fun z : ℤ => (z : ℝ)) (show ((vote S σ i).natAbs : ℤ) = -(vote S σ i) from Int.ofNat_natAbs_of_nonpos e.le)
    rcases binary hf (S i) with ha|ha <;> norm_num [sign,ha,ht] <;> linarith
  rw [decide_eq_true e]
  have ht : ((vote S σ i).natAbs : ℝ) = (vote S σ i : ℝ) := by
    norm_cast; rw [←Int.cast_natCast]; exact congrArg (fun z : ℤ => (z : ℝ)) (show ((vote S σ i).natAbs : ℤ) = vote S σ i from Int.ofNat_natAbs_of_nonneg e.le)
  rcases binary hf (S i) with ha|ha <;> norm_num [sign,ha,ht] <;> linarith

def misses (S : Data m Y) (A : Finset (Fin m)) (b : Signs m) (a : Bool → Option Y) :=
  A.filter fun i => initials a (S i) ≠ b i

def best (S : Data m Y) (A : Finset (Fin m)) (b : Signs m) :=
  sInf (Set.range (fun a => (misses S A b a).card))

lemma best_le {A : Finset (Fin m)} {b : Signs m} (a : Bool → Option Y) :
    best S A b ≤ (misses S A b a).card := Nat.sInf_le (Set.mem_range_self _)

lemma best_attain (S : Data m Y) (A : Finset (Fin m)) (b : Signs m) :
    ∃ a, (misses S A b a).card = best S A b :=
  Nat.sInf_mem (Set.range_nonempty _)

lemma best_half (S : Data m Y) (A : Finset (Fin m)) (b : Signs m) :
    2 * best S A b ≤ A.card := by
  by_cases ha : A.Nonempty
  · let U := A.image fun i => (S i).2
    have hu : U.Nonempty := ha.image _
    let a : Bool → Option Y := fun _ => some (U.min' hu)
    have he : misses S A b a = A.filter (fun i => b i = true) := by
      ext i
      simp only [misses,Finset.mem_filter]
      apply and_congr_right
      intro hi
      have hx : U.min' hu ≤ (S i).2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
      cases e : b i <;> simp [a,initials,not_lt.mpr hx]
    have he' : misses S A b (fun _ => none) = A.filter (fun i => ¬ b i = true) := by
      ext i;cases e : b i <;> simp [misses,e,initials]
    have h₁ := best_le (S:=S) (A:=A) (b:=b) a
    have h₂ := best_le (S:=S) (A:=A) (b:=b) (fun _ => none)
    rw [he] at h₁;rw [he'] at h₂
    have := Finset.card_filter_add_card_filter_not (s:=A) (fun i => b i=true)
    omega
  have h := best_le (S:=S) (A:=A) (b:=b) (fun _ => none)
  rw [Finset.not_nonempty_iff_eq_empty.mp ha] at h ⊢
  simp [misses] at h ⊢
  exact h

lemma min_cost {f : Bool × Y → ℝ} (hf : f ∈ family Y d) :
    best S (active S σ) (label S σ) - d ≤ cost (weight S σ) (bad S σ f) := by
  obtain ⟨a,E,hE,_,he⟩ := hf
  let A := active S σ
  let F := A.filter fun i => S i ∈ E
  have hs : misses S A (label S σ) a ⊆ bad S σ f ∪ F := by
    intro i hi
    obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_union]
    by_cases hx : S i ∈ E
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi,hx⟩)
    left
    apply Finset.mem_filter.mpr
    refine ⟨hi,?_⟩
    rw [he _ hx]
    cases e : initials a (S i) <;> cases e' : label S σ i <;> simp [sign,e,e'] at hb ⊢ <;> norm_num
  have h₁ : F.card ≤ d := by
    have h₃ : Set.InjOn S F := (active_inj S σ).mono (Finset.filter_subset _ _)
    have h₄ : F.image S ⊆ E := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2
    rw [←Finset.card_image_of_injOn h₃]
    exact (Finset.card_le_card h₄).trans hE
  have h₂ : (bad S σ f).card ≤ cost (weight S σ) (bad S σ f) := by
    unfold cost
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => weight_pos (Finset.mem_filter.mp hi).1
  have h₃ := ((best_le (S:=S) (b:=label S σ) (A:=A) a).trans
    (Finset.card_le_card hs)).trans (Finset.card_union_le _ _)
  exact Nat.sub_le_iff_le_add.mpr (h₃.trans (Nat.add_le_add h₂ h₁))

lemma correction (S : Data m Y) (σ : Signs m) (hm : m=3*d)
    {M : Finset (Fin m)} (hM : M ⊆ active S σ) (hn : 2*M.card ≤ (active S σ).card) :
    ∃ F ⊆ M, F.card ≤ d ∧ cost (weight S σ) (M \ F) = M.card - d := by
  by_cases h : M.card ≤ d
  · exact ⟨M,Finset.Subset.refl _,h,by simp [cost,Nat.sub_eq_zero_of_le h]⟩
  let H := M.filter fun i => 1 < weight S σ i
  have hc : H.card ≤ d := by
    have h₁ : (active S σ).card + H.card ≤ m := by
      have hh : H ⊆ active S σ := (Finset.filter_subset _ _).trans hM
      have he : (active S σ).filter (fun i => i ∈ H) = H := by
        ext i; simp [and_iff_right_of_imp (fun e => hh e)]
      refine le_trans ?_ (total_weight S σ)
      rw [←he,Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_filter,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      split
      · rename_i ie
        exact (Finset.mem_filter.mp ie).2
      simp;exact weight_pos hi
    omega
  obtain ⟨F,hf,hF,hc⟩ := Finset.exists_subsuperset_card_eq
    (show H ⊆ M from Finset.filter_subset _ _) hc (by omega)
  refine ⟨F,hF,hc.le,?_⟩
  have he : cost (weight S σ) (M \ F) = (M \ F).card := by
    unfold cost
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
    exact le_antisymm (le_of_not_gt fun e => h₂ (hf (Finset.mem_filter.mpr ⟨h₁,e⟩))) (weight_pos (hM h₁))
  rw [he,Finset.card_sdiff_of_subset hF,hc]

lemma attain_cost (S : Data m Y) (σ : Signs m) (hm : m=3*d) :
    ∃ f ∈ family Y d, cost (weight S σ) (bad S σ f) = best S (active S σ) (label S σ) - d := by
  obtain ⟨a,ha⟩ := best_attain S (active S σ) (label S σ)
  let M := misses S (active S σ) (label S σ) a
  have hM : M ⊆ active S σ := Finset.filter_subset _ _
  obtain ⟨F,hF,hc,he⟩ := correction S σ hm hM
    (by unfold M;rw [ha]; exact best_half _ _ _)
  let E := F.image S
  let f := fun x => if h : x ∈ E then sign (label S σ (Classical.choose (Finset.mem_image.mp h)))
    else sign (initials a x)
  have hc' : f ∈ family Y d := by
    refine ⟨a,E,Finset.card_image_le.trans hc,?_,?_⟩
    · intro x;unfold f;split <;> exact pm _
    intro x hx; simp [f,hx]
  have hx : bad S σ f = M \ F := by
    ext i
    by_cases hi : i ∈ active S σ
    · by_cases hh : S i ∈ E
      · have hy := (Classical.choose_spec (Finset.mem_image.mp hh))
        have hje := active_inj S σ (hM (hF hy.1)) hi hy.2
        have hif : i ∈ F := hje ▸ hy.1
        simp [bad,f,hh,hje,hif]
      have hif : i ∉ F := fun e => hh (Finset.mem_image_of_mem S e)
      simp [bad,show f (S i) = sign (initials a (S i)) by simp [f,hh],hi,M,misses,hif]
      cases initials a (S i) <;> cases label S σ i <;> norm_num [sign]
    simp [bad,hi,M,misses]
  refine ⟨f,hc',?_⟩
  rw [hx,he,←ha]

def peak (S : Data m Y) (d : ℕ) (σ : Signs m) :=
  sSup ((fun f => 1/(m:ℝ) * score S σ f) '' family Y d)
lemma peak_formula (S : Data m Y) (σ : Signs m) (hm : m=3*d) :
    peak S d σ = (1/(m:ℝ)) * ((cost (weight S σ) (active S σ) : ℝ) -
      2 * (((best S (active S σ) (label S σ) - d : ℕ) : ℝ))) := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨f,hf,he⟩ := attain_cost S σ hm
    exact ⟨f,hf,by dsimp only;rw [score_formula hf,he]⟩
  rintro x ⟨f,hf,rfl⟩
  dsimp only;rw [score_formula hf]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (min_cost (S:=S) (σ:=σ) hf)) (by norm_num)
end M6
end
end
section
open MeasureTheory FoundationsML.ModelSelection Set Classical
noncomputable section
set_option autoImplicit false

namespace M6
set_option linter.all false
set_option maxHeartbeats 1200000

variable {Y : Type} [LinearOrder Y] {m d : ℕ}
variable {S U : Data m Y} {A : Finset (Fin m)} {b : Bool} {i j : Fin m}

def group (S : Data m Y) (A : Finset (Fin m)) (b : Bool) :=
  A.filter fun i => (S i).1 = b

lemma group_inj (h : Set.InjOn S A) (b : Bool) :
    Set.InjOn (fun i => (S i).2) (group S A b) := by
  intro i hi j hj e
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hb'⟩ := Finset.mem_filter.mp hj
  exact h hi hj (Prod.ext (hb.trans hb'.symm) e)

lemma group_eq (h : same S U) (A : Finset (Fin m)) (b : Bool) :
    group S A b = group U A b := by simp [group,h.2]


def toVals (S : Data m Y) (A : Finset (Fin m))
    (hin : Set.InjOn (fun i => (S i).2) A) : A ≃ ↥(A.image fun i => (S i).2) :=
  Equiv.ofBijective (fun i => ⟨(S i.val).2,Finset.mem_image_of_mem _ i.property⟩) (by
    constructor
    · intro i j e
      exact Subtype.ext (hin i.property j.property (congrArg Subtype.val e))
    intro v
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp v.property
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩)

lemma in_order (S U : Data m Y) (A : Finset (Fin m))
    (hs : Set.InjOn (fun i => (S i).2) A) (hu : Set.InjOn (fun i => (U i).2) A) :
    ∃ e : Equiv.Perm A, ∀ i j : A, (S i).2 < (S j).2 ↔ (U (e i)).2 < (U (e j)).2 := by
  let o := ((A.image fun i => (S i).2).orderIsoOfFin (Finset.card_image_of_injOn hs)).symm.trans
    ((A.image fun i => (U i).2).orderIsoOfFin (Finset.card_image_of_injOn hu))
  let a := toVals S A hs
  let b := toVals U A hu
  let e := (a.trans o.toEquiv).trans b.symm
  refine ⟨e,fun i j => ?_⟩
  change a i < a j ↔ b (e i) < b (e j)
  have he (k : A) : b (e k) = o (a k) := b.apply_symm_apply _
  rw [he,he,o.lt_iff_lt]

structure Matches (S U : Data m Y) (A : Finset (Fin m)) (π : Equiv.Perm (Fin m)) : Prop where
  stay : ∀ i, i ∈ A ↔ π i ∈ A
  color : ∀ i ∈ A, (S i).1 = (U (π i)).1
  ord : ∀ i ∈ A, ∀ j ∈ A, (S i).1 = (S j).1 →
    ((S i).2 < (S j).2 ↔ (U (π i)).2 < (U (π j)).2)

lemma matching (he : same S U) (hs : Set.InjOn S A) (hu : Set.InjOn U A) :
    ∃ π : Equiv.Perm (Fin m), Matches S U A π := by
  have hj (b : Bool) : Set.InjOn (fun i => (U i).2) (group S A b) := by
    rw [group_eq he];exact group_inj hu b
  choose π hπ using fun b => in_order S U (group S A b) (group_inj hs b) (hj b)
  have hg (i : Fin m) (hi : i ∈ A) : i ∈ group S A (S i).1 := Finset.mem_filter.mpr ⟨hi,rfl⟩
  let g := fun i => if h : i ∈ A then (π (S i).1 ⟨i,hg i h⟩).val else i
  have eq (i : Fin m) (b : Bool) (hi : i ∈ group S A b) : g i = π b ⟨i,hi⟩ := by
    obtain ⟨hi',hb⟩ := Finset.mem_filter.mp hi
    subst b
    simp [g,hi']
  have act (i : Fin m) (hi : i ∈ A) : g i ∈ A ∧ (S (g i)).1 = (S i).1 := by
    rw [eq i _ (hg i hi)]
    exact Finset.mem_filter.mp (π _ ⟨i,hg i hi⟩).property
  have memg (i : Fin m) : i ∈ A ↔ g i ∈ A := by
    by_cases hi : i ∈ A
    · exact iff_of_true hi (act i hi).1
    simp [g,hi]
  have inj : Function.Injective g := by
    intro i j e
    by_cases hi : i ∈ A
    · have hj := (memg j).mpr (e ▸ (memg i).mp hi)
      have eqc := (act i hi).2.symm.trans ((congrArg (fun k => (S k).1) e).trans (act j hj).2)
      have hgj : j ∈ group S A (S i).1 := Finset.mem_filter.mpr ⟨hj,eqc.symm⟩
      rw [eq i _ (hg i hi),eq j _ hgj] at e
      exact congrArg Subtype.val ((π _).injective (Subtype.ext e))
    have hj' : j ∉ A := fun hj => hi ((memg i).mpr (e.symm ▸ (memg j).mp hj))
    simpa [g,hi,hj'] using e
  let e := Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨e,memg,fun i hi => ((act i hi).2.symm.trans (he.2 _)),?_⟩
  intro i hi j hj hc
  change _ ↔ (U (g i)).2 < (U (g j)).2
  have hgj : j ∈ group S A (S i).1 := Finset.mem_filter.mpr ⟨hj,hc.symm⟩
  rw [eq i _ (hg i hi),eq j _ hgj]
  exact hπ (S i).1 ⟨_,hg i hi⟩ ⟨_,hgj⟩

variable {π : Equiv.Perm (Fin m)}
lemma Matches.symm (h : Matches S U A π) : Matches U S A π.symm := by
  constructor
  · intro i;simpa using (h.stay (π.symm i)).symm
  · intro i hi
    simpa using (h.color _ ((h.stay (π.symm i)).mpr (by simpa))).symm
  intro i hi j hj hc
  have h₁ := (h.stay (π.symm i)).mpr (by simpa)
  have h₂ := (h.stay (π.symm j)).mpr (by simpa)
  have he : (S (π.symm i)).1=(S (π.symm j)).1 := by rw [h.color _ h₁,h.color _ h₂];simpa
  simpa using (h.ord _ h₁ _ h₂ he).symm

lemma initial_strict {a : Bool → Option Y} {x y : Bool × Y} (he : x.1=y.1)
    (hx : initials a x=true) (hy : initials a y=false) : x.2<y.2 := by
  unfold initials at hx hy
  rw [he] at hx
  cases h : a y.1 with
  | none => simp [h] at hy
  | some u =>
    simp [h] at hx hy
    exact hx.trans_le hy

lemma Matches.transfer (h : Matches S U A π) (a : Bool → Option Y) :
    ∃ b : Bool → Option Y, ∀ i ∈ A, initials b (U (π i)) = initials a (S i) := by
  have choose (c : Bool) : ∃ u : Option Y, ∀ i ∈ A, (S i).1 = c →
      initials (fun _ => u) (U (π i)) = initials a (S i) := by
    let N := A.filter fun i => (S i).1 = c ∧ initials a (S i) = false
    let B := N.image fun i => (U (π i)).2
    by_cases hb : B.Nonempty
    · let y := B.min' hb
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (B.min'_mem hb)
      obtain ⟨hj,hy,hx⟩ := Finset.mem_filter.mp hj
      refine ⟨some y,fun i hi hc => ?_⟩
      cases e : initials a (S i) with
      | false =>
        have hn : (U (π i)).2 ∈ B := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hc,e⟩ : i ∈ N)
        have hh : y ≤ (U (π i)).2 := Finset.min'_le B _ hn
        simp [initials,not_lt.mpr hh]
      | true =>
        have hh : (U (π i)).2 < y := by
          rw [show y=(U (π j)).2 from he.symm]
          exact (h.ord i hi j hj (hc.trans hy.symm)).mp (initial_strict (hc.trans hy.symm) e hx)
        simp [initials,hh]
    refine ⟨none,fun i hi hc => ?_⟩
    cases e : initials a (S i) with
    | false => exact (hb ((show N.Nonempty from ⟨i,Finset.mem_filter.mpr ⟨hi,hc,e⟩⟩).image _)).elim
    | true => rfl
  choose b hb using choose
  refine ⟨b,fun i hi => ?_⟩
  have hh := hb (S i).1 i hi rfl
  unfold initials at *
  rw [←h.color i hi]
  exact hh

lemma Matches.best_le' (h : Matches S U A π) {s t : Signs m} (e : ∀ i ∈ A, t (π i)=s i) :
    best U A t ≤ best S A s := by
  obtain ⟨a,ha⟩ := best_attain S A s
  obtain ⟨b,hb⟩ := h.transfer a
  have h₁ (i : Fin m) : i ∈ misses S A s a ↔ π i ∈ misses U A t b := by
    simp only [misses,Finset.mem_filter,←h.stay i]
    exact and_congr_right fun hi => by rw [hb i hi,e i hi]
  have h₂ : (misses S A s a).card = (misses U A t b).card := by
    apply Finset.card_nbij' π π.symm
    · exact fun i hi => (h₁ i).mp hi
    · exact fun i hi => (h₁ _).mpr (by simpa)
    all_goals intro i _; simp
  rw [←ha,h₂]
  exact best_le _

lemma Matches.best_eq (h : Matches S U A π) {s t : Signs m} (e : ∀ i ∈ A, t (π i)=s i) :
    best U A t = best S A s := by
  exact le_antisymm (h.best_le' e) (h.symm.best_le' fun i hi => by simpa using (e (π.symm i) ((h.symm.stay i).mp hi)).symm)

def flip (S : Data m Y) (u σ : Signs m) : Signs m :=
  fun i => xor (σ i) (u (rep S i))

lemma vote_flip (S : Data m Y) (u σ : Signs m) (i : Fin m) :
    vote S (flip S u σ) i = if u (rep S i) then -vote S σ i else vote S σ i := by
  unfold vote flip
  cases h : u (rep S i)
  · simp only [Bool.false_eq_true,↓reduceIte]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rep_same (Finset.mem_filter.mp hj).2,h]
    simp
  simp only [↓reduceIte,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [rep_same (Finset.mem_filter.mp hj).2,h]
  cases σ j <;> norm_num

lemma weight_flip (S : Data m Y) (u σ : Signs m) :
    weight S (flip S u σ) = weight S σ := by
  funext i
  unfold weight;rw [vote_flip];split <;> simp

lemma active_flip (S : Data m Y) (u σ : Signs m) : active S (flip S u σ) = active S σ := by
  ext i
  simp only [active,Finset.mem_filter,vote_flip]
  split <;> simp

lemma label_flip (S : Data m Y) (u σ : Signs m) (hi : i ∈ active S σ) :
    label S (flip S u σ) i = xor (label S σ i) (u i) := by
  have he := active_spec hi
  unfold label
  rw [vote_flip,he.1]
  cases u i
  · simp
  rcases lt_or_gt_of_ne he.2 with e|e
  · simp [e,not_lt.mpr e.le]
  simp [e,not_lt.mpr e.le]

def tweak (π : Equiv.Perm (Fin m)) (b c u : Signs m) : Signs m :=
  fun i => xor (c i) (xor (b (π.symm i)) (u (π.symm i)))

lemma tweak_invol (π : Equiv.Perm (Fin m)) (b c u : Signs m) :
    tweak π.symm c b (tweak π b c u) = u := by
  funext i
  simp only [tweak,Equiv.symm_symm,Equiv.symm_apply_apply]
  cases b i <;> cases c (π i) <;> cases u i <;> rfl

def reindex (π : Equiv.Perm (Fin m)) (b c : Signs m) : Equiv.Perm (Signs m) :=
  ⟨tweak π b c,tweak π.symm c b,tweak_invol _ _ _,tweak_invol π.symm c b⟩

lemma peak_flip (he : same S U) (σ u : Signs m) (hm : m=3*d)
    (h : Matches S U (active S σ) π) :
    peak S d (flip S u σ) =
      peak U d (flip U (reindex π (label S σ) (label U σ) u) σ) := by
  let v := reindex π (label S σ) (label U σ) u
  have hb : ∀ i ∈ active S σ,
      label U (flip U v σ) (π i) = label S (flip S u σ) i := by
    intro i hi
    have hj : π i ∈ active U σ := by rw [←active_congr he]; exact (h.stay _).mp hi
    rw [label_flip U _ _ hj,label_flip S _ _ hi]
    simp only [v,reindex,Equiv.coe_fn_mk,tweak,Equiv.symm_apply_apply]
    cases label U σ (π i) <;> cases label S σ i <;> cases u i <;> rfl
  have hk := h.best_eq hb
  rw [peak_formula S _ hm,peak_formula U _ hm,active_flip,active_flip,weight_flip,weight_flip,
    ←active_congr he,hk]
  have hw : weight S σ=weight U σ := by funext i;simp only [weight,vote_congr he]
  rw [hw]

lemma double (S : Data m Y) (d : ℕ) :
    ∑ σ : Signs m, ∑ u : Signs m, peak S d (flip S u σ) =
      (Fintype.card (Signs m) : ℝ) * ∑ σ : Signs m, peak S d σ := by
  rw [Finset.sum_comm]
  have h (u : Signs m) : ∑ σ : Signs m, peak S d (flip S u σ) =
      ∑ σ : Signs m, peak S d σ := by
    have hi : Function.Involutive (flip S u) := by
      intro σ; funext i; simp only [flip]
      cases σ i <;> cases u (rep S i) <;> rfl
    exact Equiv.sum_comp (hi.toPerm) (peak S d)
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma invariant (he : same S U) (hm : m=3*d) :
    EmpiricalRademacherComplexity (family Y d) S =
      EmpiricalRademacherComplexity (family Y d) U := by
  change (1 / (2:ℝ)^m) * ∑ σ : Signs m, peak S d σ =
    (1 / (2:ℝ)^m) * ∑ σ : Signs m, peak U d σ
  congr 1
  apply mul_left_cancel₀ (show (Fintype.card (Signs m):ℝ) ≠ 0 by positivity)
  rw [←double,←double]
  apply Finset.sum_congr rfl
  intro σ _
  obtain ⟨π,hπ⟩ := matching he (active_inj S σ) (by rw [active_congr he];exact active_inj _ _)
  exact Fintype.sum_equiv (reindex π (label S σ) (label U σ)) _ _ (fun u => peak_flip he σ u hm hπ)


def tags (e : Y → ℝ) (S : Data m Y) :
    (Fin m → Bool) × (Fin m → Fin m → Bool) :=
  (fun i => (S i).1,fun i j => if e (S i).2 = e (S j).2 then true else false)

lemma tags_meas [MeasurableSpace Y] {e : Y → ℝ} (he : Measurable e) :
    Measurable (tags (m:=m) e) := by
  unfold tags
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).fst)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_eq_fun (he.comp (measurable_pi_apply i).snd) (he.comp (measurable_pi_apply j).snd)

lemma tags_eq {e : Y → ℝ} (he : Function.Injective e) (h : tags e S = tags e U) : same S U := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hx (i) : (S i).1 = (U i).1 := congrFun h₁ i
  refine ⟨fun i j => ?_,hx⟩
  have hy : (S i).2 = (S j).2 ↔ (U i).2 = (U j).2 := by
    have hh := congrFun (congrFun h₂ i) j
    simpa [he.eq_iff] using hh
  rw [Prod.ext_iff,Prod.ext_iff,hx i,hx j,hy]

theorem measurable_emp [MeasurableSpace Y] (e : Y → ℝ) (he : Measurable e)
    (hi : Function.Injective e) (hm : m = 3*d) :
    Measurable (fun S : Fin m → Bool × Y => EmpiricalRademacherComplexity (family Y d) S) := by
  let f : Data m Y → ℝ := fun S => EmpiricalRademacherComplexity (family Y d) S
  let g := fun t => if h : t ∈ Set.range (tags (m:=m) e) then f (Classical.choose h) else 0
  have hh : f = g ∘ tags e := by
    funext S
    have h : tags e S ∈ Set.range (tags e) := Set.mem_range_self _
    simp only [g,Function.comp_apply,dif_pos h]
    exact invariant (tags_eq hi (Classical.choose_spec h).symm) hm
  change Measurable f
  rw [hh]
  exact (measurable_of_countable g).comp (tags_meas he)

end M6
end
end
section

open MeasureTheory FoundationsML.ModelSelection Set Classical
noncomputable section
namespace M6
set_option maxHeartbeats 1400000
namespace SampleBound
variable {Y : Type} [LinearOrder Y] {m d : ℕ}

def val (a : Option Y) (y : Y) : Bool :=
  match a with
  | none => true
  | some u => decide (y < u)

def cuts (S : Fin m → Bool × Y) : Finset (Option Y) :=
  insert none (Finset.univ.image fun i => some (S i).2)

theorem represent (S : Fin m → Bool × Y) (a : Option Y) :
    ∃ b ∈ cuts S, ∀ i, val a (S i).2 = val b (S i).2 := by
  cases a with
  | none => exact ⟨none,by simp [cuts],fun _ => rfl⟩
  | some y =>
    let D := (Finset.univ.image fun i => (S i).2).filter (fun u => y ≤ u)
    have hmem (i : Fin m) (hi : y ≤ (S i).2) : (S i).2 ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
    by_cases h : D.Nonempty
    · have hu := Finset.mem_filter.mp (D.min'_mem h)
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hu.1
      refine ⟨some (D.min' h),Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,Finset.mem_univ _,congrArg some hi⟩),?_⟩
      intro j
      by_cases hj : (S j).2 < y
      · simp [val,hj,hj.trans_le hu.2]
      · have hb := D.min'_le _ (hmem j (not_lt.mp hj))
        simp [val,hj,not_lt.mpr hb]
    · refine ⟨none,by simp [cuts],fun i => ?_⟩
      have hi : (S i).2 < y := lt_of_not_ge fun e => h ⟨_,hmem i e⟩
      simp [val,hi]

def rules (S : Fin m → Bool × Y) : Finset (Bool × Y → ℝ) :=
  ((cuts S) ×ˢ (cuts S)).image fun p x => sign (val (if x.1 then p.1 else p.2) x.2)

theorem rules_pm (S : Fin m → Bool × Y) (g : Bool × Y → ℝ) (hg : g ∈ rules S) (x : Bool × Y) :
    g x = 1 ∨ g x = -1 := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hg
  exact pm _

theorem rules_represent (S : Fin m → Bool × Y) (a : Bool → Option Y) :
    ∃ g ∈ rules S, ∀ i, sign (initials a (S i)) = g (S i) := by
  obtain ⟨b,hb,eb⟩ := represent S (a true)
  obtain ⟨c,hc,ec⟩ := represent S (a false)
  refine ⟨_,Finset.mem_image.mpr ⟨(b,c),Finset.mem_product.mpr ⟨hb,hc⟩,rfl⟩,?_⟩
  intro i
  change sign (val (a (S i).1) (S i).2) = sign (val (if (S i).1 then b else c) (S i).2)
  cases (S i).1
  · exact congrArg sign (ec i)
  · exact congrArg sign (eb i)

theorem rules_nonempty (S : Fin m → Bool × Y) : (↑(rules S) : Set (Bool × Y → ℝ)).Nonempty := by
  obtain ⟨g,hg,_⟩ := rules_represent S (fun _ => none)
  exact ⟨g,hg⟩

theorem rules_bound (hm : 0 < m) (S : Fin m → Bool × Y) :
    EmpiricalRademacherComplexity (↑(rules S) : Set (Bool × Y → ℝ)) S ≤
      Real.sqrt (2*Real.log (((m:ℝ)+1)^2)/m) := by
  let P := (rules S).image (fun g i => g (S i))
  have hp : P.Nonempty := by
    obtain ⟨g,hg⟩ := rules_nonempty S
    exact ⟨_,Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩
  have hc : (cuts S).card ≤ m+1 := by
    apply le_trans (Finset.card_insert_le _ _)
    exact Nat.add_le_add_right (le_trans Finset.card_image_le (by simp)) _
  have hn : P.card ≤ (m+1)^2 := by
    refine Finset.card_image_le.trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul hc hc
  have h := FoundationsML.MultiClass.binary_class_rademacher_le_sqrt_log_patterns hm _
    (rules_nonempty S) S P (fun g hg => Finset.mem_image.mpr ⟨_,hg,rfl⟩)
    (by
      intro v hv i
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
      exact rules_pm S _ hg _)
  refine le_trans h (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by norm_num)) (by positivity)))
  · exact_mod_cast Finset.card_pos.mpr hp
  · exact_mod_cast hn

def score (S : Fin m → Bool × Y) (σ : Fin m → Bool) (f : Bool × Y → ℝ) :=
  (1/(m:ℝ)) * ∑ i, sign (σ i) * f (S i)

theorem score_bound (S : Fin m → Bool × Y) (hS : Function.Injective S)
    (σ : Fin m → Bool) :
    sSup (score S σ '' family Y d) ≤ 2*(d:ℝ)/m + sSup (score S σ '' (↑(rules S) : Set (Bool × Y → ℝ))) := by
  refine csSup_le ((M6.nonempty Y d).image _) ?_
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨a,E,hE,hpm,he⟩ := hf
  obtain ⟨g,hg,eg⟩ := rules_represent S a
  have hs : score S σ g ≤ sSup (score S σ '' (↑(rules S) : Set (Bool × Y → ℝ))) :=
    le_csSup (((rules S).finite_toSet.image _).bddAbove) ⟨_,hg,rfl⟩
  refine le_trans ?_ (add_le_add_right hs _)
  have hsum : (∑ i, sign (σ i)*f (S i)) ≤ 2*(d:ℝ) + ∑ i, sign (σ i)*g (S i) := by
    have hcard : (Finset.univ.filter fun i => S i ∈ E).card ≤ d := by
      refine le_trans (Finset.card_le_card_of_injOn S ?_ hS.injOn) hE
      exact fun i hi => (Finset.mem_filter.mp hi).2
    calc
      _ ≤ ∑ i, ((if S i ∈ E then (2:ℝ) else 0) + sign (σ i)*g (S i)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : S i ∈ E
        · rw [if_pos hi]
          rcases pm (σ i) with h|h <;> rcases hpm (S i) with h'|h' <;>
            rcases rules_pm S g hg (S i) with h''|h'' <;> norm_num [h,h',h'']
        · rw [if_neg hi,zero_add,he _ hi,eg i]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)) _
  have hp : 0 ≤ 1/(m:ℝ) := by positivity
  unfold score
  refine le_trans (mul_le_mul_of_nonneg_left hsum hp) ?_
  rw [mul_add,one_div,div_eq_mul_inv,mul_comm (2*(d:ℝ))]

end SampleBound
theorem empirical_bound {Y : Type} [LinearOrder Y] {d m : ℕ} (hm : 0 < m) (S : Fin m → Bool × Y)
    (hS : Function.Injective S) : EmpiricalRademacherComplexity (family Y d) S ≤
    2*(d:ℝ)/m + Real.sqrt (2*Real.log (((m:ℝ)+1)^2)/m) := by
  let c := 2*(d:ℝ)/m
  refine le_trans ?_ (add_le_add_right (SampleBound.rules_bound hm S) c)
  change (1/(2:ℝ)^m) * ∑ σ, sSup (SampleBound.score S σ '' family Y d) ≤
    c + (1/(2:ℝ)^m) * ∑ σ, sSup (SampleBound.score S σ '' (↑(SampleBound.rules S) : Set (Bool × Y → ℝ)))
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ =>
    SampleBound.score_bound (d:=d) S hS σ)) (by positivity)) ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,mul_add]
  push_cast
  have h : 1/(2:ℝ)^m * (2^m * c) = c := by field_simp
  exact le_of_eq (congrArg (fun x => x + _) h)

end M6
end
end
section
open MeasureTheory FoundationsML.ModelSelection Set Classical
noncomputable section
namespace M6
set_option maxHeartbeats 1200000
/- The minimal-cardinality construction through P_Iio is adapted from kmehltretter82,
   Prove2Me submission cb68b40a-ae87-453e-9afe-20f37b278029 for
   FoundationsML.RademacherVC.rademacher_generalization_bound_v2. -/
open Cardinal Set

/-- A subset of `[0,1]` of positive outer measure whose every subset of smaller cardinality is
Lebesgue-null (take one of least cardinality). -/
theorem exists_minA : ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧
    ∀ B ⊆ A, #B < #A → volume B = 0 := by
  let Q : Set Cardinal.{0} := {κ | ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧ #A = κ}
  have hQ : Q.Nonempty := ⟨_, Icc 0 1, subset_rfl, by simp, rfl⟩
  obtain ⟨κ, ⟨A, hA1, hA2, rfl⟩, hmin⟩ := wellFounded_lt.has_min Q hQ
  refine ⟨A, hA1, hA2, fun B hB hlt => ?_⟩
  by_contra h
  exact hmin _ ⟨B, hB.trans hA1, h, rfl⟩ hlt

noncomputable def A : Set ℝ := Classical.choose exists_minA

theorem A_sub : A ⊆ Icc 0 1 := (Classical.choose_spec exists_minA).1
theorem A_pos : volume A ≠ 0 := (Classical.choose_spec exists_minA).2.1
theorem A_min : ∀ B ⊆ A, #B < #A → volume B = 0 := (Classical.choose_spec exists_minA).2.2

theorem A_fin : volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono A_sub)

theorem A_inf : ℵ₀ ≤ #A := by
  rw [Cardinal.aleph0_le_mk_iff, Set.infinite_coe_iff]
  intro hfin
  exact A_pos (hfin.measure_zero volume)

/-- The sample space: the initial well-order of cardinality `#A`. -/
abbrev X : Type := (#A).ord.ToType

theorem mk_X : #X = #A := Cardinal.mk_ord_toType _

noncomputable def e0 : X ≃ A := Classical.choice (Cardinal.eq.1 mk_X)

noncomputable def e (x : X) : ℝ := (e0 x : ℝ)

theorem e_inj : Function.Injective e := fun _ _ h => e0.injective (Subtype.ext h)

theorem e_range : range e = A := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact (e0 x).2
  · intro hr
    exact ⟨e0.symm ⟨r, hr⟩, by simp [e]⟩

theorem mk_Iio_lt' (z : X) : #(Iio z) < #A := by
  simpa using Cardinal.mk_Iio_lt (α := (#A).ord.ToType) z (by simp)

/-- The outer measure pulled back from Lebesgue outer measure along `e`. -/
noncomputable def ν : OuterMeasure X := OuterMeasure.comap e (volume : Measure ℝ).toOuterMeasure

theorem ν_apply (s : Set X) : ν s = volume (e '' s) := by
  simp [ν, OuterMeasure.comap_apply]

noncomputable instance instMS : MeasurableSpace X := ν.caratheodory

theorem meas_of_null {s : Set X} (hs : ν s = 0) : MeasurableSet s := by
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  have h1 : ν (t ∩ s) = 0 := le_antisymm (hs ▸ measure_mono inter_subset_right) bot_le
  rw [h1, zero_add]
  exact measure_mono sdiff_subset

theorem meas_preimage {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (e ⁻¹' B) := by
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  rw [ν_apply, ν_apply, ν_apply, Set.image_inter_preimage, Set.image_sdiff_preimage,
    measure_inter_add_sdiff _ hB]

theorem e_meas : Measurable e := fun _ hB => meas_preimage hB

theorem ν_Iio (z : X) : ν (Iio z) = 0 := by
  rw [ν_apply]
  apply A_min
  · rintro r ⟨x, _, rfl⟩; exact (e0 x).2
  · exact (Cardinal.mk_image_le).trans_lt (mk_Iio_lt' z)

theorem meas_Iio (z : X) : MeasurableSet (Iio z) := meas_of_null (ν_Iio z)

theorem exists_gt (z : X) : ∃ a : X, z < a := by
  by_contra h
  push Not at h
  have hsub : (univ : Set X) ⊆ insert z (Iio z) := by
    intro x _
    rcases (h x).lt_or_eq with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  have h1 : #(univ : Set X) ≤ #(Iio z) + 1 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_insert_le)
  have h2 : #(Iio z) + 1 < #A :=
    Cardinal.add_lt_of_lt A_inf (mk_Iio_lt' z) (Cardinal.one_lt_aleph0.trans_le A_inf)
  rw [Cardinal.mk_univ, mk_X] at h1
  exact lt_irrefl _ (h1.trans_lt h2)

noncomputable def P0 : Measure X := ν.toMeasure le_rfl

theorem P0_univ : P0 univ = volume A := by
  rw [P0, toMeasure_apply _ _ MeasurableSet.univ, ν_apply, image_univ, e_range]

theorem P0_Iio (z : X) : P0 (Iio z) = 0 := by
  rw [P0, toMeasure_apply _ _ (meas_Iio z), ν_Iio]

noncomputable def P : Measure X := (volume A)⁻¹ • P0

instance P_prob : IsProbabilityMeasure P := by
  constructor
  rw [P, Measure.smul_apply, P0_univ, smul_eq_mul, ENNReal.inv_mul_cancel A_pos A_fin]

theorem P_Iio (z : X) : P (Iio z) = 0 := by
  rw [P, Measure.smul_apply, P0_Iio, smul_zero]

instance X_single : MeasurableSingletonClass X where
  measurableSet_singleton x := by
    obtain ⟨y,hy⟩ := exists_gt x
    exact meas_of_null (measure_mono_null (singleton_subset_iff.mpr hy) (ν_Iio y))

abbrev Z := Bool × X

def cmp (x : Z) := sign x.1
def tgt (_ : Z) : ℝ := 1
theorem cmp_meas : Measurable cmp :=
  (measurable_of_countable sign).comp measurable_fst
theorem tgt_meas : Measurable tgt := measurable_const

def colors : Measure Bool :=
  ENNReal.ofReal (9/10) • Measure.dirac false + ENNReal.ofReal (1/10) • Measure.dirac true

instance colors_prob : IsProbabilityMeasure colors := by
  constructor
  simp only [colors,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def D : Measure Z := colors.prod P
instance D_prob : IsProbabilityMeasure D := by unfold D; infer_instance

theorem D_null (a : X) : D {x : Z | x.2 < a} = 0 := by
  have h : {x : Z | x.2 < a} = (Set.univ : Set Bool) ×ˢ Iio a := by ext; simp
  rw [h,D,Measure.prod_prod,P_Iio,mul_zero]

theorem cmp_risk : GeneralizationError D tgt cmp = 9/10 := by
  have h : {x : Z | cmp x ≠ tgt x} = ({false} : Set Bool) ×ˢ (univ : Set X) := by
    ext ⟨b,x⟩
    cases b <;> norm_num [cmp,tgt,sign]
  rw [GeneralizationError,h,D,Measure.prod_prod,measure_univ,mul_one]
  norm_num [colors,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]

theorem diag_zero : D.prod D {p : Z × Z | e p.1.2 = e p.2.2} = 0 := by
  have h : MeasurableSet {p : Z × Z | e p.1.2 = e p.2.2} :=
    measurableSet_eq_fun (e_meas.comp (measurable_snd.comp measurable_fst))
      (e_meas.comp (measurable_snd.comp measurable_snd))
  rw [Measure.prod_apply h]
  trans ∫⁻ _x : Z, (0 : ENNReal) ∂D
  swap
  · simp
  apply lintegral_congr_ae
  filter_upwards with x
  obtain ⟨y,hy⟩ := exists_gt x.2
  apply measure_mono_null _ (D_null y)
  intro z hz
  change e x.2 = e z.2 at hz
  change z.2 < y
  rw [←e_inj hz]
  exact hy

open ProbabilityTheory in
theorem inj_ae (m : ℕ) : ∀ᵐ S ∂Measure.pi (fun _ : Fin m => D), Function.Injective S := by
  let μ := fun _ : Fin m => D
  have hpair (i j : Fin m) (hij : i ≠ j) :
      ∀ᵐ S ∂Measure.pi μ, S i ≠ S j := by
    have hind := (iIndepFun_pi (μ:=μ) (X:=fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
    have hmap : (Measure.pi μ).map (fun S => (S i,S j)) = D.prod D := by
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable]
      exact congrArg₂ Measure.prod (measurePreserving_eval μ i).map_eq
        (measurePreserving_eval μ j).map_eq
    have hnull := diag_zero
    rw [←hmap] at hnull
    have hd : ∀ᵐ p ∂(Measure.pi μ).map (fun S => (S i,S j)), e p.1.2 ≠ e p.2.2 := by
      rw [ae_iff];simpa only [ne_eq,not_not] using hnull
    filter_upwards [ae_of_ae_map (by fun_prop) hd] with S hS
    exact fun eq => hS (congrArg (fun z : Z => e z.2) eq)
  have he (i j : Fin m) : ∀ᵐ S ∂Measure.pi μ, S i = S j → i = j := by
    by_cases heq : i = j
    · exact Filter.Eventually.of_forall fun _ _ => heq
    filter_upwards [hpair _ _ heq] with S hS
    exact fun eq => False.elim (hS eq)
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))

end M6
end
end
section
open MeasureTheory FoundationsML.ModelSelection Set Classical
noncomputable section
namespace M6
set_option maxHeartbeats 1200000

theorem cmp_mem (d : ℕ) : cmp ∈ family X d := by
  have hx : Nonempty X := nonempty_of_isProbabilityMeasure P
  obtain ⟨b,_,hb⟩ := wellFounded_lt.has_min (univ : Set X) (univ_nonempty)
  let a : Bool → Option X := fun i => if i then none else some b
  have h : cmp = fun x : Z => sign (initials a x) := by
    funext ⟨i,x⟩
    cases i <;> simp [cmp,initials,a,hb x (mem_univ _)]
  rw [h]
  exact M6.mem _ _

theorem initials_meas (a : Bool → Option X) :
    Measurable (fun x : Z => sign (initials a x)) := by
  let g : Option X → X → ℝ := fun o x => match o with
    | none => 1
    | some u => if x < u then 1 else -1
  have hg (o : Option X) : Measurable (g o) := by
    cases o with
    | none => exact measurable_const
    | some u => exact Measurable.ite (meas_Iio u) measurable_const measurable_const
  have h : (fun x : Z => sign (initials a x)) =
      fun x : Z => if x.1 then g (a true) x.2 else g (a false) x.2 := by
    funext ⟨i,x⟩
    cases i
    · cases h : a false <;> simp [sign,initials,h,g]
    · cases h : a true <;> simp [sign,initials,h,g]
  rw [h]
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((hg _).comp measurable_snd) ((hg _).comp measurable_snd)

theorem family_meas {d : ℕ} {f : Z → ℝ} (hf : f ∈ family X d) : Measurable f := by
  obtain ⟨a,E,_,_,he⟩ := hf
  intro B hB
  let g := fun x : Z => sign (initials a x)
  have h : f ⁻¹' B = (g ⁻¹' B \ (E : Set Z)) ∪ (f ⁻¹' B ∩ (E : Set Z)) := by
    ext x
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx,he x hx,g]
  rw [h]
  exact ((initials_meas a hB).diff E.measurableSet).union
    ((E.finite_toSet.subset inter_subset_right).measurableSet)

theorem fit {m : ℕ} (S : Fin m → Z) (d : ℕ) :
    ∃ f ∈ family X d, f ≠ cmp ∧ EmpiricalError S tgt f = 0 ∧ GeneralizationError D tgt f = 1 := by
  have hx : Nonempty X := nonempty_of_isProbabilityMeasure P
  obtain ⟨b,hb⟩ := (finite_range (fun i => (S i).2)).bddAbove
  obtain ⟨u,hu⟩ := exists_gt b
  let a := fun _ : Bool => some u
  let f := fun x : Z => sign (initials a x)
  refine ⟨f,M6.mem _ _,?_,?_,?_⟩
  · intro h
    have hh := congrFun h (true,u)
    norm_num [f,cmp,sign,initials,a] at hh
  · have h (i : Fin m) : f (S i) = tgt (S i) := by
      have hi : (S i).2 < u := lt_of_le_of_lt (hb (mem_range_self i)) hu
      simp [f,tgt,sign,initials,a,hi]
    simp [EmpiricalError,h]
  · have h : {x | f x ≠ tgt x} = {x : Z | x.2 < u}ᶜ := by
      ext x
      by_cases hx : x.2 < u <;> norm_num [f,tgt,sign,initials,a,hx]
      exact not_lt.mp hx
    rw [GeneralizationError,h,measure_compl (show MeasurableSet {x : Z | x.2 < u} from measurable_snd (meas_Iio u)) (measure_ne_top _ _),
      D_null,measure_univ,tsub_zero,ENNReal.toReal_one]

namespace Frequency
variable {m : ℕ}
def loss (z : Z) : ℝ := if cmp z ≠ tgt z then 1 else 0
theorem loss_set : MeasurableSet {z | cmp z ≠ tgt z} :=
  (measurableSet_eq_fun cmp_meas tgt_meas).compl

theorem loss_meas : Measurable loss :=
  Measurable.ite loss_set measurable_const measurable_const

theorem loss_mean : (∫ z, loss z ∂D) = 9/10 := by
  have eq : loss = {z | cmp z ≠ tgt z}.indicator (fun _ => (1:ℝ)) := by
    funext z
    simp [loss,Set.indicator]
  rw [eq,integral_indicator_const (1:ℝ) loss_set,smul_eq_mul,mul_one]
  exact cmp_risk

def freq (S : Fin m → Z) := (∑ i, loss (S i)) / (m:ℝ)
theorem freq_eq (S : Fin m → Z) : freq S = EmpiricalError S tgt cmp := by
  simp only [freq,loss,Finset.sum_boole,EmpiricalError]

theorem freq_meas (m : ℕ) : Measurable (freq (m:=m)) := by
  unfold freq
  exact (Finset.measurable_sum _ (fun i _ => loss_meas.comp (measurable_pi_apply i))).div_const _

theorem freq_le (S : Fin m → Z) (hm : 0 < m) : freq S ≤ 1 := by
  rw [freq_eq,EmpiricalError,div_le_one (by positivity : 0 < (m:ℝ))]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

abbrev law (m : ℕ) := Measure.pi (fun _ : Fin m => D)
theorem loss_int : Integrable loss D := by
  refine Integrable.of_bound loss_meas.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun z => by unfold loss;split <;> simp

theorem loss_eval (i : Fin m) : Integrable (fun S => loss (S i)) (law m) :=
  integrable_comp_eval (μ:=fun _ : Fin m => D) (i:=i) loss_int

theorem freq_int (m : ℕ) : Integrable (freq (m:=m)) (law m) :=
  (integrable_finsetSum _ (fun i _ => loss_eval i)).div_const _

theorem freq_mean (hm : 0 < m) : (∫ S, freq S ∂law m) = 9/10 := by
  unfold freq
  rw [integral_div,integral_finsetSum _ (fun i _ => loss_eval i)]
  have hl (i : Fin m) : (∫ S, loss (S i) ∂law m) = 9/10 :=
    (integral_comp_eval (μ:=fun _ : Fin m => D) (i:=i) loss_meas.aestronglyMeasurable).trans loss_mean
  simp only [hl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end Frequency
open Frequency in
theorem rare {m : ℕ} (hm : 0 < m) :
    ((Measure.pi (fun _ : Fin m => D)) {S | EmpiricalError S tgt cmp ≤ 4/5}).toReal ≤ 1/2 := by
  let B := {S : Fin m → Z | freq S ≤ 4/5}
  have hb : MeasurableSet B := measurableSet_le (freq_meas m) measurable_const
  have h (S : Fin m → Z) : B.indicator (fun _ => (1:ℝ)) S ≤ 5*(1-freq S) := by
    by_cases hS : S ∈ B
    · rw [indicator_of_mem hS]
      change freq S ≤ 4/5 at hS
      linarith
    · rw [indicator_of_notMem hS]
      linarith [freq_le S hm]
  have hp := integral_mono (((integrable_const (μ:=law m) (1:ℝ))).indicator hb)
    (((integrable_const 1).sub (freq_int m)).const_mul 5) h
  simp only [Pi.sub_apply] at hp
  rw [integral_indicator_const (1:ℝ) hb,smul_eq_mul,mul_one,integral_const_mul,integral_sub (integrable_const _) (freq_int m),
    integral_const,probReal_univ,one_smul,freq_mean hm] at hp
  simp_rw [←freq_eq]
  exact hp.trans (by norm_num)

end M6
end
end
section
open MeasureTheory FoundationsML.ModelSelection Set Classical
noncomputable section
namespace M6
set_option linter.all false
set_option maxHeartbeats 1200000
variable {m d : ℕ}

lemma one_rad (S : Fin m → Z) : EmpiricalRademacherComplexity {cmp} S = 0 := by
  let g := fun (σ : Fin m → Bool) => ∑ i, (if σ i then (1 : ℝ) else -1) * cmp (S i)
  let flip : (Fin m → Bool) → Fin m → Bool := fun σ i => !(σ i)
  have h : Function.Involutive flip := by intro σ;ext;simp [flip]
  have hsum := Fintype.sum_bijective flip h.bijective (fun σ => -(g σ)) g (by
    intro σ
    unfold g
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold flip
    cases σ i <;> simp)
  rw [Finset.sum_neg_distrib] at hsum
  have hg : ∑ σ, g σ = 0 := by linarith
  simp only [EmpiricalRademacherComplexity,image_singleton,csSup_singleton,←Finset.mul_sum]
  change _ * (_ * ∑ σ, g σ) = 0
  rw [hg,mul_zero,mul_zero]

lemma rad_cmp (m : ℕ) : RademacherComplexity D {cmp} m=0 := by
  simp [RademacherComplexity,one_rad]

lemma rad_family (hm : 0 < m) (d : ℕ) :
    RademacherComplexity D (family X d) m ≤ 2*(d:ℝ)/m + Real.sqrt (2*Real.log (((m:ℝ)+1)^2)/m) := by
  let μ := Measure.pi (fun _ : Fin m => D)
  let a := 2*(d:ℝ)/m + Real.sqrt (2*Real.log (((m:ℝ)+1)^2)/m)
  let f := fun S : Fin m → Z => EmpiricalRademacherComplexity (family X d) S
  change (∫ S, f S ∂μ) ≤ a
  by_cases hf : Integrable f μ
  · have he : f ≤ᵐ[μ] fun _ => a := (inj_ae m).mono (fun S hS => empirical_bound hm S hS)
    simpa using integral_mono_ae hf (integrable_const a) he
  rw [integral_undef hf]
  unfold a;positivity

lemma nums (hm : m=12000) (hd : d=4000) :
    RademacherComplexity D (family X d) m + Real.sqrt (Real.log 2 / m) ≤ 4/5 ∧
      9/10 + Real.sqrt (2*Real.log (3/(1/10)) / m) < 1 := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h30 : Real.log (3/(1/10)) ≤ 29 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/(1/10))]
  have h28 : Real.log (((m:ℝ)+1)^2) ≤ 28 := by
    apply le_trans (Real.log_le_log (by positivity) (show ((m:ℝ)+1)^2 ≤ 2^28 by rw [hm];norm_num))
    rw [Real.log_pow];norm_num;linarith
  have hm' : (m:ℝ)=12000 := by rw [hm];norm_num
  have hd' : (d:ℝ)=4000 := by rw [hd];norm_num
  have h1 : Real.sqrt (2*Real.log (((m:ℝ)+1)^2)/m) ≤ 1/10 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    rw [div_le_iff₀ (by rw [hm'];norm_num : (0:ℝ) < m)];apply le_trans (mul_le_mul_of_nonneg_left h28 (by norm_num));rw [hm'];norm_num
  have h3 : Real.sqrt (Real.log 2/m) ≤ 1/100 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩;rw [hm'];linarith
  have h4 : Real.sqrt (2*Real.log (3/(1/10))/m) ≤ 8/100 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩;rw [hm'];linarith
  constructor
  · have h := rad_family (m:=m) (by omega) d
    rw [hd',hm'] at h
    rw [hm'] at h1 h3 ⊢
    linarith
  · linarith
end M6
end
end
section
open MeasureTheory FoundationsML.ModelSelection Set Classical
noncomputable section
namespace M6
set_option linter.all false
set_option maxHeartbeats 1200000
variable {m d : ℕ}

def levels (d k : ℕ) : Set (Z → ℝ) := if k=1 then {cmp} else family X d
lemma incl {k : ℕ} : levels d k ⊆ family X d := by
  unfold levels;split
  · exact singleton_subset_iff.mpr (cmp_mem _)
  · exact Subset.rfl

lemma nest (d k : ℕ) (hk : 1 ≤ k) : levels d k ⊆ levels d (k+1) := by
  have h : levels d (k+1) = family X d := if_neg (by omega)
  rw [h];exact incl

lemma cmp_index (d : ℕ) : LeastIndex (levels d) cmp = 1 := by
  let s := {k | 1 ≤ k ∧ cmp ∈ levels d k}
  have a : 1 ∈ s := ⟨le_rfl,by simp [levels]⟩
  exact le_antisymm (Nat.sInf_le a) (Nat.sInf_mem (show s.Nonempty from ⟨1,a⟩)).1

lemma other_index {f : Z → ℝ} (hf : f ∈ family X d) (hne : f≠cmp) :
    LeastIndex (levels d) f = 2 := by
  let s := {k | 1 ≤ k ∧ f ∈ levels d k}
  have a : 2 ∈ s := ⟨by decide,by simpa [levels]⟩
  obtain ⟨hi,hm⟩ := Nat.sInf_mem (show s.Nonempty from ⟨2,a⟩)
  refine le_antisymm (Nat.sInf_le a) ?_
  change 2 ≤ sInf s
  by_contra! h
  have : sInf s=1 := by omega
  simp [this,levels,hne] at hm

def pen (d m : ℕ) := RademacherComplexity D (family X d) m + Real.sqrt (Real.log 2 / m)
def chooseRule (d : ℕ) (S : Fin m → Z) :=
  if EmpiricalError S tgt cmp ≤ pen d m then cmp else (fit S d).choose

lemma admissible (d : ℕ) (S : Fin m → Z) : ∃ k, 1 ≤ k ∧ chooseRule d S ∈ levels d k := by
  unfold chooseRule
  split
  · exact ⟨1,le_rfl,by simp [levels]⟩
  exact ⟨2,by decide,(fit S d).choose_spec.1⟩

def srmCost (d : ℕ) (S : Fin m → Z) (f : Z → ℝ) (k : ℕ) :=
  EmpiricalError S tgt f + RademacherComplexity D (levels d k) m + Real.sqrt (Real.log k / m)

lemma cost_cmp (d : ℕ) (S : Fin m → Z) : srmCost d S cmp 1=EmpiricalError S tgt cmp := by
  simp [srmCost,levels,rad_cmp]

lemma optimal (d : ℕ) (S : Fin m → Z) (k : ℕ) (hk : 1 ≤ k) (f : Z → ℝ) (hf : f ∈ levels d k) :
    srmCost d S (chooseRule d S) (LeastIndex (levels d) (chooseRule d S)) ≤ srmCost d S f k := by
  have a : srmCost d S (chooseRule d S) (LeastIndex (levels d) (chooseRule d S)) =
      min (EmpiricalError S tgt cmp) (pen d m) := by
    unfold chooseRule
    split
    · rename_i h
      rw [cmp_index,cost_cmp,min_eq_left h]
    · rename_i h
      obtain ⟨hm,hn,he,_⟩ := (fit S d).choose_spec
      rw [other_index hm hn,min_eq_right (le_of_not_ge h)]
      simp [srmCost,levels,he,pen]
  rw [a]
  by_cases he : k=1
  · subst k;simp [levels] at hf;subst f;rw [cost_cmp];apply min_le_left
  apply le_trans (min_le_right _ _)
  have ha : 0 ≤ EmpiricalError S tgt f := by unfold EmpiricalError;positivity
  have hb : Real.sqrt (Real.log 2 / m) ≤ Real.sqrt (Real.log k / m) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ k by omega))) (by positivity)
  unfold pen srmCost
  rw [show levels d k = family X d from if_neg he]
  exact add_le_add (le_add_of_nonneg_left ha) hb

lemma measurable_levels (d m : ℕ)
    (h : Measurable (fun S : Fin m → Z => EmpiricalRademacherComplexity (family X d) S))
    (k : ℕ) (_ : 1 ≤ k) :
    Measurable (fun S : Fin m → Z => EmpiricalRademacherComplexity (levels d k) S) := by
  by_cases he : k=1
  · simp only [levels,he,if_true,one_rad];exact measurable_const
  simpa [levels,he] using h

lemma cmp_union (d : ℕ) : cmp ∈ (⋃ k ≥ 1, levels d k) :=
  mem_iUnion.mpr ⟨1,mem_iUnion.mpr ⟨le_rfl,by simp [levels]⟩⟩

lemma benchmark (d m : ℕ) :
    sInf ((fun h => GeneralizationError D tgt h +
            2 * RademacherComplexity D (levels d (LeastIndex (levels d) h)) m +
            Real.sqrt (Real.log (LeastIndex (levels d) h) / m)) '' (⋃ k ≥ 1, levels d k)) ≤ 9/10 := by
  generalize hs : (fun h => _) '' _ = s
  by_cases hb : BddBelow s
  · apply csInf_le hb
    rw [←hs]
    exact ⟨cmp,cmp_union d,by simp [cmp_index,levels,rad_cmp,cmp_risk]⟩
  rw [Real.sInf_of_not_bddBelow hb];norm_num
end M6
end
end
open MeasureTheory FoundationsML.ModelSelection Set Classical M6
set_option maxHeartbeats 1600000 in
theorem solution : ¬ (∀ {X : Type} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1),
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        sInf ((fun h => GeneralizationError D c h +
            2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
            Real.sqrt (Real.log (LeastIndex Hk h) / m)) '' (⋃ k ≥ 1, Hk k)) +
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal) := by
  intro guarantee
  suffices ∀ m d : ℕ, m=12000 → d=4000 → False from this _ _ rfl rfl
  intro m d hm hd
  have hpos : 0 < m := by omega
  have hm' : m=3*d := by omega
  have hmeas := measurable_levels d m (measurable_emp e e_meas e_inj hm')
  have result := guarantee D tgt (fun _ => Or.inl rfl) tgt_meas (levels d)
    (fun _ _ _ hf => binary (incl hf)) (fun _ _ _ hf => family_meas (incl hf))
    (nest d) m hpos hmeas (chooseRule d) (admissible d) (optimal d)
    ⟨cmp,cmp_union d⟩ (1/10) (by norm_num) (by norm_num)
  obtain ⟨hpen,ht⟩ := nums hm hd
  have upper : 1 - (1:ℝ)/10 ≤ 1/2 := by
    apply result.trans
    apply le_trans _ (rare hpos)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro S hs
    simp only [Set.mem_setOf_eq] at hs ⊢
    by_cases h : EmpiricalError S tgt cmp ≤ pen d m
    · exact h.trans hpen
    rw [chooseRule,if_neg h,(fit S d).choose_spec.2.2.2] at hs
    linarith [benchmark d m]
  norm_num at upper
