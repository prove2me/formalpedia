-- Prove2me | solution 1 for P06_HornAffineHull
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:19:11.633495+00:00
-- url     : https://prove2.me/submissions/e40997e2-55da-4939-9595-7b43b46d15f6

import Definitions.hex_c5.hex_f7.Def_P06_HornAffineHullModel

namespace MeetHull

variable {ι : Type*} {S : Set (Row ι)}

noncomputable def mask (S : Set (Row ι)) (i : ι) : Row ι := by
  classical
  exact fun j => if Same S i j then 1 else 0

private theorem different : ∀ a b : Bit, a ≠ b → a - b = 1 := by decide
private theorem toggle : ∀ a b : Bit, a ≠ b → 1 + a = b := by decide
private theorem casesBit : ∀ a b : Bit, a ≠ b → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by decide

theorem memberCompatible {x : Row ι} (hx : x ∈ S) : Compatible S x :=
  ⟨fun _ _ h => h x hx, fun _ _ h => h x hx⟩

theorem hullCompatible {x : Row ι} (hx : x ∈ affineSpan Bit S) : Compatible S x := by
  refine affineSpan_induction hx (fun _ h => memberCompatible h) ?_
  intro c u v w hu hv hw
  constructor
  · intro i b h
    change c * (u i - v i) + w i = b
    rw [hu.1 i b h, hv.1 i b h, hw.1 i b h, sub_self, mul_zero, zero_add]
  · intro i j h
    change c * (u i - v i) + w i = c * (u j - v j) + w j
    rw [hu.2 i j h, hv.2 i j h, hw.2 i j h]

-- Multiplication by a member of S preserves the span of pairwise differences.
theorem restrictDirection (hm : MeetClosed S) {w d : Row ι} (hw : w ∈ S)
    (hd : d ∈ vectorSpan Bit S) : d * w ∈ vectorSpan Bit S := by
  rw [vectorSpan_def] at hd
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_vsub.mp hz
    change (x - y) * w ∈ vectorSpan Bit S
    rw [sub_mul]
    exact vsub_mem_vectorSpan _ (hm x hx w hw) (hm y hy w hw)
  | zero => rw [zero_mul]; exact (vectorSpan Bit S).zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact (vectorSpan Bit S).add_mem hx hy
  | smul a x _ hx =>
    have eq : (a • x) * w = a • (x * w) := by funext j; simp [smul_eq_mul, mul_assoc]
    rw [eq]
    exact (vectorSpan Bit S).smul_mem a hx

-- Keep the whole class of i, killing one distinguishable coordinate at a time.
theorem isolate (hm : MeetClosed S) {i : ι} (hi : Varies S i) (t : Finset ι) :
    ∃ d ∈ vectorSpan Bit S, (∀ j, Same S i j → d j = 1) ∧
      ∀ j ∈ t, ¬ Same S i j → d j = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,y,hy,hne⟩ := hi
    refine ⟨x - y, vsub_mem_vectorSpan _ hx hy, ?_, by simp⟩
    intro j h
    rw [Pi.sub_apply, ← h x hx, ← h y hy]
    exact different _ _ hne
  | @insert j t _ ih =>
    obtain ⟨d,hd,keep,kill⟩ := ih
    by_cases eq : Same S i j
    · refine ⟨d,hd,keep,?_⟩
      intro k hk hne
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact (hne eq).elim
      · exact kill k h hne
    unfold Same at eq
    push Not at eq
    obtain ⟨w,hw,hne⟩ := eq
    have hmul := restrictDirection hm hw hd
    rcases casesBit _ _ hne with ⟨wi,wj⟩ | ⟨wi,wj⟩
    · refine ⟨d * w,hmul,?_,?_⟩
      · intro k h; rw [Pi.mul_apply, keep k h, ← h w hw, wi, one_mul]
      · intro k hk hkne
        rw [Pi.mul_apply]
        rcases Finset.mem_insert.mp hk with rfl | h
        · rw [wj,mul_zero]
        · rw [kill k h hkne,zero_mul]
    · refine ⟨d - d * w,(vectorSpan Bit S).sub_mem hd hmul,?_,?_⟩
      · intro k h; rw [Pi.sub_apply, Pi.mul_apply, keep k h, ← h w hw, wi, mul_zero, sub_zero]
      · intro k hk hkne
        rw [Pi.sub_apply, Pi.mul_apply]
        rcases Finset.mem_insert.mp hk with rfl | h
        · rw [wj,mul_one,sub_self]
        · rw [kill k h hkne,zero_mul,sub_self]

variable [Fintype ι]

theorem maskDirection (hm : MeetClosed S) {i : ι} (hi : Varies S i) :
    mask S i ∈ vectorSpan Bit S := by
  classical
  obtain ⟨d,hd,keep,kill⟩ := isolate hm hi Finset.univ
  have heq : d = mask S i := by
    funext j
    by_cases h : Same S i j
    · simp [mask,h,keep j h]
    · simp [mask,h,kill j (Finset.mem_univ j) h]
  exact heq ▸ hd

theorem interpolate (P : Row ι → Prop) {b x : Row ι} (hb : b ∈ S) (hx : Compatible S x)
    (base : P b) (step : ∀ i, Varies S i → ∀ y, P y → P (mask S i + y)) : P x := by
  classical
  have build (t : Finset ι) : ∃ y, P y ∧ Compatible S y ∧ ∀ j ∈ t, y j = x j := by
    induction t using Finset.induction_on with
    | empty => exact ⟨b,base,memberCompatible hb,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨y,hy,cy,agree⟩ := ih
      by_cases h : y i = x i
      · exact ⟨y,hy,cy,by simpa only [Finset.forall_mem_insert] using And.intro h agree⟩
      have hi : Varies S i := by
        by_contra hn
        have fixed : ∀ z ∈ S, z i = b i := fun z hz => by
          by_contra ne
          exact hn ⟨z,hz,b,hb,ne⟩
        exact h ((cy.1 i _ fixed).trans (hx.1 i _ fixed).symm)
      refine ⟨mask S i + y,step i hi y hy,⟨?_,?_⟩,?_⟩
      · intro j v fixed
        have ne : ¬ Same S i j := fun eq => h (by
          rw [cy.2 i j eq, hx.2 i j eq, cy.1 j v fixed, hx.1 j v fixed])
        simp [mask,ne,cy.1 j v fixed]
      · intro j k eq
        have iff : Same S i j ↔ Same S i k :=
          ⟨fun hj z hz => (hj z hz).trans (eq z hz),
           fun hk z hz => (hk z hz).trans (eq z hz).symm⟩
        simp [mask,iff,cy.2 j k eq]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | ht
        · have self : Same S j j := fun _ _ => rfl
          simpa [mask,self] using toggle _ _ h
        · have ne : ¬ Same S i j := fun eq => h (by
            rw [cy.2 i j eq,hx.2 i j eq,agree j ht])
          simp [mask,ne,agree j ht]
  obtain ⟨y,hy,_,agree⟩ := build Finset.univ
  have he : y = x := funext fun j => agree j (Finset.mem_univ j)
  exact he ▸ hy

theorem hull (hne : S.Nonempty) (hm : MeetClosed S) (x : Row ι) :
    x ∈ affineSpan Bit S ↔ Compatible S x := by
  refine ⟨hullCompatible, ?_⟩
  intro hx
  obtain ⟨b,hb⟩ := hne
  exact interpolate (fun y => y ∈ affineSpan Bit S) hb hx (subset_affineSpan Bit S hb)
    (fun _ hi _ hy => vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hy
      (maskDirection hm hi))

theorem parityAdd (a x y : Row ι) : parity a (x+y) = parity a x + parity a y := by
  simp [parity, mul_add, Finset.sum_add_distrib]

theorem parityMask (a : Row ι) (i : ι) : parity a (mask S i) = classSum S a i := by
  classical
  unfold parity classSum
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Same S i j <;> simp [mask,h]

theorem parityHull {a : Row ι} {b : Bit} (hc : ∀ y ∈ S, parity a y = b)
    {x : Row ι} (hx : x ∈ affineSpan Bit S) : parity a x = b := by
  refine affineSpan_induction hx hc ?_
  intro c u v w hu hv hw
  change parity a (c • (u-v) + w) = b
  have he : parity a (c • (u-v)) = c * (parity a u - parity a v) := by
    unfold parity
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← mul_sub, mul_left_comm]
  rw [parityAdd, he, hu, hv, hw, sub_self, mul_zero, zero_add]

theorem criterion (hne : S.Nonempty) (hm : MeetClosed S) (a : Row ι) :
    (∃ b : Bit, ∀ x ∈ S, parity a x = b) ↔ ∀ i, Varies S i → classSum S a i = 0 := by
  obtain ⟨x,hx⟩ := hne
  constructor
  · rintro ⟨b,hb⟩ i hi
    have h : mask S i + x ∈ affineSpan Bit S :=
      vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan Bit S hx)
        (maskDirection hm hi)
    have hp := parityHull hb h
    rw [parityAdd, parityMask, hb x hx] at hp
    exact add_right_cancel (hp.trans (zero_add b).symm)
  · intro hz
    refine ⟨parity a x, ?_⟩
    intro y hy
    apply interpolate (fun z => parity a z = parity a x) hx (memberCompatible hy) rfl
    intro i hi z h
    rw [parityAdd, parityMask, hz i hi, zero_add, h]

end MeetHull

theorem solution : MeetHull.Statement := by
  intro ι _ S hne hm
  exact ⟨MeetHull.hull hne hm, MeetHull.criterion hne hm⟩
