-- Prove2me | solution 1 for DenserPlanarSC.trigger_scan_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:07:13.171165+00:00
-- url     : https://prove2.me/submissions/a5119a57-969b-4475-abe6-b3d86c799d94

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}
variable {k d : ℕ}
private abbrev R := ZMod 2
private def val (b : Bool) : R := if b then 1 else 0
private lemma vXor (a b : Bool) : val (a ^^ b) = val a + val b := by
  cases a <;> cases b <;> decide
private lemma vAnd (a b : Bool) : val (a && b) = val a * val b := by
  cases a <;> cases b <;> decide
private lemma twice (a : R) : a+a = 0 := by
  have h : (1:R)+1 = 0 := by decide
  simpa only [add_mul,one_mul,zero_mul] using congrArg (fun z : R => z*a) h

private def mon (s : W w) (I : Finset (Fin w)) : R := ∏ i ∈ I, val (s i)
private def EvenMoments (d : ℕ) (S : W k → W w) :=
  ∀ I : Finset (Fin w), I.card < d → (∑ x, mon (S x) I) = 0

private lemma monIns (s : W w) (I : Finset (Fin w)) (i : Fin w) :
    mon s I * val (s i) = mon s (insert i I) := by
  unfold mon
  by_cases h : i ∈ I
  · rw [Finset.insert_eq_of_mem h,← Finset.prod_erase_mul I _ h,mul_assoc]
    cases s i <;> simp [val]
  · rw [Finset.prod_insert h,mul_comm]

private lemma monChange (s : W w) (I : Finset (Fin w)) (i : Fin w) (hi : i ∈ I) (b : Bool) :
    mon (Function.update s i b) I = mon s (I.erase i) * val b := by
  unfold mon
  rw [← Finset.prod_erase_mul I _ hi,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma sameMon (s : W w) (I : Finset (Fin w)) (i : Fin w) (hi : i ∉ I) (b : Bool) :
    mon (Function.update s i b) I = mon s I := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

private lemma addProduct (S : W k → W w) (t : Fin w) (f : W w → Bool) (c : ℕ)
    (h : EvenMoments (d+c) S)
    (reprF : ∀ J : Finset (Fin w), ∃ U : Finset (Fin w), U.card ≤ J.card+1+c ∧
      ∀ s : W w, mon s J * val (f s) = mon s U) :
    EvenMoments d (fun x => xorWire (S x) t (f (S x))) := by
  intro I hi
  by_cases ht : t ∈ I
  · obtain ⟨U,hu,eq⟩ := reprF (I.erase t)
    have H := Finset.card_erase_add_one ht
    have E (x : W k) : mon (xorWire (S x) t (f (S x))) I = mon (S x) I + mon (S x) U := by
      rw [xorWire,monChange _ _ _ ht,vXor,mul_add,eq,monIns,Finset.insert_erase ht]
    simp_rw [E]
    rw [Finset.sum_add_distrib,h I (by omega),h U (by omega),add_zero]
  · simp only [xorWire,sameMon _ _ _ ht]
    exact h I (by omega)

private lemma resetBit (S : W k → W w) (t : Fin w) (h : EvenMoments d S) :
    EvenMoments d (fun x => Function.update (S x) t false) := by
  intro I hi
  by_cases ht : t ∈ I
  · simp [monChange _ _ _ ht,val]
  · simp only [sameMon _ _ _ ht]; exact h I hi

private def actionG (s : W w) : RGate w → W w
  | .not t => xorWire s t true
  | .cnot a t => xorWire s t (s a)
  | .toffoli a b t => xorWire s t (s a && s b)
  | .andUncompute _ _ t => Function.update s t false

private lemma stepG (g : RGate w) (S : W k → W w)
    (h : EvenMoments (d+toffoliCount [g]) S) :
    EvenMoments d (fun x => actionG (S x) g) := by
  cases g with
  | not t =>
    apply addProduct S t (fun _ => true) 0 h
    exact fun J => ⟨J,by omega,fun s => by simp [val]⟩
  | cnot a t =>
    apply addProduct S t (fun s => s a) 0 h
    exact fun J => ⟨insert a J,Finset.card_insert_le _ _,fun s => monIns s J a⟩
  | toffoli a b t =>
    apply addProduct S t (fun s => s a && s b) 1 h
    intro J
    refine ⟨insert b (insert a J),?_,fun s => ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
    · rw [vAnd,← mul_assoc,monIns,monIns]
  | andUncompute a b t => exact resetBit S t h

private lemma stepList (C : List (RGate w)) (S : W k → W w)
    (h : EvenMoments (d+toffoliCount C) S) :
    EvenMoments d (fun x => C.foldl actionG (S x)) := by
  induction C generalizing S with
  | nil => exact h
  | cons g C ih =>
    have eq : d + toffoliCount (g::C) = d + toffoliCount C + toffoliCount [g] := by
      change d + toffoliCount ([g] ++ C) = _
      simp only [toffoliCount,List.filter_append,List.length_append]; omega
    rw [eq] at h
    exact ih _ (stepG g S h)

private lemma runTotal (C : List (RGate w)) (s t : W w) (h : evalCircuit C s = some t) :
    C.foldl actionG s = t := by
  induction C generalizing s with
  | nil => exact Option.some.inj h
  | cons g C ih =>
    have fail (L : List (RGate w)) :
        L.foldl (fun r g => r.bind g.apply) (none : Option (W w)) = none := by
      induction L with
      | nil => rfl
      | cons _ _ a => exact a
    simp only [evalCircuit,List.foldl_cons,Option.bind_some] at h
    cases he : g.apply s with
    | none => rw [he,fail] at h; contradiction
    | some u =>
      rw [he] at h
      have eq : actionG s g = u := by
        cases g <;> simp only [RGate.apply,actionG] at * <;>
          (try split at he) <;> simp_all
      rw [List.foldl_cons,eq]
      exact ih _ h

private lemma initial (S : W k → W w) (J : Fin k → Fin w) (hj : Function.Injective J)
    (hs : ∀ i : Fin k, ∀ x : W k, ∀ j ≠ J i, S (xorWire x i true) j = S x j) :
    EvenMoments k S := by
  intro I hi
  have hc : I.card < (Finset.univ.image J).card := by
    rw [Finset.card_image_of_injective _ hj]; simpa
  obtain ⟨y,hy,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  apply Finset.sum_involution (fun x _ => xorWire x i true)
  · intro x _
    have eq : mon (S (xorWire x i true)) I = mon (S x) I := by
      apply Finset.prod_congr rfl
      intro j h
      rw [hs i x j (by rintro rfl; contradiction)]
    rw [eq,twice]
  · intro x _ _ he
    have := congrFun he i
    simp [xorWire] at this
  · intros; simp
  · intro x _
    funext j
    by_cases h : j = i
    · subst j; simp [xorWire]
    · simp [xorWire,h]

private abbrev Scan := ∀ n : ℕ, W n → Bool → W n → W n
private def Law (F : Scan) :=
  ∀ (n : ℕ) (m x : W (n+1)) (r : Bool),
    F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
      (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))

private lemma sensitive (F : Scan) (law : Law F) (m x : W n) (j : Fin n) (hj : m j = true) :
    F n m true x j ≠ F n m false x j ↔ ∀ i : Fin n, i < j → x i = m i := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [law,law]; simp [hj]
    | succ j =>
      have eq : (∀ i : Fin (n+1), i < j.succ → x i = m i) ↔
          x 0 = m 0 ∧ ∀ i : Fin n, i < j → Fin.tail x i = Fin.tail m i := by
        constructor
        · intro H
          exact ⟨H _ (Fin.succ_pos _),fun i hi => H _ (Fin.succ_lt_succ_iff.mpr hi)⟩
        · rintro ⟨a,b⟩ i
          cases i using Fin.cases with
          | zero => exact fun _ => a
          | succ i => exact fun h => b i (Fin.succ_lt_succ_iff.mp h)
      rw [eq,← ih (Fin.tail m) (Fin.tail x) j hj,law,law]
      simp only [Fin.cons_succ]
      cases m 0 <;> cases x 0 <;> simp

private def pad (n : ℕ) (x : W k) : W n :=
  fun i => if hi : i.val < k then x ⟨i.val,hi⟩ else false

private def out (F : Scan) (m : W n) (v : W (n+2)) : W (n+2) :=
  Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
    (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
     else Fin.tail (Fin.tail v)))

private lemma point (F : Scan) (law : Law F) (m : W n) (j : Fin n) (hj : m j = true)
    (x : W j.val) : (F n m true (pad n x) j ≠ F n m false (pad n x) j) ↔
      x = (fun i : Fin j.val => m ⟨i.val,by omega⟩) := by
  rw [sensitive F law m _ j hj]
  constructor
  · intro h
    funext i
    have hi := h ⟨i.val,by omega⟩ (by exact i.isLt)
    simpa [pad,i.isLt] using hi
  · intro h i hi
    subst x
    simp [pad,show i.val < j.val from hi]

private lemma splitCube (f : W (k+1) → R) :
    ∑ x, f x = ∑ b : Bool, ∑ x : W k, f (Fin.cons b x) := by
  rw [← Fintype.sum_prod_type' (fun (b : Bool) (x : W k) => f (Fin.cons b x))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Bool)) _ _ (fun _ => rfl)).symm

private lemma outAt (F : Scan) (m : W n) (j : Fin n) (b r : Bool) (x : W j.val) :
    out F m (pad (n+2) (Fin.cons b (Fin.cons r x))) j.succ.succ =
    if b then F n m r (pad n x) j else false := by
  have H (u : Bool) {l d : ℕ} (v : W l) :
      pad (d+1) (Fin.cons u v) = Fin.cons u (pad d v) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [pad]
    | succ i =>
      rw [Fin.cons_succ]
      by_cases hi : i.val < l
      · unfold pad
        rw [dif_pos (show i.succ.val < l+1 by simp [hi]),dif_pos hi]
        exact Fin.cons_succ (α := fun _ => Bool) u v ⟨i.val,hi⟩
      · simp [pad,hi]
  rw [H,H]
  simp only [out,Fin.cons_succ,Fin.cons_zero,Fin.tail_cons]
  cases b <;> simp [pad]

private lemma oddOutput (F : Scan) (law : Law F) (m : W n) (j : Fin n) (hj : m j = true) :
    (∑ x : W (j.val+2), val (out F m (pad (n+2) x) j.succ.succ)) = 1 := by
  rw [splitCube,Fintype.sum_bool,splitCube,splitCube]
  simp only [outAt,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  let y : W j.val := fun i => m ⟨i.val,by omega⟩
  have addB (a b : Bool) : val a + val b = if a ≠ b then 1 else 0 := by
    cases a <;> cases b <;> decide
  rw [← Finset.sum_add_distrib]
  have h (x : W j.val) : val (F n m true (pad n x) j) + val (F n m false (pad n x) j) =
      if x = y then 1 else 0 := by simp only [addB,point F law m j hj,y]
  simp_rw [h]
  simp [val]

private def inputS (n a e : ℕ) (x : W k) :=
  layout (pad n x) (fun _ : Fin a => false) (fun _ : Fin e => false)
private lemma inputEven (n a e : ℕ) (le : k ≤ n) :
    EvenMoments k (inputS (k := k) n a e) := by
  let J (i : Fin k) := ((i.castLE le).castAdd a).castAdd e
  have inj : Function.Injective J := by
    intro i j h
    have H := congrArg Fin.val h
    exact Fin.ext H
  apply initial _ J inj
  intro i x j hj
  unfold inputS layout
  cases j using Fin.addCases with
  | right j => simp only [Fin.append_right]
  | left j =>
    cases j using Fin.addCases with
    | right j => simp only [Fin.append_left,Fin.append_right]
    | left j =>
      simp only [Fin.append_left,pad]
      split
      · next h =>
          have ne : (⟨j.val,h⟩ : Fin k) ≠ i := by
            intro he
            apply hj
            apply Fin.ext
            have H := congrArg Fin.val he
            exact H
          exact Function.update_of_ne ne _ _
      · rfl

private lemma lower (F : Scan) (law : Law F) (m : W n) (j : Fin n) (hj : m j = true)
    (a e : ℕ) (C : List (RGate (n+2+a+e)))
    (hc : Computes (d := n+2) (a := a) (e := e) C (fun _ => True) (out F m)) :
    j.val+1 ≤ toffoliCount C := by
  by_contra! h
  let S := inputS (k := j.val+2) (n+2) a e
  have H : EvenMoments (2 + toffoliCount C) S := by
    intro I hi
    exact inputEven (n+2) a e (by omega : j.val+2 ≤ n+2) I (by omega)
  let t := (j.succ.succ.castAdd a).castAdd e
  have z := stepList C S H {t} (by simp)
  have eq (x : W (j.val+2)) :
      mon (C.foldl actionG (S x)) {t} = val (out F m (pad (n+2) x) j.succ.succ) := by
    have hr := runTotal C (S x) _ (hc (pad (n+2) x) trivial (fun _ => false))
    rw [hr]
    simp only [mon,Finset.prod_singleton,t,layout,Fin.append_left]
  simp_rw [eq] at z
  rw [oddOutput F law m j hj] at z
  exact one_ne_zero z
theorem solution
    (F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool)
    (law : ∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) :
    (∀ (n : ℕ) (m : Fin n → Bool) (j : Fin n), m j = true →
      ∀ (a e : ℕ) (C : List (RGate (n+2+a+e))),
        Computes (d := n+2) (a := a) (e := e) C (fun _ => True)
          (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
            (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
             else Fin.tail (Fin.tail v)))) →
        j.val + 1 ≤ toffoliCount C) ∧
    (∀ K L : ℝ, (∀ (n : ℕ) (m : Fin n → Bool),
      ∃ (a e : ℕ) (C : List (RGate (n+2+a+e))),
        Computes (d := n+2) (a := a) (e := e) C (fun _ => True)
          (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
            (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
             else Fin.tail (Fin.tail v)))) ∧
        (toffoliCount C : ℝ) ≤ 2 * n + L * (∑ i, if m i then (1 : ℝ) else -1) + K) →
      -1 ≤ L ∧ L ≤ 1) := by
  refine ⟨fun n m j hj a e C hc => lower F law m j hj a e C hc,?_⟩
  intro K L h
  have both (n : ℕ) (b : Bool) :
      (n:ℝ)+1 ≤ 2*((n:ℝ)+1) + L*((n:ℝ)*(if b then 1 else -1)+1) + K := by
    let m : W (n+1) := Fin.snoc (α := fun _ => Bool) (fun _ : Fin n => b) true
    have hm : m (Fin.last n) = true := by simp [m]
    obtain ⟨a,e,C,hc,ht⟩ := h (n+1) m
    have small := lower F law m (Fin.last n) hm a e C hc
    have hh := (Nat.cast_le (α := ℝ) |>.mpr small).trans ht
    rw [Fin.sum_univ_castSucc] at hh
    simpa [m] using hh
  constructor
  · by_contra! hL
    obtain ⟨n,hn⟩ := exists_nat_gt ((1+L+K)/(-1-L))
    have ht := (div_lt_iff₀ (by linarith : 0 < -1-L)).mp hn
    have hb := both n true
    norm_num at hb
    linarith
  · by_contra! hL
    obtain ⟨n,hn⟩ := exists_nat_gt ((1+L+K)/(L-1))
    have ht := (div_lt_iff₀ (by linarith : 0 < L-1)).mp hn
    have hb := both n false
    norm_num at hb
    linarith
