-- Prove2me | solution 1 for DenserPlanarSC.odd_add_three_clean
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:57:53.585166+00:00
-- url     : https://prove2.me/submissions/254531d2-3795-42f3-9823-710e3b943291
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs
import Theorems.hex_47.hex_b0.Thm_DenserPlanarSC_segmented_increment

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}
private def maj (a b c : Bool) := ((a ^^ c) && (b ^^ c)) ^^ c

private def ans (n y : ℕ) (c r : Bool) (v : W n) :=
  natToBits n (bitsToNat v + (if c then y else 0) + r.toNat)
private lemma splitNat (y : ℕ) : ∃ k z, y = Nat.bit k z := by
  rcases Nat.even_or_odd y with ⟨z,h⟩|⟨z,h⟩
  · exact ⟨false,z,by simp; omega⟩
  · exact ⟨true,z,by simp; omega⟩
private lemma valStep (v : W (n+1)) :
    bitsToNat v = Nat.bit (v 0) (bitsToNat (fun i : Fin n => v i.succ)) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_succ,pow_succ,Fin.val_zero,pow_zero]
  have aux (i : Fin n) : (if v i.succ then 2^i.val * 2 else 0) =
      (if v i.succ then 2^i.val else 0) * 2 := by split <;> simp
  simp_rw [aux,← Finset.sum_mul]
  cases v 0 <;> simp <;> ring

private lemma decompose (a c k r : Bool) (X z : ℕ) :
    Nat.bit a X + (if c then Nat.bit k z else 0) + r.toNat =
      Nat.bit (a ^^ (r ^^ (k && c)))
        (X + (if c then z else 0) + (maj a r (k && c)).toNat) := by
  cases a <;> cases c <;> cases k <;> cases r <;> simp [maj] <;> omega

private lemma ansLow (k c r : Bool) (z : ℕ) (v : W (n+1)) :
    ans (n+1) (Nat.bit k z) c r v 0 = (v 0 ^^ (r ^^ (k && c))) := by
  unfold ans natToBits
  rw [valStep,decompose]
  exact Nat.testBit_bit_zero _ _

private lemma ansHigh (k c r : Bool) (z : ℕ) (v : W (n+1)) (i : Fin n) :
    ans (n+1) (Nat.bit k z) c r v i.succ =
      ans n z c (maj (v 0) r (k && c)) (fun j : Fin n => v j.succ) i := by
  unfold ans natToBits
  rw [valStep,decompose]
  exact Nat.testBit_bit_succ _ _ _

private abbrev Scan := ∀ n : ℕ, W n → Bool → W n → W n
private def Next (m x r : Bool) := if m then x && r else x || r
private def Law (F : Scan) :=
  ∀ (n : ℕ) (m x : W (n+1)) (r : Bool),
    F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r)) (F n (Fin.tail m) (Next (m 0) (x 0) r) (Fin.tail x))

private def flipBits (m x : W n) : W n := fun i => x i ^^ m i
private def invMask (m : W n) : W n := fun i => !(m i)
private lemma low (F : Scan) (h : Law F) (m x : W (n+1)) (r : Bool) :
    F (n+1) m r x 0 = (x 0 ^^ (m 0 && r)) := by rw [h,Fin.cons_zero]
private lemma rest (F : Scan) (h : Law F) (m x : W (n+1)) (r : Bool) :
    Fin.tail (F (n+1) m r x) = F n (Fin.tail m) (Next (m 0) (x 0) r) (Fin.tail x) := by
  rw [h]; funext i; simp [Fin.tail]
private lemma tailFlip (m x : W (n+1)) :
    Fin.tail (flipBits m x) = flipBits (Fin.tail m) (Fin.tail x) := rfl
private lemma tailMask (m : W (n+1)) :
    Fin.tail (invMask m) = invMask (Fin.tail m) := rfl
private lemma maskZero (k : Bool) (z : ℕ) :
    natToBits (n+1) (Nat.bit k z) 0 = k := Nat.testBit_bit_zero _ _
private lemma maskTail (k : Bool) (z : ℕ) :
    Fin.tail (natToBits (n+1) (Nat.bit k z)) = natToBits n z :=
  funext fun _i => Nat.testBit_bit_succ _ _ _

private lemma dual (k x r : Bool) :
    Next k ((x ^^ ((!k) && r)) ^^ k) (!r) = !(maj x r k) := by
  cases k <;> cases x <;> cases r <;> rfl
private lemma direct (k x r : Bool) :
    Next (!k) x r = maj x r k := by cases k <;> cases x <;> cases r <;> rfl

private lemma twoPass (F : Scan) (h : Law F) (n y : ℕ) (r : Bool) (x : W n) :
    let m := natToBits n y
    flipBits m (F n m (!r) (flipBits m (F n (invMask m) r x))) = ans n y true r x := by
  induction n generalizing y r with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨k,z,rfl⟩ := splitNat y
    dsimp only
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [flipBits,low F h,invMask,maskZero,ansLow]
      cases k <;> cases x 0 <;> cases r <;> rfl
    | succ j =>
      rw [ansHigh]
      change Fin.tail (flipBits _ _) j = _
      rw [tailFlip,rest F h,tailFlip,rest F h,tailMask,maskTail]
      simp only [flipBits,low F h,invMask,maskZero,dual,direct,Bool.and_true]
      exact congrFun (ih z (maj (x 0) r k) (Fin.tail x)) j
private abbrev Circ (w : ℕ) := List (RGate w)
@[simp] private lemma countApp (C D : Circ w) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]
private lemma chain {C D : Circ w} {s t u : W w} (h : evalCircuit C s = some t)
    (g : evalCircuit D t = some u) : evalCircuit (C ++ D) s = some u := by
  unfold evalCircuit at *
  rw [List.foldl_append,h,g]

@[simp] private lemma xorAt (s : W w) (i : Fin w) (b : Bool) :
    xorWire s i b i = (s i ^^ b) := by simp [xorWire]
private lemma xorAway (s : W w) {i j : Fin w} (b : Bool) (h : j ≠ i) :
    xorWire s i b j = s j := Function.update_of_ne h _ _

private def dat (a : ℕ) (i : Fin n) : Fin (n+a+0) := (i.castAdd a).castAdd 0
private def anc (d : ℕ) {a : ℕ} (j : Fin a) : Fin (d+a+0) := (Fin.natAdd d j).castAdd 0

variable {a d : ℕ}
private lemma datInj (a : ℕ) : Function.Injective (dat (n := n) a) := by
  intro i j he
  have H := congrArg Fin.val he
  exact Fin.ext H
private lemma ancInj (d : ℕ) : Function.Injective (anc (a := a) d) := by
  intro i j he
  apply Fin.ext
  simpa [anc] using congrArg Fin.val he
private lemma different (i : Fin d) (j : Fin a) : dat a i ≠ anc d j := by
  intro he
  have h := congrArg Fin.val he
  simp [dat,anc] at h
  omega

private def start (a : ℕ) (v : W d) (δ : W 0) :=
  layout v (fun _ : Fin a => false) δ
@[simp] private lemma getData (a : ℕ) (v : W d) (δ : W 0) (i : Fin d) :
    start a v δ (dat a i) = v i := by
  simp only [start,layout,dat,Fin.append_left]
@[simp] private lemma getAnc (v : W d) (δ : W 0) (i : Fin a) :
    start a v δ (anc d i) = false := by
  simp only [start,layout,anc,Fin.append_left,Fin.append_right]
private lemma finishState (v : W d) (δ : W 0) (s : W (d+a+0))
    (hd : ∀ i, s (dat a i) = v i) (ha : ∀ j : Fin a, s (anc d j) = false) :
    s = start a v δ := by
  funext j
  refine Fin.addCases (m := d+a) (n := 0) (fun i => ?_) (fun z => Fin.elim0 z) j
  cases i using Fin.addCases with
  | left i => exact (hd i).trans (getData a v δ i).symm
  | right i => exact (ha i).trans (getAnc v δ i).symm


private abbrev Fits (n : ℕ) (f : W n → W n) (B : ℝ) :=
  Realizable n 3 0 (fun _ => True) f (fun t => (t:ℝ) ≤ B)

private lemma compose {f g : W n → W n} {A B : ℝ} (hf : Fits n f A) (hg : Fits n g B) :
    Fits n (g ∘ f) (A+B) := by
  obtain ⟨C,hc,tc⟩ := hf
  obtain ⟨D,hd,td⟩ := hg
  exact ⟨C ++ D,fun x _ δ => chain (hc x trivial δ) (hd _ trivial δ),
    by simp only [countApp,Nat.cast_add]; exact add_le_add tc td⟩

private lemma toggles (I : Finset (Fin w)) :
    ∃ C : Circ w, toffoliCount C = 0 ∧ ∀ s : W w,
      evalCircuit C s = some (fun i => s i ^^ decide (i ∈ I)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨[],rfl,fun s => by simp [evalCircuit]⟩
  | @insert i I hi ih =>
    obtain ⟨C,hc,run⟩ := ih
    refine ⟨C ++ [.not i],by rw [countApp,hc]; rfl,?_⟩
    intro s
    have H : evalCircuit [.not i] (fun j => s j ^^ decide (j ∈ I)) =
        some (xorWire (fun j => s j ^^ decide (j ∈ I)) i true) := rfl
    rw [chain (run s) H]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp [hi]
    · rw [xorAway _ _ h]; simp [h]

private lemma freeFlip (m : W n) : Fits n (flipBits m) 0 := by
  let I := Finset.univ.filter fun j : Fin (n+3+0) => ∃ i, dat 3 i = j ∧ m i = true
  obtain ⟨C,hc,hr⟩ := toggles I
  refine ⟨C,?_,by simp [hc]⟩
  intro x _ δ
  refine (hr (start 3 x δ)).trans (congrArg some (finishState _ δ _ ?_ ?_))
  · intro i
    simp [I,flipBits,(datInj 3).eq_iff]
  · intro j
    simp [I,different]

private def ctrl (f : W n → W n) (v : W (n+1)) : W (n+1) :=
  Fin.snoc (α := fun _ => Bool) (if v (Fin.last n) then f (Fin.init v) else Fin.init v) (v (Fin.last n))

private def Both (n : ℕ) (f : W n → W n) (B : ℝ) := Fits n f B ∧ Fits (n+1) (ctrl f) B
private lemma combine {f g : W n → W n} {A B : ℝ} (hf : Both n f A) (hg : Both n g B) :
    Both n (g ∘ f) (A+B) := by
  refine ⟨compose hf.1 hg.1,?_⟩
  have eq : ctrl (g ∘ f) = ctrl g ∘ ctrl f := by
    funext v
    simp only [Function.comp_apply,ctrl,Fin.init_snoc,Fin.snoc_last]
    cases v (Fin.last n) <;> simp
  rw [eq]
  exact compose hf.2 hg.2

private lemma conjugate (m : W n) {f : W n → W n} {B : ℝ} (hf : Both n f B) :
    Both n (flipBits m ∘ f ∘ flipBits m) B := by
  have h := freeFlip m
  have h' := freeFlip (Fin.snoc (α := fun _ => Bool) m false)
  refine ⟨by simpa [Function.comp_assoc] using compose (compose h hf.1) h,?_⟩
  let g := flipBits (Fin.snoc (α := fun _ => Bool) m false)
  have eq : ctrl (flipBits m ∘ f ∘ flipBits m) = g ∘ ctrl f ∘ g := by
    funext v
    have aux (x : W (n+1)) : Fin.init (g x) = flipBits m (Fin.init x) := by
      funext i; simp [g,Fin.init,flipBits]
    have last (x : W (n+1)) : g x (Fin.last n) = x (Fin.last n) := by simp [g,flipBits]
    funext i
    cases i using Fin.lastCases with
    | last => simp [Function.comp_apply,last,ctrl]
    | cast i =>
      simp only [Function.comp_apply,ctrl,Fin.snoc_castSucc,aux,last]
      simp [g,flipBits]
      cases v (Fin.last n) <;> simp [flipBits]
  rw [eq]
  simpa [g,Function.comp_assoc] using compose (compose h' hf.2) h'
private lemma inverse (x : W n) : natToBits n (bitsToNat x) = x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [valStep]
    funext i
    cases i using Fin.cases with
    | zero => simp [natToBits]
    | succ j =>
      simpa [natToBits,Nat.testBit_bit_succ] using congrFun (ih (fun i => x i.succ)) j

private def weight (m : W n) : ℝ := ∑ i, if m i then (1 : ℝ) else -1
private lemma weightInv (m : W n) : weight (invMask m) = - weight m := by
  unfold weight
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold invMask
  cases m i <;> simp

private lemma asCtrl (n y : ℕ) : ctrl (addConstMap n y) = ctrlAddConstMap n y := by
  funext v
  unfold ctrl ctrlAddConstMap addConstMap
  cases v (Fin.last n) <;> simp [inverse]

theorem solution :
    ∃ K : ℝ, ∀ n y : ℕ, 1 ≤ y → y < 2 ^ n → Odd y →
      Realizable n 3 0 (fun _ => True) (addConstMap n y)
        (fun t => (t : ℝ) ≤ 4 * n + K) ∧
      Realizable (n + 1) 3 0 (fun _ => True) (ctrlAddConstMap n y)
        (fun t => (t : ℝ) ≤ 4 * n + K) := by
  obtain ⟨K,L,F,law,h⟩ := segmented_increment
  refine ⟨2*K,?_⟩
  intro n y _ _ _
  let m := natToBits n y
  have first : Both n (F n (invMask m) false) (2*n + L*weight (invMask m) + K) :=
    h n (invMask m) false
  have second : Both n (F n m true) (2*n + L*weight m + K) := h n m true
  have H := combine first (conjugate m second)
  have eq : (flipBits m ∘ F n m true ∘ flipBits m) ∘ F n (invMask m) false = addConstMap n y := by
    funext x
    simpa [ans,addConstMap,m] using twoPass F law n y false x
  rw [eq,weightInv,show 2*(n:ℝ) + L * -weight m + K + (2*n + L*weight m + K) =
    4*n + 2*K by ring] at H
  unfold Both at H
  rw [asCtrl] at H
  exact H
