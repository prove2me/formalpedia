-- Prove2me | solution 1 for GL2QFT.Circuits.totalA_nonhard_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T02:01:17.335597+00:00
-- url     : https://prove2.me/submissions/3106bde2-4c7f-4ed7-afd3-e6788bb67808
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_51.hex_89.Thm_GL2QFT_Circuits_totalA_nonhard_stage1_uniform
import Theorems.hex_50.hex_2d.Thm_GL2QFT_Circuits_totalA_nonhard_stage23_uniform
import Theorems.hex_d5.hex_73.Thm_GL2QFT_Circuits_totalA_nonhard_stage4_uniform
import Theorems.hex_6d.hex_02.Thm_GL2QFT_Circuits_totalA_nonhard_entry
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_e0.hex_72.Thm_GL2QFT_Circuits_canonMbr_Rfix_valid

-- Frame Gram identities and the one-qubit rotation calculation are adapted from
-- dmitry’s Apache-2.0 Prove2Me submissions b21c5de7-7614-4c40-845e-0dfba8fad98f
-- and c0f402fe-c23d-432d-b113-1b77f4d946ed, respectively.
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
open QAlgorithms QAlgorithms.Complexity
namespace NonhardAssembly

abbrev Mid (D : FieldData) := (Bool × Qubits 1) × ((D.Lab × Option D.Lab) × OutRegNonHard D)
def caseA (D : FieldData) (l r : D.BIrr) : Bool :=
  match l,r with
  | .inl (α,β), .inl _ => decide (α=β)
  | _,_ => false
def arg (D : FieldData) (l r : D.BIrr) : D.Lab × Option D.Lab :=
  match l,r with
  | .inl (α,β), .inr γ => if β.val < α.val then (γ,some β) else (0,none)
  | .inr γ, .inl (α,β) => if β.val < α.val then (γ,some α) else (0,none)
  | _,_ => (0,none)
def baseIrr (D : FieldData) (l r : D.BIrr) : D.Irr :=
  match l,r with
  | .inl (α,β), _ | .inr _, .inl (α,β) =>
    if h : α.val < β.val then .inr (.inr (.inl ⟨(α,β),h⟩))
    else if h : β.val < α.val then .inr (.inr (.inl ⟨(β,α),h⟩))
    else .inr (.inl α)
  | .inr γ, .inr _ => .inl γ
def negative (D : FieldData) (x : InRegNonHard D) : Bool :=
  let diag : Option D.Lab := match x.1.1.1, x.1.1.2.2.2 with
    | .inl (α,β), _ | .inr _, .inl (α,β) => if α=β then some α else none
    | .inr _, .inr _ => none
  match diag with
    | some α => decide (D.p ≠ 2) && α.val.testBit 0 && x.1.1.2.2.1
    | none => false
def sign (D : FieldData) (x : InRegNonHard D) : ℂ := if negative D x then -1 else 1
def midFor (D : FieldData) (x : InRegNonHard D) (b : Qubits 1) : Mid D :=
  let l := x.1.1.1
  let r := x.1.1.2.2.2
  ((caseA D l r,b),arg D l r,⟨(l,baseIrr D l r,r),x.2⟩)
abbrev inKey (D : FieldData) (x : InRegNonHard D) : Mid D :=
  midFor D x (fun _ => x.1.1.2.2.1)
def isDet (D : FieldData) (l : D.BIrr) (μ : D.Irr) (r : D.BIrr) : Bool :=
  match l,μ,r with
  | .inl (α,β), .inl α', .inl _ => decide (α = β ∧ α' = α)
  | _,_,_ => false
def baseOut (D : FieldData) (l : D.BIrr) (μ : D.Irr) (r : D.BIrr) : D.Irr :=
  if isDet D l μ r then
    match l with
    | .inl (α,_) => .inr (.inl α)
    | _ => μ
  else μ
def outBit (D : FieldData) (l : D.BIrr) (μ : D.Irr) (r : D.BIrr) : Bool :=
  if caseA D l r then isDet D l μ r else decide (l ≠ r)
def outKey (D : FieldData) (y : OutRegNonHard D) : Mid D :=
  let l := y.1.1
  let μ := y.1.2.1
  let r := y.1.2.2
  ((caseA D l r,fun _ => outBit D l μ r),arg D l r,⟨(l,baseOut D l μ r,r),y.2⟩)
def source (D : FieldData) : Matrix (Mid D) (InRegNonHard D) ℂ := Matrix.of fun z x =>
  if z = inKey D x then sign D x else 0
def rot (D : FieldData) : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.of fun i j =>
  let c : ℂ := Real.sqrt ((D.q : ℝ)/((D.q : ℝ)+1))
  let s : ℂ := Real.sqrt (1/((D.q : ℝ)+1))
  match i 0,j 0 with
  | false,false => c | false,true => -s | true,false => s | true,true => c
def localGate (D : FieldData) : Matrix (Mid D) (Mid D) ℂ :=
  frameMat (frameMatRight (subMat (Dgate D))) * frameMatRight (ctrlMat 1 (rot D))
def midCode (D : FieldData) := appendCode (boolAppCode (fun x : Qubits 1 => x))
  (appendCode D.gammaInCode (fun y : OutRegNonHard D => outCodeA D y.1))

private theorem stage1 : UniformlyImplementsOn (fun D => 2 < D.q) (fun D (x : InRegNonHard D) => inCodeA D x.1)
    midCode source := totalA_nonhard_stage1_uniform
private theorem stage23 : UniformlyImplementsOn (fun D => 2 < D.q) midCode midCode localGate :=
  totalA_nonhard_stage23_uniform
private theorem stage4 : UniformlyImplementsOn (fun D => 2 < D.q) (fun D (y : OutRegNonHard D) => outCodeA D y.1)
    midCode (fun D => permMat (outKey D)) := totalA_nonhard_stage4_uniform

private theorem k_unique (D : FieldData) {l r k k' : D.BIrr} {w : Bool}
    (v : ValidIn D l k w r) (v' : ValidIn D l k' w r)
    (hn : (isHardIn D ⟨(l,k,w,r),v⟩) = false) : k=k' := by
  cases w
  · exact v.1.trans v'.1.symm
  · change (∃ _, _) at v v'
    obtain ⟨⟨a,b⟩,rfl,hl,hr⟩ := v
    obtain ⟨⟨c,d⟩,rfl,hl',hr'⟩ := v'
    cases l <;> cases r <;> simp_all [isHardIn]

private theorem inKey_inj (D : FieldData) : Function.Injective (inKey D) := by
  rintro ⟨⟨⟨l,k,w,r⟩,v⟩,hn⟩ ⟨⟨⟨l',k',w',r'⟩,v'⟩,hn'⟩ h
  obtain rfl : l=l' := congrArg (fun z : Mid D => z.2.2.val.1) h
  obtain rfl : r=r' := congrArg (fun z : Mid D => z.2.2.val.2.2) h
  obtain rfl : w=w' := congrArg (fun z : Mid D => z.1.2 0) h
  obtain rfl := k_unique D v v' hn
  rfl

private theorem noncase_bit (D : FieldData) (x : InRegNonHard D)
    (hc : caseA D x.1.1.1 x.1.1.2.2.2 = false) :
    decide (x.1.1.1 ≠ x.1.1.2.2.2) = x.1.1.2.2.1 := by
  rcases x with ⟨⟨⟨l,k,w,r⟩,v⟩,hn⟩
  cases w
  · have he : r=l := v.2
    change decide (l ≠ r) = false
    simp [he]
  · apply decide_eq_true
    intro he
    change l=r at he
    subst r
    obtain ⟨⟨a,b⟩,_,hl,hr⟩ := v
    cases l with
    | inl p =>
      obtain ⟨i,j⟩ := p
      change (a,b) = (j,i) at hl
      change (a,b) = (i,j) at hr
      simp [caseA] at hc
      exact hc (congrArg Prod.fst (hr.symm.trans hl))
    | inr _ => simp [isHardIn] at hn

private theorem decode_out (D : FieldData) (y : OutRegNonHard D) :
    (if (outKey D y).1.1 && (outKey D y).1.2 0 then
      match (outKey D y).2.2.val.1 with
      | .inl (a,_) => (Sum.inl a : D.Irr)
      | _ => (outKey D y).2.2.val.2.1
    else (outKey D y).2.2.val.2.1) = y.val.2.1 := by
  rcases y with ⟨⟨l,μ,r⟩,hn⟩
  cases l with
  | inl ab =>
    rcases ab with ⟨a,b⟩
    by_cases hab : a=b <;> cases r <;> cases μ <;> simp [outKey, baseOut, isDet, caseA, outBit, hab] <;> split_ifs <;> simp_all
  | inr γ => cases r <;> cases μ <;> simp [outKey, baseOut, isDet, caseA, outBit]
private theorem outKey_inj (D : FieldData) : Function.Injective (outKey D) := by
  intro y z he
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg (fun k : Mid D => k.2.2.val.1) he
  · rw [← decode_out D y, he, decode_out]
  · exact congrArg (fun k : Mid D => k.2.2.val.2.2) he

private def workPhase (D : FieldData) (a : D.Lab × Option D.Lab) := Dgate D a.1 a.2 a.2
private theorem framedDgate (D : FieldData) :
    frameMat (A := Bool × Qubits 1) (frameMatRight (B := OutRegNonHard D) (subMat (Dgate D))) =
      Matrix.diagonal (fun i : Mid D => workPhase D i.2.1) := by
  ext ⟨a,⟨g,c⟩,x⟩ ⟨b,⟨h,d⟩,y⟩
  by_cases ha : a=b <;> by_cases hg : g=h <;> by_cases hc : c=d <;> by_cases hx : x=y <;>
    simp [frameMat, frameMatRight, subMat, Dgate, workPhase, Matrix.diagonal_apply, ha,hg,hc,hx]

private theorem local_source (D : FieldData) (z : Mid D) (x : InRegNonHard D) :
    (localGate D * source D) z x = workPhase D z.2.1 *
      (if z.2 = (inKey D x).2 then ctrlMat 1 (rot D) z.1 (inKey D x).1 else 0) * sign D x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (inKey D x)]
  · rw [localGate, framedDgate D, Matrix.diagonal_mul]
    simp [source, frameMatRight]
  · intro j _ hj
    simp [source, hj]
  · simp

private theorem bit_eta (b : Qubits 1) : (fun _ : Fin 1 => b 0) = b := by
  funext i; have hi : i=0 := Subsingleton.elim _ _; rw [hi]

private theorem noncase_outKey (D : FieldData) (x : InRegNonHard D)
    (hc : caseA D x.1.1.1 x.1.1.2.2.2 = false) :
    outKey D (inKey D x).2.2 = inKey D x := by
  have hd : isDet D x.1.1.1 (baseIrr D x.1.1.1 x.1.1.2.2.2) x.1.1.2.2.2 = false := by
    rcases x with ⟨⟨⟨l,k,w,r⟩,v⟩,hn⟩
    cases l <;> cases r <;> simp_all [isDet, caseA] <;> split <;> simp_all
  simp [outKey, midFor, outBit, baseOut, hd, hc, noncase_bit D x hc]

private theorem caseA_realize (D : FieldData) (x : InRegNonHard D) (b : Qubits 1)
    (hc : caseA D x.1.1.1 x.1.1.2.2.2 = true) :
    ∃ y, outKey D y = midFor D x b := by
  rcases x with ⟨⟨⟨l,k,w,r⟩,v⟩,hn⟩
  cases l with
  | inr _ => simp [caseA] at hc
  | inl ab =>
    rcases ab with ⟨a,d⟩
    cases r with
    | inr _ => simp [caseA] at hc
    | inl e =>
      have he : a=d := by simpa [caseA] using hc
      subst d
      by_cases hb : b 0 = true
      · refine ⟨⟨(.inl (a,a), .inl a, .inl e),rfl⟩, ?_⟩
        have he : (fun _ : Fin 1 => true) = b := by simpa [hb] using bit_eta b
        simp [outKey, midFor, outBit, baseOut, baseIrr, caseA, isDet, he]
      · refine ⟨⟨(.inl (a,a), .inr (.inl a), .inl e),rfl⟩, ?_⟩
        have he : (fun _ : Fin 1 => false) = b := by simpa [Bool.eq_false_iff.mpr hb] using bit_eta b
        simp [outKey, midFor, outBit, baseOut, baseIrr, caseA, isDet, he]

private theorem supported (D : FieldData) (z : Mid D) (x : InRegNonHard D)
    (hz : ∀ y, outKey D y ≠ z) : (localGate D * source D) z x = 0 := by
  rw [local_source]
  by_cases h2 : z.2 = (inKey D x).2
  · rw [if_pos h2]
    by_cases h1 : z.1.1 = (inKey D x).1.1
    · simp only [ctrlMat, Matrix.of_apply, if_pos h1]
      cases hc : (inKey D x).1.1
      · simp only [Bool.false_eq_true, if_false, Matrix.one_apply]
        rw [if_neg ?_, mul_zero, zero_mul]
        intro he
        apply hz ((inKey D x).2.2)
        rw [noncase_outKey D x hc]
        exact (Prod.ext (Prod.ext h1 he) h2).symm
      · obtain ⟨y, hy⟩ := caseA_realize D x z.1.2 hc
        exact ((hz y) (hy.trans (Prod.ext (Prod.ext h1.symm rfl) h2.symm))).elim
    · simp [ctrlMat, h1]
  · simp [h2]

private theorem target_formula (D : FieldData) (hq : 2 < D.q) (y : OutRegNonHard D) (x : InRegNonHard D) :
    let l := x.1.1.1
    let r := x.1.1.2.2.2
    (totalA D).submatrix Subtype.val Subtype.val y x =
      if y.1.1=l ∧ y.1.2.2=r then sign D x *
        (if caseA D l r then
          match y.1.2.1 with
          | .inr (.inl a) => if l=.inl (a,a) then rot D (fun _ => false) (fun _ => x.1.1.2.2.1) else 0
          | .inl a => if l=.inl (a,a) then rot D (fun _ => true) (fun _ => x.1.1.2.2.1) else 0
          | _ => 0
         else if y.1.2.1 = baseIrr D l r then workPhase D (arg D l r) else 0)
      else 0 := totalA_nonhard_entry D hq y x

private theorem isDet_off (D : FieldData) {l r : D.BIrr} (μ : D.Irr) (h : caseA D l r = false) :
    isDet D l μ r = false := by
  cases l with
  | inr _ => cases μ <;> simp [isDet]
  | inl ab =>
    rcases ab with ⟨a,b⟩
    cases r <;> cases μ <;> simp_all [caseA, isDet]

private theorem read_entry (D : FieldData) (hq : 2 < D.q) (y : OutRegNonHard D) (x : InRegNonHard D) :
    (localGate D * source D) (outKey D y) x = (totalA D).submatrix Subtype.val Subtype.val y x := by
  rw [local_source, target_formula D hq]
  by_cases same : y.1.1=x.1.1.1 ∧ y.1.2.2=x.1.1.2.2.2
  · rw [if_pos same]
    by_cases hc : caseA D x.1.1.1 x.1.1.2.2.2 = true
    · rcases x with ⟨⟨⟨l,k,w,r⟩,v⟩,hn⟩
      rcases y with ⟨⟨l',μ,r'⟩,hy⟩
      change l'=l ∧ r'=r at same
      rcases same with ⟨rfl,rfl⟩
      cases l' with
      | inr _ => simp [caseA] at hc
      | inl ab =>
        rcases ab with ⟨a,b⟩
        cases r' with
        | inr _ => simp [caseA] at hc
        | inl e =>
          have he : a=b := by simpa [caseA] using hc
          subst b
          rcases μ with m | m | m
          · by_cases hm : m=a
            · subst m
              simp [outKey, midFor, outBit, baseOut, baseIrr, isDet, caseA, arg,
                ctrlMat, workPhase, Dgate, mul_comm]
            · simp [outKey, midFor, outBit, baseOut, baseIrr, isDet, caseA, arg,
                workPhase, Dgate, hm, Ne.symm hm]
          · by_cases hm : m=a
            · subst m
              simp [outKey, midFor, outBit, baseOut, baseIrr, isDet, caseA, arg,
                ctrlMat, workPhase, Dgate, mul_comm]
            · simp [outKey, midFor, outBit, baseOut, baseIrr, isDet, caseA, arg,
                workPhase, Dgate, hm, Ne.symm hm, Subtype.ext_iff]
          · simp [outKey, midFor, outBit, baseOut, baseIrr, isDet, caseA, arg,
                workPhase, Dgate, Subtype.ext_iff]
    · have hcf := Bool.eq_false_iff.mpr hc
      have hd := isDet_off D y.1.2.1 hcf
      have hb := noncase_bit D x hcf
      simp only [outKey, midFor, outBit, baseOut, same.1, same.2, hd, hcf, hb, Bool.false_eq_true, if_false,
        ctrlMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, true_and, Subtype.ext_iff]
      split_ifs <;> simp_all [mul_comm]
  · rw [if_neg same]
    have hpay : (outKey D y).2 ≠ (inKey D x).2 := fun he =>
      same ⟨congrArg (fun a : (D.Lab × Option D.Lab) × OutRegNonHard D => a.2.val.1) he,
        congrArg (fun a : (D.Lab × Option D.Lab) × OutRegNonHard D => a.2.val.2.2) he⟩
    simp [hpay]

-- Frame and Gram computations adapted from dmitry’s Prove2Me Mackey encoder submission.
private theorem isometry_mul {X M Y : Type} [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype Y]
    {A : Matrix M X ℂ} {B : Matrix Y M ℂ}
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1) :
    (B * A).conjTranspose * (B * A) = 1 := by
  calc (B * A).conjTranspose * (B * A)
      = A.conjTranspose * B.conjTranspose * (B * A) := by rw [Matrix.conjTranspose_mul]
    _ = A.conjTranspose * ((B.conjTranspose * B) * A) := by simp only [Matrix.mul_assoc]
    _ = A.conjTranspose * ((1 : Matrix M M ℂ) * A) := by rw [hB]
    _ = A.conjTranspose * A := by rw [Matrix.one_mul]
    _ = 1 := hA

private theorem frameMat_iso {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hΦ : Φ.conjTranspose * Φ = 1) :
    (frameMat (A := A) Φ).conjTranspose * frameMat (A := A) Φ = 1 := by
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, frameMat,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · have hm := congrFun (congrFun hΦ x₁) x₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hm
    · intro a _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  · simp [ha, Ne.symm ha]

private theorem frameMatRight_iso {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype B]
    [DecidableEq B] (Φ : Matrix Y X ℂ) (hΦ : Φ.conjTranspose * Φ = 1) :
    (frameMatRight (B := B) Φ).conjTranspose * frameMatRight (B := B) Φ = 1 := by
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, frameMatRight,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_comm]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Finset.sum_eq_single b₁]
    · have hm := congrFun (congrFun hΦ x₁) x₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hm
    · intro b _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ b₁) h
  · simp [hb, Ne.symm hb]


-- The two-dimensional rotation calculation follows dmitry’s stage-23 proof.
private theorem sum_qubits1 {α : Type*} [AddCommMonoid α] (f : Qubits 1 → α) :
    ∑ q : Qubits 1, f q = f (fun _ => false) + f (fun _ => true) := by
  let e : Qubits 1 ≃ Bool := ⟨fun q => q 0, fun b _ => b,
    fun q => by funext i; fin_cases i; rfl, fun _ => rfl⟩
  rw [Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun q => by
    dsimp [e]; congr 1; funext i; fin_cases i; rfl)]
  rw [Fintype.sum_bool, add_comm]

private theorem qubits1_cases (q : Qubits 1) : q = (fun _ => false) ∨ q = (fun _ => true) := by
  cases h : q 0
  · left; funext i; fin_cases i; exact h
  · right; funext i; fin_cases i; exact h

private theorem rot_unitary (D : FieldData) : rot D ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply, sum_qubits1]
  have hq : (0 : ℝ) < (D.q : ℝ) + 1 := by positivity
  have hc2 : (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1))) ^ 2 = (D.q : ℝ) / ((D.q : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  have hs2 : (Real.sqrt (1 / ((D.q : ℝ) + 1))) ^ 2 = 1 / ((D.q : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  rcases qubits1_cases i with rfl | rfl <;> rcases qubits1_cases j with rfl | rfl <;>
    simp only [rot, Matrix.of_apply, map_neg, Complex.conj_ofReal]
  · simp only [↓reduceIte]
    norm_cast
    push_cast
    nlinarith [hc2, hs2, show (D.q : ℝ) / ((D.q : ℝ) + 1) + 1 / ((D.q : ℝ) + 1) = 1 by
      field_simp [hq.ne']]
  · rw [if_neg (fun h => by simpa using congrFun h 0)]; ring
  · rw [if_neg (fun h => by simpa using congrFun h 0)]; ring
  · simp only [↓reduceIte]
    norm_cast
    push_cast
    nlinarith [hc2, hs2, show (D.q : ℝ) / ((D.q : ℝ) + 1) + 1 / ((D.q : ℝ) + 1) = 1 by
      field_simp [hq.ne']]


private theorem norm_action_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]


private theorem subMat_iso {G X : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (U : G → Matrix X X ℂ) (hu : ∀ g, (U g).conjTranspose * U g = 1) :
    (subMat U).conjTranspose * subMat U = 1 := by
  ext ⟨g,x⟩ ⟨h,y⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subMat, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases he : g=h
  · subst h
    rw [Finset.sum_eq_single g]
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        using congrFun (congrFun (hu g) x) y
    · intro i _ hi
      simp [hi]
    · simp
  · simp [he, Ne.symm he]

private theorem local_iso (D : FieldData) (hq : 2 < D.q) :
    (localGate D).conjTranspose * localGate D = 1 := by
  have hc : ctrlMat 1 (rot D) = subMat (fun b : Bool => if b then rot D else 1) := by
    ext ⟨b,i⟩ ⟨c,j⟩
    by_cases h : b=c <;> cases c <;> simp [ctrlMat,subMat,h]
  have hrot : (ctrlMat 1 (rot D)).conjTranspose * ctrlMat 1 (rot D) = 1 := by
    rw [hc]
    convert! subMat_iso (fun b : Bool => if b then rot D else 1) (by
      intro b
      cases b
      · simp
      · exact Matrix.mem_unitaryGroup_iff'.mp (rot_unitary D)) using 1
  have hd := subMat_iso (Dgate D) (fun g => (canonMbr_Rfix_valid D hq g).2.2.2.1)
  have hright := frameMatRight_iso (B := OutRegNonHard D) _ hd
  apply isometry_mul
  · convert! frameMatRight_iso (B := (D.Lab × Option D.Lab) × OutRegNonHard D) _ hrot using 1
    ext i j
    simp [Matrix.one_apply]
  · convert! frameMat_iso (A := Bool × Qubits 1) _ hright using 1
    ext i j
    simp [Matrix.one_apply]

private theorem source_iso (D : FieldData) : (source D).conjTranspose * source D = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, source, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (inKey D x)]
  · by_cases h : x=y
    · subst y
      simp only [ite_true]
      cases hb : negative D x <;> simp [sign,hb]
    · simp [h, (inKey_inj D).ne h]
  · intro i _ hi
    simp [hi]
  · simp

private theorem restrict_iso {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] (M : Matrix Z X ℂ) (g : Y → Z) (hg : Function.Injective g)
    (hs : ∀ z x, (∀ y, g y ≠ z) → M z x = 0) (hm : M.conjTranspose * M = 1) :
    (M.submatrix g id).conjTranspose * M.submatrix g id = 1 := by
  classical
  ext x y
  have hentry := congrFun (congrFun hm x) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at hentry ⊢
  rw [← hentry]
  let f := fun z => star (M z x) * M z y
  change ∑ i, f (g i) = ∑ z, f z
  calc
    _ = ∑ z ∈ Finset.univ.image g, f z := (Finset.sum_image (fun _ _ _ _ h => hg h)).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro z _ hz
      have hout : ∀ i, g i ≠ z := by simpa using hz
      simp [f,hs z x hout])

end NonhardAssembly

open NonhardAssembly in
theorem solution : UniformlyImplementsOn (fun D => 2 < D.q) (fun D (x : InRegNonHard D) => inCodeA D x.1)
    (fun D (y : OutRegNonHard D) => outCodeA D y.1) (fun D => (totalA D).submatrix Subtype.val Subtype.val) := by
  classical
  let allGates := fun D => localGate D * source D
  have hfull := uniformlyImplementsOn_seq stage1 stage23 (fun D _ => norm_action_of_iso _ (source_iso D))
  have hmid := uniformlyImplementsOn_restrict (fun D => @id (InRegNonHard D)) outKey hfull
    (fun _ _ => Function.injective_id) (fun D _ => outKey_inj D) (fun D _ x z hz => supported D z x hz)
  have hout := uniformlyImplementsOn_restrict (fun D => @id (OutRegNonHard D)) outKey stage4
    (fun _ _ => Function.injective_id) (fun D _ => outKey_inj D) (by
      intro D _ y z hz
      simp [permMat, Ne.symm (hz y)])
  have hident := uniformlyImplementsOn_eq (Φ' := fun D => (1 : Matrix (OutRegNonHard D) (OutRegNonHard D) ℂ)) hout (by
    intro D _
    ext y x
    simp [permMat, Matrix.one_apply, (outKey_inj D).eq_iff])
  have hback := uniformlyImplementsOn_adjoint hident (by intro D _; constructor <;> simp <;> ext i j <;> simp [Matrix.one_apply])
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_seq hmid hback (by
    intro D hq
    apply norm_action_of_iso
    exact restrict_iso (allGates D) (outKey D) (outKey_inj D) (supported D)
      (isometry_mul (source_iso D) (local_iso D hq))))
  intro D hq
  simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  ext y x
  exact read_entry D hq y x
