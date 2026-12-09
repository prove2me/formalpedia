-- Prove2me | solution 1 for DynApproxIdx.Main.unsigned_compare_ram_block
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:42:01.195175+00:00
-- url     : https://prove2.me/submissions/57e3087d-70af-4f27-af55-3a62db9bcf16

import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare

open DynBrooks DynApproxIdx.Main

/-- Subtraction tests unsigned order when the two unsigned words are in the same half. -/
private theorem difference_sign {w : ℕ} (a b : BitVec w) (h : a.msb = b.msb) :
    (a-b).msb = decide (a.toNat < b.toNat) := by
  cases w with
  | zero =>
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    simp [ha,hb]
  | succ n =>
    have ha := a.toNat_lt_twoPow_of_le (Nat.le_refl _)
    have hb := b.toNat_lt_twoPow_of_le (Nat.le_refl _)
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at h
    rw [BitVec.msb_eq_decide, decide_eq_decide]
    by_cases hlt : a.toNat < b.toNat
    · have hlt' : a < b := hlt
      rw [BitVec.toNat_sub_of_lt hlt']
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; omega
      rw [BitVec.toNat_sub_of_le hge]
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega

/-- Positive-time states differ only in the scratch word and program counter. -/
private def reached {w : ℕ} (c : Config w) (scratch loc : ℕ) (v : BitVec w) : Config w :=
  {c.assign scratch v with pc := loc}

@[simp] private theorem reached_assign {w : ℕ} (c : Config w) (s l : ℕ) (u v : BitVec w) :
    (reached c s l u).assign s v = reached c s (l+1) v := by
  simp [reached,Config.assign,Function.update_idem]

private theorem reached_cells {w : ℕ} (c : Config w) (s l : ℕ) (v : BitVec w) :
    usedCells (reached c s l v) ≤ usedCells c + 1 := by
  let S := {i : ℕ | c.mem i ≠ 0}
  have sub : {i : ℕ | (reached c s l v).mem i ≠ 0} ⊆ insert s S := by
    intro i hi
    by_cases he : i = s
    · exact Or.inl he
    · exact Or.inr (by simpa [S,reached,Config.assign,Function.update_of_ne he] using hi)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private theorem next {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P η c (t+1) = step P η (run P η c t) :=
  Function.iterate_succ_apply' _ _ _

private def Interior {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w)
    (s entry t : ℕ) : Prop :=
  ∃ i < 7, ∃ v, run P η c t = reached c s (entry+i) v

@[simp] private theorem reached_pc {w : ℕ} (c : Config w) (s l : ℕ) (u : BitVec w) :
    (reached c s l u).pc = l := rfl

@[simp] private theorem reached_mem {w : ℕ} (c : Config w) (s l : ℕ) (u : BitVec w) :
    (reached c s l u).mem s = u := by simp [reached,Config.assign]

@[simp] private theorem reached_mem_other {w : ℕ} (c : Config w) (s l i : ℕ)
    (u : BitVec w) (h : i ≠ s) : (reached c s l u).mem i = c.mem i := by
  simp [reached,Config.assign,Function.update_of_ne h]

@[simp] private theorem reached_jump {w : ℕ} (c : Config w) (s l l' : ℕ) (u : BitVec w) :
    {reached c s l u with pc := l'} = reached c s l' u := rfl

theorem solution : UnsignedCompareSpec := by
  intro P entry x y scratch less ge block hx hy w η c hpc
  let X := c.mem x
  let Y := c.mem y
  let Z := X ^^^ Y
  let D := X - Y
  let target := if X.toNat < Y.toNat then less else ge
  suffices route : ∃ t, 3 ≤ t ∧ t ≤ 5 ∧
      (∃ v, run P η c t = reached c scratch target v) ∧
      ∀ z, 0 < z → z < t → Interior P η c scratch entry z by
    obtain ⟨t,tlo,thi,⟨v,atExit⟩,inside⟩ := route
    refine ⟨t,tlo,thi,by rw [atExit]; rfl,?_,?_⟩
    · intro z hz
      by_cases zero : z = 0
      · subst z
        change entry ≤ c.pc ∧ c.pc < entry+7
        omega
      obtain ⟨i,hi,_,h⟩ := inside z (by omega) hz
      rw [h,reached_pc]
      omega
    · intro z hz
      by_cases zero : z = 0
      · subst z
        simp [run]
      obtain ⟨pc,u,he⟩ : ∃ pc u, run P η c z = reached c scratch pc u := by
        by_cases last : z = t
        · exact ⟨target,v,last ▸ atExit⟩
        · obtain ⟨i,_,u,h⟩ := inside z (by omega) (by omega)
          exact ⟨entry+i,u,h⟩
      dsimp only
      rw [he]
      exact ⟨fun i hi => reached_mem_other _ _ _ _ _ hi,rfl,rfl,rfl,
        by simp [reached,Config.assign,zero],reached_cells _ _ _ _⟩

  have i0 : P[entry]? = some (.bxor scratch x y) := by
    simpa [unsignedCompareBlock] using block 0 (by decide)
  have i1 : P[entry+1]? = some (.bltz scratch (entry+5)) := by
    simpa [unsignedCompareBlock] using block 1 (by decide)
  have i2 : P[entry+2]? = some (.sub scratch x y) := by
    simpa [unsignedCompareBlock] using block 2 (by decide)
  have i3 : P[entry+3]? = some (.bltz scratch less) := by
    simpa [unsignedCompareBlock] using block 3 (by decide)
  have i4 : P[entry+4]? = some (.jmp ge) := by
    simpa [unsignedCompareBlock] using block 4 (by decide)
  have i5 : P[entry+5]? = some (.bltz x ge) := by
    simpa [unsignedCompareBlock] using block 5 (by decide)
  have i6 : P[entry+6]? = some (.jmp less) := by
    simpa [unsignedCompareBlock] using block 6 (by decide)

  have r1 : run P η c 1 = reached c scratch (entry+1) Z := by
    change step P η c = _
    simp [step,hpc,i0,reached,Config.assign,Z,X,Y]
  have in1 : Interior P η c scratch entry 1 := ⟨1,by decide,_,r1⟩
  by_cases same : X.msb = Y.msb
  · have sign : Z.msb = false := by simp [Z,same]
    have r2 : run P η c 2 = reached c scratch (entry+2) Z := by
      rw [next P η c 1,r1]
      simp [step,i1,sign]
    have in2 : Interior P η c scratch entry 2 := ⟨2,by decide,_,r2⟩
    have r3 : run P η c 3 = reached c scratch (entry+3) D := by
      rw [next P η c 2,r2]
      simp [step,i2,hx,hy,D,X,Y]
    have in3 : Interior P η c scratch entry 3 := ⟨3,by decide,_,r3⟩
    have signD : D.msb = decide (X.toNat < Y.toNat) := difference_sign X Y same
    by_cases small : X.toNat < Y.toNat
    · have r4 : run P η c 4 = reached c scratch target D := by
        rw [next P η c 3,r3]
        simp [step,i3,signD,small,target]
      refine ⟨4,by decide,by decide,⟨_,r4⟩,?_⟩
      intro z lo hi
      interval_cases z <;> assumption
    · have r4 : run P η c 4 = reached c scratch (entry+4) D := by
        rw [next P η c 3,r3]
        simp [step,i3,signD,small]
      have in4 : Interior P η c scratch entry 4 := ⟨4,by decide,_,r4⟩
      have r5 : run P η c 5 = reached c scratch target D := by
        rw [next P η c 4,r4]
        simp [step,i4,target,small]
      refine ⟨5,by decide,by decide,⟨_,r5⟩,?_⟩
      intro z lo hi
      interval_cases z <;> assumption
  · have sign : Z.msb = true := by
      change (X ^^^ Y).msb = true
      rw [BitVec.msb_xor]
      cases ha : X.msb <;> cases hb : Y.msb <;> simp_all
    have r2 : run P η c 2 = reached c scratch (entry+5) Z := by
      rw [next P η c 1,r1]
      simp [step,i1,sign]
    have in2 : Interior P η c scratch entry 2 := ⟨5,by decide,_,r2⟩
    have order : decide (X.toNat < Y.toNat) = Y.msb :=
      BitVec.ult_eq_msb_of_msb_neq same
    cases high : X.msb with
    | true =>
      have ylow : Y.msb = false := by cases h : Y.msb <;> simp_all
      have geq : ¬ X.toNat < Y.toNat := by simpa [ylow] using order
      have r3 : run P η c 3 = reached c scratch target Z := by
        rw [next P η c 2,r2]
        simp [step,i5,hx,show (c.mem x).msb = true from high,target,geq]
      refine ⟨3,by decide,by decide,⟨_,r3⟩,?_⟩
      intro z lo hi
      interval_cases z <;> assumption
    | false =>
      have yhigh : Y.msb = true := by cases h : Y.msb <;> simp_all
      have small : X.toNat < Y.toNat := by simpa [yhigh] using order
      have r3 : run P η c 3 = reached c scratch (entry+6) Z := by
        rw [next P η c 2,r2]
        simp [step,i5,hx,show (c.mem x).msb = false from high]
      have in3 : Interior P η c scratch entry 3 := ⟨6,by decide,_,r3⟩
      have r4 : run P η c 4 = reached c scratch target Z := by
        rw [next P η c 3,r3]
        simp [step,i6,target,small]
      refine ⟨4,by decide,by decide,⟨_,r4⟩,?_⟩
      intro z lo hi
      interval_cases z <;> assumption
