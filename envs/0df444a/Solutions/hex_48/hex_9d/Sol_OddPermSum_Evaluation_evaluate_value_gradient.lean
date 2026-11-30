-- Prove2me | solution 1 for OddPermSum.Evaluation.evaluate_value_gradient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:26:54.466811+00:00
-- url     : https://prove2.me/submissions/680aa27b-9129-493e-b098-877bd38a66b5

import Definitions.hex_17.hex_ef.Def_OPS716_Pipe
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

section
variable {F : Type*}

def seqs : List (AlgebraicProgram F) → AlgebraicProgram F
  | [] => .skip
  | [p] => p
  | p :: ps => .sequence p (seqs ps)

def Lt (v : ℕ) : IndexExpr := .literal v
def rI (κ : ℕ) : IndexExpr := IE.ri (.literal κ) (.literal 0)
def sI (κ : ℕ) (e : IndexExpr) : AlgebraicProgram F := .setIndex (IE.ia (.literal κ) (.literal 0)) e

@[simp] theorem eval_Lt (n : ℕ) (r : ℕ → ℕ) (v : ℕ) : (Lt v).eval n r = v := rfl
@[simp] theorem eval_rI (n : ℕ) (r : ℕ → ℕ) (κ : ℕ) : (rI κ).eval n r = r (iaddr κ 0) := by
  simp [rI, IndexExpr.eval]
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem Runs.seqs_cons (p : AlgebraicProgram F) (ps : List (AlgebraicProgram F)) (hps : ps ≠ [])
    {s t u : MachineState F} (h1 : Runs n inp p s t) (h2 : Runs n inp (seqs ps) t u) :
    Runs n inp (seqs (p :: ps)) s u := by
  cases ps with
  | nil => exact absurd rfl hps
  | cons q qs => exact Runs.seq h1 h2

theorem runs_sI (κ : ℕ) (e : IndexExpr) (s : MachineState F) :
    Runs n inp (sI κ e) s (setArr s κ 0 (e.eval n s.indices)) := by
  have := runs_setI (n := n) (inp := inp) (.literal κ) (.literal 0) e s
  simp only [IndexExpr.eval] at this; exact this

theorem stab_rI {K : ℕ → Prop} {r0 : ℕ → ℕ} (κ : ℕ) (h : ¬ K κ) : Stab K n r0 (rI κ) :=
  Stab.ri h (Stab.lit 0)

def compl (krows kcr kcnt kfnd : ℕ) (rE NE : IndexExpr) (w : ℕ) : AlgebraicProgram F :=
  seqs [sI kcnt (Lt 0),
    forLoop w NE (seqs [sI kfnd (Lt 0),
      forLoop (w+1) rE (.branch (.equal (IE.ri (.literal krows) (ci (w+1))) (ci w)) (sI kfnd (Lt 1)) .skip),
      .branch (.equal (rI kfnd) (Lt 0))
        (seqs [.setIndex (IE.ia (.literal kcr) (rI kcnt)) (ci w), sI kcnt (.add (rI kcnt) (Lt 1))])
        .skip])]

theorem eval_ci (w : ℕ) (r : ℕ → ℕ) : (ci w).eval n r = r (iaddr w 0) := by
  simp [ci, IndexExpr.eval]

def Unm (rows : ℕ → ℕ) (R i : ℕ) : Prop := ∀ a < R, rows a ≠ i

open Classical in
theorem compl_spec (krows kcr kcnt kfnd : ℕ) (rE NE : IndexExpr) (w : ℕ) (s : MachineState F)
    (hkeys : [krows, kcr, kcnt, kfnd, w, w+1].Nodup) (hctr : KCTR ∉ [kcr, kcnt, kfnd, w, w+1])
    (hR : Stab (fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1) n s.indices rE)
    (hN : Stab (fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1) n s.indices NE) :
    ∃ t, Runs n inp (compl krows kcr kcnt kfnd rE NE w) s t ∧
      arr t kcnt 0 = ((range (NE.eval n s.indices)).filter
        (Unm (arr s krows) (rE.eval n s.indices))).card ∧
      (∀ b < arr t kcnt 0, arr t kcr b < NE.eval n s.indices ∧
        Unm (arr s krows) (rE.eval n s.indices) (arr t kcr b)) ∧
      (∀ b b', b < b' → b' < arr t kcnt 0 → arr t kcr b < arr t kcr b') ∧
      (∀ i < NE.eval n s.indices, Unm (arr s krows) (rE.eval n s.indices) i →
        ∃ b < arr t kcnt 0, arr t kcr b = i) ∧
      t.registers = s.registers ∧
      AgreeI (fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1) t.indices s.indices ∧
      t.outputs = s.outputs ∧ t.cost = s.cost := by
  classical
  set K : ℕ → Prop := fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1 with hK
  set R := rE.eval n s.indices
  set N := NE.eval n s.indices
  set rows := arr s krows
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hkeys
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15, -⟩ := hkeys
  have hkr : ¬ K krows := by simp only [hK]; omega

  have r1 := runs_sI (n := n) (inp := inp) kcnt (Lt 0) s
  set s1 := setArr s kcnt 0 0
  have hs1 : AgreeI K s1.indices s.indices := agreeI_setArr _ _ _ _ K (by simp [hK])
  let Inv : ℕ → MachineState F → Prop := fun i u =>
    u.registers = s.registers ∧ u.outputs = s.outputs ∧ u.cost = s.cost ∧
    AgreeI K u.indices s.indices ∧
    arr u kcnt 0 = ((range i).filter (Unm rows R)).card ∧
    (∀ b < arr u kcnt 0, arr u kcr b < i ∧ Unm rows R (arr u kcr b)) ∧
    (∀ b b', b < b' → b' < arr u kcnt 0 → arr u kcr b < arr u kcr b') ∧
    (∀ i' < i, Unm rows R i' → ∃ b < arr u kcnt 0, arr u kcr b = i')
  have hstable : ∀ k u x v, Inv k u → Inv k (setArr u w x v) := by
    intro k u x v ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    have e1 : ∀ i, arr (setArr u w x v) kcnt i = arr u kcnt i := by
      intro i; simp [arr_setArr]; intro h; omega
    have e2 : ∀ i, arr (setArr u w x v) kcr i = arr u kcr i := by
      intro i; simp [arr_setArr]; intro h; omega
    refine ⟨q1, q2, by simpa using q3, (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4 (fun _ h => h),
      ?_, ?_, ?_, ?_⟩ <;> simp only [e1, e2] <;> assumption
  have h0 : Inv 0 s1 := by
    refine ⟨rfl, rfl, rfl, hs1, by simp [s1], ?_, ?_, ?_⟩
    · intro b hb; simp [s1] at hb
    · intro b b' _ hb'; simp [s1] at hb'
    · intro i' hi'; omega
  have hNs1 : NE.eval n s1.indices = N := hN _ hs1
  obtain ⟨t, ht, hInv⟩ := for1_gen (n := n) (inp := inp) w NE
    (seqs [sI kfnd (Lt 0), forLoop (w+1) rE (.branch (.equal (IE.ri (.literal krows) (ci (w+1))) (ci w)) (sI kfnd (Lt 1)) .skip),
      .branch (.equal (rI kfnd) (Lt 0))
        (seqs [.setIndex (IE.ia (.literal kcr) (rI kcnt)) (ci w), sI kcnt (.add (rI kcnt) (Lt 1))])
        .skip]) s1 Inv hstable h0 (by
    intro i hi u hu hu0 hu1
    rw [hNs1] at hi hu1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hu

    have ra := runs_sI (n := n) (inp := inp) kfnd (Lt 0) u
    set u1 := setArr u kfnd 0 0
    have hu1A : AgreeI K u1.indices s.indices :=
      (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4 (fun _ h => h)
    have hRu1 : rE.eval n u1.indices = R := hR _ hu1A

    let J : ℕ → MachineState F → Prop := fun a v =>
      v.registers = s.registers ∧ v.outputs = s.outputs ∧ v.cost = s.cost ∧
      AgreeI (fun κ => κ = kfnd ∨ κ = w+1) v.indices u.indices ∧
      arr v kfnd 0 = (if ∃ a' < a, rows a' = i then 1 else 0)
    have hJs : ∀ k v x y, J k v → J k (setArr v (w+1) x y) := by
      intro k v x y ⟨p1, p2, p3, p4, p5⟩
      refine ⟨p1, p2, by simpa using p3, (agreeI_setArr _ _ _ _ _ (Or.inr rfl)).trans p4 (fun _ h => h), ?_⟩
      simp [arr_setArr, show kfnd ≠ w + 1 by omega]; exact p5
    have hJ0 : J 0 u1 := ⟨q1, q2, by rw [show u1.cost = u.cost from rfl]; exact q3, agreeI_setArr _ _ _ _ _ (Or.inl rfl), by simp [u1]⟩
    obtain ⟨v, hv, hJ⟩ := for1_gen (n := n) (inp := inp) (w+1) rE (.branch (.equal (IE.ri (.literal krows) (ci (w+1))) (ci w)) (sI kfnd (Lt 1)) .skip) u1 J hJs hJ0 (by
      intro a ha x hx hx0 hx1
      rw [hRu1] at ha
      obtain ⟨p1, p2, p3, p4, p5⟩ := hx
      have hxr : arr x krows a = rows a := by
        rw [show arr x krows a = arr u krows a from p4.arr krows (by omega) a]
        exact q4.arr krows hkr a
      have hxw : arr x w 0 = i := by
        rw [p4.arr w (by omega) 0]; exact hu0
      by_cases hra : rows a = i
      · have rr : Runs n inp (sI kfnd (Lt 1)) x (setArr x kfnd 0 1) := by
          have := runs_sI (n := n) (inp := inp) kfnd (Lt 1) x; simpa using this
        refine ⟨setArr x kfnd 0 1, Runs.branch_pos ?_ rr, ⟨p1, p2, by simpa using p3, ?_, ?_⟩,
          by simp [arr_setArr, show w + 1 ≠ kfnd by omega]; exact hx0,
          by simp [arr_setArr, show w + 1 ≠ kfnd by omega]; exact hx1⟩
        · simp only [IndexExpr.eval, IE.eval_ri, eval_ci]
          unfold arr at hxr hx0 hxw; rw [hx0, hxr, hxw]; simp [hra]
        · exact (agreeI_setArr _ _ _ _ _ (Or.inl rfl)).trans p4 (fun _ h => h)
        · simp [arr_setArr]
          exact ⟨a, le_refl _, hra⟩
      · refine ⟨x, Runs.branch_neg ?_ (Runs.skip _), ⟨p1, p2, p3, p4, ?_⟩, hx0, hx1⟩
        · simp only [IndexExpr.eval, IE.eval_ri, eval_ci]
          unfold arr at hxr hx0 hxw; rw [hx0, hxr, hxw]; simp [hra]
        · rw [p5]
          congr 1
          apply propext
          constructor
          · rintro ⟨a', ha', h'⟩; exact ⟨a', by omega, h'⟩
          · rintro ⟨a', ha', h'⟩
            refine ⟨a', ?_, h'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with h | h
            · exact h
            · subst h; exact absurd h' hra)
    rw [hRu1] at hJ
    obtain ⟨p1, p2, p3, p4, p5⟩ := hJ
    have hvcnt : arr v kcnt 0 = arr u kcnt 0 := p4.arr kcnt (by omega) 0
    have hvcr : ∀ b, arr v kcr b = arr u kcr b := fun b => p4.arr kcr (by omega) b
    have hvw0 : arr v w 0 = i := by rw [p4.arr w (by omega) 0]; exact hu0
    have hvw1 : arr v w 1 = N := by rw [p4.arr w (by omega) 1]; exact hu1
    have hvA : AgreeI K v.indices s.indices := p4.trans q4 (fun κ h => by
      rcases h with h | h <;> simp [hK, h])
    by_cases hunm : Unm rows R i
    ·
      have hnf : ¬ ∃ a' < R, rows a' = i := fun ⟨a', ha', h'⟩ => hunm a' ha' h'
      rw [if_neg hnf] at p5
      set c := arr v kcnt 0
      have rb1 := runs_setI (n := n) (inp := inp) (.literal kcr) (rI kcnt) (ci w) v
      simp only [IndexExpr.eval, eval_rI, eval_ci] at rb1
      have e1 : v.indices (iaddr kcnt 0) = c := rfl
      have e2 : v.indices (iaddr w 0) = i := hvw0
      rw [e1, e2] at rb1
      set v1 := setArr v kcr c i
      have rb2 := runs_sI (n := n) (inp := inp) kcnt (.add (rI kcnt) (Lt 1)) v1
      have e3 : (IndexExpr.add (rI kcnt) (Lt 1)).eval n v1.indices = c + 1 := by
        simp only [IndexExpr.eval, eval_rI, eval_Lt, v1, setArr_indices_eval]
        rw [Function.update_of_ne (by rw [Ne, iaddr_inj]; omega)]; rfl
      rw [e3] at rb2
      set v2 := setArr v1 kcnt 0 (c + 1)
      have hv2c : arr v2 kcnt 0 = c + 1 := by simp [v2]
      have hv2cr : ∀ b, arr v2 kcr b = if b = c then i else arr u kcr b := by
        intro b
        simp only [v2, v1, arr_setArr, show ¬ (kcr = kcnt) by omega, false_and, if_false, true_and]
        by_cases hb : b = c
        · simp [hb]
        · simp only [hb, if_false]; exact hvcr b
      refine ⟨v2, Runs.seq ra (Runs.seq hv (Runs.branch_pos ?_ (Runs.seq rb1 rb2))),
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [IndexExpr.eval, eval_rI, eval_Lt]; unfold arr at p5; rw [p5]; simp
      · show v.registers = s.registers; exact p1
      · show v.outputs = s.outputs; exact p2
      · show v.cost = s.cost; exact p3
      · exact (agreeI_setArr _ _ _ _ K (by simp [hK])).trans
          ((agreeI_setArr _ _ _ _ K (by simp [hK])).trans hvA (fun _ h => h)) (fun _ h => h)
      · rw [hv2c, Finset.range_add_one, Finset.filter_insert, if_pos hunm, Finset.card_insert_of_notMem]
        · rw [hvcnt, q5]
        · simp
      · intro b hb
        rw [hv2c] at hb
        rw [hv2cr b]
        by_cases hbc : b = c
        · simp [hbc]; exact hunm
        · simp only [hbc, if_false]
          have := q6 b (by rw [← hvcnt]; omega)
          exact ⟨by omega, this.2⟩
      · intro b b' hbb hb'
        rw [hv2c] at hb'
        rw [hv2cr b, hv2cr b']
        have hbc : b ≠ c := by omega
        simp only [hbc, if_false]
        by_cases hb'c : b' = c
        · simp only [hb'c, if_true]; exact (q6 b (by rw [← hvcnt]; omega)).1
        · simp only [hb'c, if_false]; exact q7 b b' hbb (by rw [← hvcnt]; omega)
      · intro i' hi' hu'
        rw [hv2c]
        by_cases hii : i' = i
        · exact ⟨c, by omega, by rw [hv2cr c]; simp [hii]⟩
        · obtain ⟨b, hb, hbe⟩ := q8 i' (by omega) hu'
          refine ⟨b, by rw [← hvcnt] at hb; omega, ?_⟩
          rw [hv2cr b]; have : b ≠ c := by rw [← hvcnt] at hb; omega
          simp [this, hbe]
      · simp only [v2, v1, arr_setArr, show ¬ (w = kcnt) by omega, show ¬ (w = kcr) by omega,
          false_and, if_false]; exact hvw0
      · simp only [v2, v1, arr_setArr, show ¬ (w = kcnt) by omega, show ¬ (w = kcr) by omega,
          false_and, if_false]; exact hvw1.trans hNs1.symm
    · have hf : ∃ a' < R, rows a' = i := by
        by_contra hc; exact hunm (fun a ha h => hc ⟨a, ha, h⟩)
      rw [if_pos hf] at p5
      refine ⟨v, Runs.seq ra (Runs.seq hv (Runs.branch_neg ?_ (Runs.skip _))),
        ⟨p1, p2, p3, hvA, ?_, ?_, ?_, ?_⟩, hvw0, hvw1.trans hNs1.symm⟩
      · simp only [IndexExpr.eval, eval_rI, eval_Lt]; unfold arr at p5; rw [p5]; simp
      · rw [hvcnt, q5, Finset.range_add_one, Finset.filter_insert, if_neg hunm]
      · intro b hb; rw [hvcr]; rw [hvcnt] at hb; exact ⟨by have := (q6 b hb).1; omega, (q6 b hb).2⟩
      · intro b b' hbb hb'; rw [hvcr, hvcr]; rw [hvcnt] at hb'; exact q7 b b' hbb hb'
      · intro i' hi' hu'
        have hne : i' ≠ i := fun h => hunm (h ▸ hu')
        obtain ⟨b, hb, hbe⟩ := q8 i' (by omega) hu'
        exact ⟨b, by rw [hvcnt]; exact hb, by rw [hvcr]; exact hbe⟩)
  rw [hNs1] at hInv
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hInv
  exact ⟨t, Runs.seqs_cons _ _ (by simp) r1 ht, q5, q6, q7, q8, q1, q4, q2, q3⟩

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

def KH : ℕ := 20
def KP2 : ℕ := 21
def KR : ℕ := 22
def KROWS : ℕ := 23
def KCOLS : ℕ := 24
def KK : ℕ := 25
def KCR : ℕ := 26
def KCC : ℕ := 27
def KCNT : ℕ := 28
def KFND : ℕ := 29
def KPK : ℕ := 30
def KNK : ℕ := 31
def KPA : ℕ := 32
def KCNT2 : ℕ := 33

def KA : ℕ := 20
def KM : ℕ := 22
def KPHI : ℕ := 23
def KG : ℕ := 24
def KACC : ℕ := 25
def KGACC : ℕ := 26
def KINV : ℕ := 27
def KDET : ℕ := 28
def KTMP : ℕ := 29
def KZ0 : ℕ := 30

def WE : ℕ := 62
def WB : ℕ := 82

section
variable {F : Type*} [Field F]

def bbody : AlgebraicProgram F := seqs [
  .constant (IE.fa (Lt KM) (IE.ri (Lt KCR) (ci WB)) (.add .dimension (ci WB))) 1,
  .constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (IE.ri (Lt KCC) (ci WB))) 1,
  .branch (.mod (.div (ci WE) (rI KPA)) (Lt 2))
    (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 1)
    (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 0),
  sI KPA (.mul (rI KPA) (Lt 2))]

def buildBorder : AlgebraicProgram F := seqs [
  mfill 74 (Lt KM) (rI KNK) (rI KNK) 0,
  mcopy 78 (Lt KM) (Lt KA) .dimension .dimension (Lt 0) (Lt 0) (Lt 0) (Lt 0),
  sI KPA (Lt 1),
  forLoop WB (rI KK) bbody]
end

def borderN {F : Type*} [Zero F] [One F] (n : ℕ) (A : ℕ → ℕ → F) (cr cc : ℕ → ℕ) (bit : ℕ → F)
    (a p q : ℕ) : F :=
  if p < n then (if q < n then A p q else if q - n < a ∧ p = cr (q - n) then 1 else 0)
  else (if q < n then (if p - n < a ∧ q = cc (p - n) then 1 else 0)
    else if p - n < a ∧ p = q then bit (p - n) else 0)

def bitF {F : Type*} [Zero F] [One F] (e b : ℕ) : F := if e.testBit b then 1 else 0

theorem testBit_iff_mod (e b : ℕ) : e.testBit b = true ↔ e / 2 ^ b % 2 ≠ 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]; omega

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

def bstep (u : MachineState F) (n : ℕ) : MachineState F :=
  let a := arr u WB 0
  setArr (setMat (setMat (setMat u KM (arr u KCR a) (n + a) 1) KM (n + a) (arr u KCC a) 1)
    KM (n + a) (n + a) (bitF (arr u WE 0) a)) KPA 0 (arr u KPA 0 * 2)

theorem bbody_runs (u : MachineState F) (hpa : arr u KPA 0 = 2 ^ arr u WB 0) :
    Runs n inp bbody u (bstep u n) := by
  have r1 := runs_const (n := n) (inp := inp) (Lt KM) (IE.ri (Lt KCR) (ci WB)) (.add .dimension (ci WB)) 1 u
  simp only [eval_Lt, IE.eval_ri, IndexExpr.eval, eval_ci] at r1
  set u1 := setMat u KM (u.indices (iaddr KCR (u.indices (iaddr WB 0)))) (n + u.indices (iaddr WB 0)) 1
  have r2 := runs_const (n := n) (inp := inp) (Lt KM) (.add .dimension (ci WB)) (IE.ri (Lt KCC) (ci WB)) 1 u1
  simp only [eval_Lt, IE.eval_ri, IndexExpr.eval, eval_ci] at r2
  set u2 := setMat u1 KM (n + u1.indices (iaddr WB 0)) (u1.indices (iaddr KCC (u1.indices (iaddr WB 0)))) 1
  have hb : ∀ v : F, Runs n inp (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) v) u2
      (setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) v) := by
    intro v
    have := runs_const (n := n) (inp := inp) (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB)) v u2
    simp only [eval_Lt, IndexExpr.eval, eval_ci] at this; exact this
  set u3 := setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) (bitF (arr u WE 0) (arr u WB 0) : F)
  have r3 : Runs n inp (.branch (.mod (.div (ci WE) (rI KPA)) (Lt 2))
      (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 1)
      (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 0)) u2 u3 := by
    have hc : (IndexExpr.mod (.div (ci WE) (rI KPA)) (Lt 2)).eval n u2.indices =
        arr u WE 0 / 2 ^ arr u WB 0 % 2 := by
      simp only [IndexExpr.eval, eval_ci, eval_rI, eval_Lt]
      rw [← hpa]; rfl
    by_cases hbit : (arr u WE 0).testBit (arr u WB 0) = true
    · have : (bitF (arr u WE 0) (arr u WB 0) : F) = 1 := by simp [bitF, hbit]
      rw [show u3 = setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) 1 by
        simp only [u3, this]]
      refine Runs.branch_pos ?_ (hb 1)
      rw [hc]; exact (testBit_iff_mod _ _).1 hbit
    · have : (bitF (arr u WE 0) (arr u WB 0) : F) = 0 := by simp [bitF, hbit]
      rw [show u3 = setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) 0 by
        simp only [u3, this]]
      refine Runs.branch_neg ?_ (hb 0)
      rw [hc]; by_contra h; exact hbit ((testBit_iff_mod _ _).2 h)
  have r4 := runs_sI (n := n) (inp := inp) KPA (.mul (rI KPA) (Lt 2)) u3
  have e : bstep u n = setArr u3 KPA 0 ((IndexExpr.mul (rI KPA) (Lt 2)).eval n u3.indices) := by
    simp only [bstep, u3, u2, u1, IndexExpr.eval, eval_rI, eval_Lt]
    rfl
  rw [e]
  exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 r4))

theorem borderN_succ {F : Type*} [Zero F] [One F] (n a : ℕ) (A : ℕ → ℕ → F) (cr cc : ℕ → ℕ) (bit : ℕ → F)
    (hcr : cr a < n) (hcc : cc a < n) (p q : ℕ) :
    (if p = n + a ∧ q = n + a then bit a else if p = n + a ∧ q = cc a then 1 else
      if p = cr a ∧ q = n + a then 1 else borderN n A cr cc bit a p q) =
    borderN n A cr cc bit (a + 1) p q := by
  by_cases hp : p = n + a
  · subst hp
    by_cases hq : q = n + a
    · subst hq; simp [borderN]
    · simp only [hq, and_false, if_false, true_and]
      by_cases hq2 : q = cc a
      · subst hq2; simp [borderN, hcc]
      · simp only [hq2, if_false, borderN, show ¬ n + a < n by omega, if_false, show n + a - n = a by omega]
        split_ifs <;> first | rfl | omega | simp_all
  · simp only [hp, false_and, if_false]
    by_cases hq : q = n + a
    · subst hq
      by_cases hp2 : p = cr a
      · subst hp2; simp [borderN, hcr]
      · simp only [hp2, false_and, if_false, borderN, show ¬ n + a < n by omega, show n + a - n = a by omega]
        split_ifs <;> first | rfl | omega | simp_all
    · simp only [hq, and_false, if_false, borderN]
      split_ifs <;> first | rfl | omega

omit [DecidableEq F] in
theorem bstep_eff (u : MachineState F) : Eff (· = KM) (· = KPA) u (bstep u n) := by
  unfold bstep
  refine Eff.mono ((((Eff.setMat _ _ _ _ _).trans (Eff.setMat _ _ _ _ _)).trans (Eff.setMat _ _ _ _ _)).trans
    (Eff.setArr _ _ _ _ (by decide))) ?_ ?_
  · intro κ h; rcases h with ((h|h)|h)|h <;> first | exact h | exact h.elim
  · intro κ h; rcases h with ((h|h)|h)|h <;> first | exact h | exact h.elim

def KIB (κ : ℕ) : Prop := κ = KPA ∨ κ = WB ∨ Kw 74 κ ∨ Kw 78 κ

theorem buildBorder_spec (s : MachineState F) (k : ℕ)
    (hNK : arr s KNK 0 = n + k) (hK : arr s KK 0 = k)
    (hcr : ∀ b < k, arr s KCR b < n) (hcc : ∀ b < k, arr s KCC b < n) :
    ∃ t, Runs n inp buildBorder s t ∧
      (∀ p q, p < n + k → q < n + k →
        mat t KM p q = borderN n (mat s KA) (arr s KCR) (arr s KCC) (bitF (arr s WE 0)) k p q) ∧
      Eff (· = KM) KIB s t ∧ t.cost = s.cost := by
  set A := mat s KA
  set cr := arr s KCR
  set cc := arr s KCC
  set bit : ℕ → F := bitF (arr s WE 0)

  obtain ⟨s1, r1, hm1, e1, c1⟩ := mfill_spec (n := n) (inp := inp) 74 (Lt KM) (rI KNK) (rI KNK) (0 : F) s
    (by norm_num) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl
      · exact Stab.lit _
      all_goals exact stab_rI _ (by simp [Kw, KNK]))
  simp only [eval_Lt, eval_rI] at hm1 e1

  obtain ⟨s2, r2, hm2, e2, c2⟩ := mcopy_spec (n := n) (inp := inp) 78 (Lt KM) (Lt KA) .dimension .dimension
    (Lt 0) (Lt 0) (Lt 0) (Lt 0) s1 (by norm_num) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
    (by simp [KM, KA])
  simp only [eval_Lt, IndexExpr.eval] at hm2 e2
  have r3 := runs_sI (n := n) (inp := inp) (F := F) KPA (Lt 1) s2
  set s3 := setArr s2 KPA 0 ((Lt 1).eval n s2.indices)
  have e3 : Eff (fun _ => False) (· = KPA) s2 s3 := Eff.setArr _ _ _ _ (by decide)
  have e123 : Eff (· = KM) KIB s s3 := by
    refine Eff.mono ((e1.trans e2).trans e3) ?_ ?_
    · intro κ h; rcases h with (h|h)|h <;> first | exact h | exact h.elim
    · intro κ h; unfold KIB; rcases h with (h|h)|h <;> tauto
  have hKA1 : mat s1 KA = A := by funext i j; exact e1.frF KA (by simp [KA, KM]) i j
  let Inv : ℕ → MachineState F → Prop := fun a u =>
    Eff (· = KM) KIB s u ∧ u.cost = s.cost ∧ arr u KPA 0 = 2 ^ a ∧
      ∀ p q, p < n + k → q < n + k → mat u KM p q = borderN n A cr cc bit a p q
  have hstable : ∀ a u x v, Inv a u → Inv a (setArr u WB x v) := by
    rintro a u x v ⟨q1, q2, q3, q4⟩
    refine ⟨Eff.mono (q1.trans (Eff.setArr _ _ _ _ (by decide))) (fun κ h => by rcases h with h|h <;> first | exact h | exact h.elim)
      (fun κ h => by unfold KIB at *; rcases h with h|h <;> [exact h; exact Or.inr (Or.inl h)]), by simpa using q2,
      by simp [arr_setArr, KPA, WB]; exact q3, fun p q hp hq => by simpa using q4 p q hp hq⟩
  have h0 : Inv 0 s3 := by
    refine ⟨e123, by simp [s3, c2, c1], by simp [s3], ?_⟩
    intro p q hp hq
    simp only [s3, mat_setArr, hm2, hm1, hKA1]
    unfold borderN
    have hNK' : s.indices (iaddr KNK 0) = n + k := hNK
    by_cases hpn : p < n <;> by_cases hqn : q < n <;> simp [hpn, hqn, hp, hq, hNK']
  have hk3 : (rI KK).eval n s3.indices = k := by
    rw [eval_rI]; show arr s3 KK 0 = k
    rw [e123.frI KK (by simp [KIB, Kw, KK, KPA, WB]) 0]; exact hK
  obtain ⟨t, r4, hInv⟩ := for1_gen (n := n) (inp := inp) WB (rI KK) bbody s3 Inv hstable h0 (by
    intro a ha u hu hu0 hu1
    rw [hk3] at ha hu1
    obtain ⟨q1, q2, q3, q4⟩ := hu
    have hcru : arr u KCR = cr := funext fun i => q1.frI KCR (by simp [KIB, Kw, KCR, KPA, WB]) i
    have hccu : arr u KCC = cc := funext fun i => q1.frI KCC (by simp [KIB, Kw, KCC, KPA, WB]) i
    have hweu : arr u WE 0 = arr s WE 0 := q1.frI WE (by simp [KIB, Kw, WE, KPA, WB]) 0
    refine ⟨bstep u n, bbody_runs u (by rw [hu0]; exact q3), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact Eff.mono (q1.trans (bstep_eff u)) (fun κ h => by rcases h with h|h <;> exact h)
        (fun κ h => by unfold KIB at *; rcases h with h|h <;> [exact h; exact Or.inl h])
    · simp [bstep, q2]
    · simp [bstep, q3, pow_succ]
    · intro p q hp hq
      simp only [bstep, mat_setArr, mat_setMat, true_and, hu0, hcru, hccu, hweu]
      rw [← borderN_succ n a A cr cc bit (hcr a ha) (hcc a ha) p q, q4 p q hp hq]
    · simp [bstep, arr_setArr, KPA]; exact hu0
    · simp [bstep, arr_setArr, KPA]; rw [hu1, ← hk3, eval_rI])
  rw [hk3] at hInv
  obtain ⟨q1, q2, -, q4⟩ := hInv
  refine ⟨t, ?_, q4, q1, q2⟩
  exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 r4))

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

def WH : ℕ := 40

section
variable {F : Type*}
def computeH : AlgebraicProgram F := seqs [sI KH (Lt 0), sI KP2 (Lt 1),
  forLoop WH .dimension (.branch (.less (rI KP2) .dimension)
    (seqs [sI KP2 (.mul (rI KP2) (Lt 2)), sI KH (.add (rI KH) (Lt 1))]) .skip)]
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem computeH_spec (s : MachineState F) :
    ∃ t, Runs n inp computeH s t ∧ n ≤ 2 ^ arr t KH 0 ∧ (1 ≤ n → 2 ^ arr t KH 0 ≤ 2 * n) ∧
      arr t KP2 0 = 2 ^ arr t KH 0 ∧ (0 < arr t KH 0 → 2 ^ (arr t KH 0 - 1) < n) ∧
      t.registers = s.registers ∧ t.outputs = s.outputs ∧ t.cost = s.cost ∧
      AgreeI (fun κ => κ = KH ∨ κ = KP2 ∨ κ = WH) t.indices s.indices := by
  set K : ℕ → Prop := fun κ => κ = KH ∨ κ = KP2 ∨ κ = WH with hK
  have r1 := runs_sI (n := n) (inp := inp) (F := F) KH (Lt 0) s
  set s1 := setArr s KH 0 0
  have r2 := runs_sI (n := n) (inp := inp) (F := F) KP2 (Lt 1) s1
  set s2 := setArr s1 KP2 0 1
  have hs2 : AgreeI K s2.indices s.indices :=
    (agreeI_setArr _ _ _ _ K (by simp [hK])).trans (agreeI_setArr _ _ _ _ K (by simp [hK])) (fun _ h => h)
  let Inv : ℕ → MachineState F → Prop := fun i u =>
    u.registers = s.registers ∧ u.outputs = s.outputs ∧ u.cost = s.cost ∧ AgreeI K u.indices s.indices ∧
    arr u KP2 0 = 2 ^ arr u KH 0 ∧ arr u KH 0 ≤ i ∧ (arr u KH 0 < i → n ≤ 2 ^ arr u KH 0) ∧
    (0 < arr u KH 0 → 2 ^ (arr u KH 0 - 1) < n)
  have hstable : ∀ k u x v, Inv k u → Inv k (setArr u WH x v) := by
    rintro k u x v ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    have e1 : arr (setArr u WH x v) KP2 0 = arr u KP2 0 := by simp [arr_setArr, WH, KP2]
    have e2 : arr (setArr u WH x v) KH 0 = arr u KH 0 := by simp [arr_setArr, WH, KH]
    refine ⟨q1, q2, by simpa using q3, (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4 (fun _ h => h), ?_⟩
    rw [e1, e2]; exact ⟨q5, q6, q7, q8⟩
  have h0 : Inv 0 s2 := by
    refine ⟨rfl, rfl, rfl, hs2, ?_, ?_, ?_, ?_⟩ <;> simp [s2, s1, arr_setArr, KP2, KH]
  obtain ⟨t, rt, hInv⟩ := for1_gen (n := n) (inp := inp) WH .dimension (.branch (.less (rI KP2) .dimension)
    (seqs [sI KP2 (.mul (rI KP2) (Lt 2)), sI KH (.add (rI KH) (Lt 1))]) .skip) s2 Inv hstable h0 (by
    intro i hi u hu hu0 hu1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hu
    simp only [IndexExpr.eval] at hi hu1
    set H := arr u KH 0
    by_cases hlt : 2 ^ H < n
    · have ra := runs_sI (n := n) (inp := inp) KP2 (.mul (rI KP2) (Lt 2)) u
      set u1 := setArr u KP2 0 ((IndexExpr.mul (rI KP2) (Lt 2)).eval n u.indices)
      have rb := runs_sI (n := n) (inp := inp) KH (.add (rI KH) (Lt 1)) u1
      set u2 := setArr u1 KH 0 ((IndexExpr.add (rI KH) (Lt 1)).eval n u1.indices)
      have hc : (IndexExpr.less (rI KP2) .dimension).eval n u.indices ≠ 0 := by
        simp only [IndexExpr.eval, eval_rI]; show (if arr u KP2 0 < n then 1 else 0) ≠ 0
        rw [q5]; simp [hlt]
      have hH2 : arr u2 KH 0 = H + 1 := by
        simp only [u2, u1, arr_setArr, IndexExpr.eval, eval_rI, eval_Lt, setArr_indices_eval]
        simp [KH, KP2]; rw [Function.update_of_ne (by rw [Ne, iaddr_inj]; simp [KH, KP2])]; rfl
      have hP2 : arr u2 KP2 0 = 2 ^ (H + 1) := by
        simp only [u2, u1, arr_setArr, IndexExpr.eval, eval_rI, eval_Lt]
        simp [KH, KP2]; show arr u KP2 0 * 2 = _; rw [q5, pow_succ]
      refine ⟨u2, Runs.branch_pos hc (Runs.seq ra rb), ⟨q1, q2, by simpa [u2, u1] using q3,
        (agreeI_setArr _ _ _ _ K (by simp [hK])).trans ((agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4
          (fun _ h => h)) (fun _ h => h), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hP2, hH2]
      · rw [hH2]; omega
      · rw [hH2]; intro h; omega
      · rw [hH2]; intro _; simpa using hlt
      · simp [u2, u1, arr_setArr, WH, KH, KP2]; exact hu0
      · simp [u2, u1, arr_setArr, WH, KH, KP2]; exact hu1
    · have hc : (IndexExpr.less (rI KP2) .dimension).eval n u.indices = 0 := by
        simp only [IndexExpr.eval, eval_rI]; show (if arr u KP2 0 < n then 1 else 0) = 0
        rw [q5]; simp [hlt]
      refine ⟨u, Runs.branch_neg hc (Runs.skip _), ⟨q1, q2, q3, q4, q5, by omega, fun _ => Nat.le_of_not_lt hlt, q8⟩,
        hu0, hu1⟩)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hInv
  simp only [IndexExpr.eval] at q6 q7
  have hnle : n ≤ 2 ^ arr t KH 0 := by
    rcases Nat.lt_or_ge (arr t KH 0) n with h | h
    · exact q7 h
    · have := Nat.lt_two_pow_self (n := n)
      have h' : arr t KH 0 = n := by omega
      rw [h']; omega
  refine ⟨t, Runs.seq r1 (Runs.seq r2 rt), hnle, fun hn => ?_, q5, q8, q1, q2, q3, q4⟩
  rcases Nat.eq_zero_or_pos (arr t KH 0) with h | h
  · rw [h]; omega
  · have := q8 h
    have e : 2 ^ arr t KH 0 = 2 * 2 ^ (arr t KH 0 - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem eq_clog (n H : ℕ) (h1 : n ≤ 2 ^ H) (h2 : 0 < H → 2 ^ (H - 1) < n) : H = Nat.clog 2 n := by
  have a := Nat.clog_le_of_le_pow h1
  rcases Nat.eq_zero_or_pos H with h | h
  · omega
  · have b : ¬ Nat.clog 2 n ≤ H - 1 := fun hc =>
      absurd ((Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).1 hc) (by have := h2 h; omega)
    omega

open Classical in

theorem card_unm (rows : ℕ → ℕ) (r N : ℕ) (hlt : ∀ a < r, rows a < N)
    (hinj : ∀ a < r, ∀ b < r, rows a = rows b → a = b) :
    ((range N).filter (Unm rows r)).card = N - r := by
  classical
  have himg : (range N).filter (fun i => ¬ Unm rows r i) = (range r).image rows := by
    ext i
    simp only [mem_filter, mem_range, Unm, not_forall, mem_image]
    constructor
    · rintro ⟨-, a, ha, h⟩; exact ⟨a, ha, by simpa using h⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨hlt a ha, a, ha, by simp⟩
  have hc : ((range r).image rows).card = r := by
    rw [card_image_of_injOn]; · simp
    intro a ha b hb h; exact hinj a (by simpa using ha) b (by simpa using hb) h
  have := card_filter_add_card_filter_not (s := range N) (p := Unm rows r)
  rw [himg, hc, card_range] at this
  omega

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

theorem toMat_borderN {F : Type*} [Field F] (n k : ℕ) (X : ℕ → ℕ → F) (A : Matrix (Fin n) (Fin n) F)
    (hX : ∀ i j : Fin n, X i j = A i j) (cr cc : ℕ → ℕ) (hcr : ∀ b < k, cr b < n)
    (hcc : ∀ b < k, cc b < n) (bit : ℕ → F) (Y : ℕ → ℕ → F)
    (hY : ∀ p q, p < n + k → q < n + k → Y p q = borderN n X cr cc bit k p q) :
    toMat (n + k) Y = border (fun b : Fin k => (⟨cr b, hcr b b.2⟩ : Fin n))
      (fun b : Fin k => (⟨cc b, hcc b b.2⟩ : Fin n)) A (fun b => bit b) := by
  ext i j
  have hi2 := i.2
  have hj2 := j.2
  simp only [toMat, hY i j i.2 j.2, border, borderN]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · simp [hi, hj, ← hX]
  · simp [hi, hj, Fin.ext_iff, show (j : ℕ) - n < k by omega]
  · simp [hi, hj, Fin.ext_iff, show (i : ℕ) - n < k by omega]
  · simp only [hi, hj, dite_false, if_false, show (i : ℕ) - n < k by omega, true_and]
    by_cases hij : (i : ℕ) = j
    · simp [hij]
    · simp [hij, show (i : ℕ) - n ≠ j - n by omega]

def WS1 : ℕ := 1000

section
variable {F : Type*} [Field F] [DecidableEq F]

def addPhi : AlgebraicProgram F :=
  .add (IE.fa (Lt KACC) (Lt 0) (Lt 0)) (IE.fa (Lt KACC) (Lt 0) (Lt 0)) (IE.fa (Lt KPHI) (Lt 0) (Lt 0))

noncomputable def epsBody (M : AlgebraicProgram F) (nₘ : ℕ) : AlgebraicProgram F := seqs [
  buildBorder, pipeline M nₘ WS1 WS1 (Lt KM) (rI KNK) KPHI KG, addPhi,
  mzip .add 90 (Lt KTMP) (Lt KGACC) (Lt KG) .dimension .dimension,
  mcopy 94 (Lt KGACC) (Lt KTMP) .dimension .dimension (Lt 0) (Lt 0) (Lt 0) (Lt 0)]

noncomputable def epsLoop (M : AlgebraicProgram F) (nₘ : ℕ) : AlgebraicProgram F :=
  forLoop WE (rI KPK) (epsBody M nₘ)
end

def KFE (κ : ℕ) : Prop := κ = KM ∨ κ = KPHI ∨ κ = KG ∨ κ = KACC ∨ κ = KTMP ∨ κ = KGACC ∨
  WS1 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF
def KIE (κ : ℕ) : Prop := KIB κ ∨ κ = WE ∨ Kw 90 κ ∨ Kw 94 κ ∨ WS1 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT

section
variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] {n : ℕ} {inp : List F}

def Bmat {k : ℕ} (A : Matrix (Fin n) (Fin n) F) (cr cc : Fin k → Fin n) (e : ℕ) :
    Matrix (Fin (n + k)) (Fin (n + k)) F :=
  border cr cc A (fun b => bitF e b)

theorem epsLoop_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (A : Matrix (Fin n) (Fin n) F) (k : ℕ) (s : MachineState F) (hn : 1 ≤ n)
    (hA : ∀ i j : Fin n, mat s KA i j = A i j)
    (hNK : arr s KNK 0 = n + k) (hK : arr s KK 0 = k) (hPK : arr s KPK 0 = 2 ^ k)
    (hcr : ∀ b < k, arr s KCR b < n) (hcc : ∀ b < k, arr s KCC b < n)
    (hunit : ∀ e, IsUnit (Bmat A (fun b : Fin k => (⟨arr s KCR b, hcr b b.2⟩ : Fin n))
      (fun b : Fin k => (⟨arr s KCC b, hcc b b.2⟩ : Fin n)) e).det)
    (hacc : mat s KACC 0 0 = 0) (hgacc : ∀ i j, i < n → j < n → mat s KGACC i j = 0)
    (hfresh : Fresh s) :
    ∃ t, Runs n inp (epsLoop M nₘ) s t ∧
      mat t KACC 0 0 = ∑ e ∈ range (2 ^ k), phi (Bmat A (fun b : Fin k => (⟨arr s KCR b, hcr b b.2⟩ : Fin n))
        (fun b : Fin k => (⟨arr s KCC b, hcc b b.2⟩ : Fin n)) e) ∧
      (∀ i j : Fin n, mat t KGACC i j = ∑ e ∈ range (2 ^ k),
        gradient (Bmat A (fun b : Fin k => (⟨arr s KCR b, hcr b b.2⟩ : Fin n))
          (fun b : Fin k => (⟨arr s KCC b, hcc b b.2⟩ : Fin n)) e) (Fin.castAdd k i) (Fin.castAdd k j)) ∧
      Eff KFE KIE s t ∧
      (t.cost : ℝ) ≤ s.cost + (2 ^ k : ℕ) * (plK ω Cₘ nₘ * ((n + k : ℕ) : ℝ) ^ ω + 1 + n * n) := by
  set crF : Fin k → Fin n := fun b => ⟨arr s KCR b, hcr b b.2⟩
  set ccF : Fin k → Fin n := fun b => ⟨arr s KCC b, hcc b b.2⟩
  set P : ℝ := plK ω Cₘ nₘ * ((n + k : ℕ) : ℝ) ^ ω + 1 + n * n
  let Inv : ℕ → MachineState F → Prop := fun e u =>
    Eff KFE KIE s u ∧ (u.cost : ℝ) ≤ s.cost + e * P ∧
    mat u KACC 0 0 = ∑ e' ∈ range e, phi (Bmat A crF ccF e') ∧
    ∀ i j : Fin n, mat u KGACC i j = ∑ e' ∈ range e,
      gradient (Bmat A crF ccF e') (Fin.castAdd k i) (Fin.castAdd k j)
  have hstable : ∀ e u x v, Inv e u → Inv e (setArr u WE x v) := by
    rintro e u x v ⟨q1, q2, q3, q4⟩
    refine ⟨Eff.mono (q1.trans (Eff.setArr _ _ _ _ (by decide))) (fun κ h => by
      rcases h with h|h <;> first | exact h | exact h.elim) (fun κ h => by
      rcases h with h|h; · exact h
      · exact Or.inr (Or.inl h)), by simpa using q2, by simpa using q3, fun i j => by simpa using q4 i j⟩
  have h0 : Inv 0 s := by
    refine ⟨Eff.mono (Eff.refl s) (fun _ h => h.elim) (fun _ h => h.elim), by simp, by simp [hacc], ?_⟩
    intro i j; simp [hgacc i j i.2 j.2]
  have hPKs : (rI KPK).eval n s.indices = 2 ^ k := by rw [eval_rI]; exact hPK
  obtain ⟨t, rt, hInv⟩ := for1_gen (n := n) (inp := inp) WE (rI KPK) (epsBody M nₘ) s Inv hstable h0 (by
    intro e he u hu hu0 hu1
    rw [hPKs] at he hu1
    obtain ⟨q1, q2, q3, q4⟩ := hu
    have fI : ∀ κ, ¬ KIE κ → ∀ i, arr u κ i = arr s κ i := q1.frI
    have fF : ∀ κ, ¬ KFE κ → ∀ i j, mat u κ i j = mat s κ i j := q1.frF

    obtain ⟨t1, r1, hm1, e1, c1⟩ := buildBorder_spec (n := n) (inp := inp) u k
      (by rw [fI KNK (by simp [KIE, KIB, Kw, KNK, KPA, WB, WE, WS1, KCTR, KDIM, KOCT]) 0]; exact hNK)
      (by rw [fI KK (by simp [KIE, KIB, Kw, KK, KPA, WB, WE, WS1, KCTR, KDIM, KOCT]) 0]; exact hK)
      (fun b hb => by rw [fI KCR (by simp [KIE, KIB, Kw, KCR, KPA, WB, WE, WS1, KCTR, KDIM, KOCT]) b]; exact hcr b hb)
      (fun b hb => by rw [fI KCC (by simp [KIE, KIB, Kw, KCC, KPA, WB, WE, WS1, KCTR, KDIM, KOCT]) b]; exact hcc b hb)
    have hcrU : arr u KCR = arr s KCR :=
      funext (fI KCR (by simp [KIE, KIB, Kw, KCR, KPA, WB, WE, WS1, KCTR, KDIM, KOCT]))
    have hccU : arr u KCC = arr s KCC :=
      funext (fI KCC (by simp [KIE, KIB, Kw, KCC, KPA, WB, WE, WS1, KCTR, KDIM, KOCT]))
    have hKAU : ∀ i j : Fin n, mat u KA i j = A i j := fun i j => by
      rw [fF KA (by simp [KFE, KA, KM, KPHI, KG, KACC, KTMP, KGACC, WS1, KBUF, KOBUF])]; exact hA i j
    have hB : toMat (n + k) (mat t1 KM) = Bmat A crF ccF e := by
      rw [hu0] at hm1
      have := toMat_borderN n k (mat u KA) A hKAU (arr u KCR) (arr u KCC)
        (fun b hb => by rw [hcrU]; exact hcr b hb) (fun b hb => by rw [hccU]; exact hcc b hb)
        (bitF e) (mat t1 KM) hm1
      rw [this]; unfold Bmat; congr 1 <;> funext b <;> simp [crF, ccF, hcrU, hccU]
    have hfr1 : Fresh t1 := e1.fresh (q1.fresh hfresh)
    have hme : (rI KNK).eval n t1.indices = n + k := by
      rw [eval_rI]; show arr t1 KNK 0 = n + k
      rw [e1.frI KNK (by simp [KIB, Kw, KNK, KPA, WB]),
        fI KNK (by simp [KIE, KIB, Kw, KNK, KPA, WB, WE, WS1, KCTR, KDIM, KOCT]) 0]; exact hNK

    obtain ⟨t2, r2, hphi2, hG2, e2, c2⟩ := pipeline_spec (n := n) (inp := inp) M hM hω hω3 WS1 WS1 (Lt KM) (rI KNK)
      KPHI KG t1 (by decide) (by decide)
      (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl
        · exact Stab.lit _
        · exact stab_rI _ (by simp [KNK, WS1]))
      (by simp [KPHI, KG, KM, WS1]) (by simp [KPHI, KG, KM]) (by rw [hme]; omega)
      (by rw [hme]; simp only [eval_Lt]; rw [hB]; exact hunit e) hfr1
    simp only [eval_Lt] at hphi2 hG2
    generalize hm' : (rI KNK).eval n t1.indices = m at hphi2 hG2 c2
    subst hm'
    rw [hme] at hphi2 hG2 c2
    rw [hB] at hphi2 hG2

    have r3 : Runs n inp addPhi t2 (charge (setMat t2 KACC 0 0 (mat t2 KACC 0 0 + mat t2 KPHI 0 0)) 1 0) := by
      have := runs_add (n := n) (inp := inp) (Lt KACC) (Lt 0) (Lt 0) (Lt KACC) (Lt 0) (Lt 0) (Lt KPHI) (Lt 0) (Lt 0) t2
      simp only [eval_Lt] at this; exact this
    set t3 := charge (setMat t2 KACC 0 0 (mat t2 KACC 0 0 + mat t2 KPHI 0 0)) 1 0
    have e3 : Eff (· = KACC) (fun _ => False) t2 t3 :=
      Eff.mono ((Eff.setMat _ _ _ _ _).trans (Eff.charge _ _ _)) (fun κ h => by
        rcases h with h|h; · exact h
        · exact h.elim) (fun κ h => by rcases h with h|h <;> exact h)

    obtain ⟨t4, r4, hm4, e4, c4⟩ := mzip_spec (n := n) (inp := inp) .add 90 (Lt KTMP) (Lt KGACC) (Lt KG)
      .dimension .dimension t3 (by decide) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
      (by simp [KTMP, KGACC, KG])
    simp only [eval_Lt, IndexExpr.eval] at hm4 e4 c4

    obtain ⟨t5, r5, hm5, e5, c5⟩ := mcopy_spec (n := n) (inp := inp) 94 (Lt KGACC) (Lt KTMP) .dimension
      .dimension (Lt 0) (Lt 0) (Lt 0) (Lt 0) t4 (by decide) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
      (by simp [KTMP, KGACC])
    simp only [eval_Lt, IndexExpr.eval, zero_le, true_and, zero_add, Nat.sub_zero, add_zero] at hm5 e5
    have eu : Eff (fun κ => κ = KM ∨ κ = KPHI ∨ κ = KG ∨ WS1 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF ∨ κ = KACC ∨
        κ = KTMP ∨ κ = KGACC) (fun κ => KIB κ ∨ WS1 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT ∨ Kw 90 κ ∨
        Kw 94 κ) u t5 :=
      Eff.mono ((((e1.trans e2).trans e3).trans e4).trans e5) (fun κ h => by
        simpa only [or_assoc] using h) (fun κ h => by simpa only [or_assoc, or_false] using h)
    have nWE : ¬ (KIB WE ∨ WS1 ≤ WE ∨ WE = KCTR ∨ WE = KDIM ∨ WE = KOCT ∨ Kw 90 WE ∨ Kw 94 WE) := by
      simp [KIB, Kw, WE, WS1, KPA, WB, KCTR, KDIM, KOCT]
    refine ⟨t5, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 r5)))
    · refine Eff.mono (q1.trans eu) (fun κ h => ?_) (fun κ h => ?_)
      · rcases h with h|h; · exact h
        unfold KFE; rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]
      · rcases h with h|h; · exact h
        unfold KIE; rcases h with h|h|h|h|h|h|h <;> simp [h]
    · have : (t3.cost : ℝ) = t2.cost + 1 := by simp [t3]
      rw [c5, c4]; push_cast; rw [this, c1] at *
      have := c2; push_cast at this q2 ⊢; simp only [P]; nlinarith
    · rw [e5.frF KACC (by simp [KACC, KGACC]), e4.frF KACC (by simp [KACC, KTMP])]
      simp only [t3, mat_charge, mat_setMat, and_self, if_true]
      rw [e2.frF KACC (by simp [KACC, KPHI, KG, WS1, KBUF, KOBUF]), e1.frF KACC (by simp [KACC, KM]),
        q3, hphi2, Finset.sum_range_succ]
    · intro i j
      simp only [hm5, hm4, i.2, j.2, and_self, if_true, t3, mat_charge, mat_setMat, ZOp.eval]
      rw [if_neg (by simp [KGACC, KACC]), if_neg (by simp [KG, KACC]),
        e2.frF KGACC (by simp [KGACC, KPHI, KG, WS1, KBUF, KOBUF]), e1.frF KGACC (by simp [KGACC, KM]),
        q4 i j, Finset.sum_range_succ]
      congr 1
      have := hG2 (Fin.castAdd k i) (Fin.castAdd k j)
      simpa using this
    · rw [eu.frI WE nWE 0]; exact hu0
    · rw [eu.frI WE nWE 1, hu1, hPKs])
  rw [hPKs] at hInv
  obtain ⟨q1, q2, q3, q4⟩ := hInv
  exact ⟨t, rt, q3, q4, q1, q2⟩

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

def WP : ℕ := 58
def WC : ℕ := 54

section
variable {F : Type*} [Field F] [DecidableEq F]

def pow2P : AlgebraicProgram F := seqs [sI KPK (Lt 1), forLoop WP (rI KK) (sI KPK (.mul (rI KPK) (Lt 2)))]

def outG (g : Bool) (κ : ℕ) : AlgebraicProgram F :=
  if g then moutput 50 (Lt κ) .dimension .dimension else .skip

noncomputable def lowP (M : AlgebraicProgram F) (nₘ : ℕ) (g : Bool) : AlgebraicProgram F := seqs [
  compl KROWS KCR KCNT KFND (rI KR) .dimension WC,
  compl KCOLS KCC KCNT2 KFND (rI KR) .dimension WC,
  sI KNK (.add .dimension (rI KK)), pow2P, epsLoop M nₘ,
  .output (IE.fa (Lt KACC) (Lt 0) (Lt 0)), outG g KGACC]
end

def gOut {α : Type*} (g : Bool) (X : List α) : List α := if g then X else []

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem pow2P_spec (s : MachineState F) :
    ∃ t, Runs n inp pow2P s t ∧ arr t KPK 0 = 2 ^ arr s KK 0 ∧
      t.registers = s.registers ∧ t.outputs = s.outputs ∧ t.cost = s.cost ∧
      AgreeI (fun κ => κ = KPK ∨ κ = WP) t.indices s.indices := by
  set K : ℕ → Prop := fun κ => κ = KPK ∨ κ = WP with hK
  have r1 := runs_sI (n := n) (inp := inp) (F := F) KPK (Lt 1) s
  set s1 := setArr s KPK 0 ((Lt 1).eval n s.indices)
  let Inv : ℕ → MachineState F → Prop := fun i u =>
    u.registers = s.registers ∧ u.outputs = s.outputs ∧ u.cost = s.cost ∧ AgreeI K u.indices s.indices ∧
    arr u KPK 0 = 2 ^ i
  have hstable : ∀ k u x v, Inv k u → Inv k (setArr u WP x v) := by
    rintro k u x v ⟨q1, q2, q3, q4, q5⟩
    exact ⟨q1, q2, by simpa using q3, (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4 (fun _ h => h),
      by simp [arr_setArr, WP, KPK]; exact q5⟩
  have h0 : Inv 0 s1 := ⟨rfl, rfl, rfl, agreeI_setArr _ _ _ _ K (by simp [hK]), by simp [s1]⟩
  have hK1 : (rI KK).eval n s1.indices = arr s KK 0 := by
    rw [eval_rI]; show arr s1 KK 0 = _; simp [s1, arr_setArr, KK, KPK]
  obtain ⟨t, rt, hInv⟩ := for1_gen (n := n) (inp := inp) WP (rI KK) (sI KPK (.mul (rI KPK) (Lt 2))) s1 Inv
    hstable h0 (by
    intro i hi u hu hu0 hu1
    obtain ⟨q1, q2, q3, q4, q5⟩ := hu
    have ra := runs_sI (n := n) (inp := inp) KPK (.mul (rI KPK) (Lt 2)) u
    refine ⟨_, ra, ⟨q1, q2, by simpa using q3, (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4
      (fun _ h => h), ?_⟩, ?_, ?_⟩
    · simp only [arr_setArr, and_self, if_true, IndexExpr.eval, eval_rI, eval_Lt]
      show arr u KPK 0 * 2 = _; rw [q5, pow_succ]
    · rw [arr_setArr, if_neg (by simp [WP, KPK])]; exact hu0
    · rw [arr_setArr, if_neg (by simp [WP, KPK])]; exact hu1)
  rw [hK1] at hInv
  obtain ⟨q1, q2, q3, q4, q5⟩ := hInv
  exact ⟨t, Runs.seq r1 rt, q5, q1, q2, q3, q4⟩

theorem outG_spec (g : Bool) (κ : ℕ) (s : MachineState F) :
    ∃ t, Runs n inp (outG g κ) s t ∧
      t.outputs = s.outputs ++ gOut g (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => mat s κ i j).flatten ∧
      t.cost = s.cost := by
  cases g
  · exact ⟨s, Runs.skip s, by simp [gOut], rfl⟩
  · obtain ⟨t, r, ho, -, -, c⟩ := moutput_spec (n := n) (inp := inp) 50 (Lt κ) .dimension .dimension s
      (by decide) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
    simp only [eval_Lt, IndexExpr.eval] at ho
    exact ⟨t, r, by rw [ho]; rfl, c⟩

theorem fin_inj_of_strict {k n : ℕ} (f : ℕ → ℕ) (hf : ∀ b < k, f b < n)
    (hmono : ∀ b b', b < b' → b' < k → f b < f b') :
    Function.Injective (fun b : Fin k => (⟨f b, hf b b.2⟩ : Fin n)) := by
  intro a b h
  simp only [Fin.mk.injEq] at h
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
  · have := hmono a b hl b.2; omega
  · have := hmono b a hl a.2; omega

theorem lowP_spec [CharP F 2] (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (A : Matrix (Fin n) (Fin n) F) (s : MachineState F) (hn : 1 ≤ n)
    (hA : ∀ i j : Fin n, mat s KA i j = A i j)
    (N : ℕ) (hNn : n ≤ N) (R : RMRes F) (hR : RMValid (nat2 A) N n R)
    (hr : arr s KR 0 = R.r) (hrows : arr s KROWS = R.rows) (hcols : arr s KCOLS = R.cols)
    (k : ℕ) (hk : arr s KK 0 = k) (hkn : R.r + k = n)
    (hacc : mat s KACC 0 0 = 0) (hgacc : ∀ i j, i < n → j < n → mat s KGACC i j = 0)
    (hout : s.outputs = []) (hfresh : Fresh s) (g : Bool) :
    ∃ t, Runs n inp (lowP M nₘ g) s t ∧ t.outputs = phi A :: gOut g (matrixEncoding (gradient A)) ∧
      (t.cost : ℝ) ≤ s.cost + (2 ^ k : ℕ) * (plK ω Cₘ nₘ * ((n + k : ℕ) : ℝ) ^ ω + 1 + n * n) := by
  classical
  have hrl := (rm_top_rank A hNn R hR).2

  obtain ⟨t5, r5, c5n, c5lt, c5mono, c5cov, c5reg, c5I, c5out, c5cost⟩ :=
    compl_spec (n := n) (inp := inp) KROWS KCR KCNT KFND (rI KR) .dimension WC s (by decide) (by decide)
      (stab_rI _ (by simp [KR, KCR, KCNT, KFND, WC])) Stab.dim
  simp only [eval_rI, IndexExpr.eval] at c5n c5lt c5mono c5cov
  have hrE : s.indices (iaddr KR 0) = R.r := hr
  simp only [hrE, hrows] at c5n c5lt c5mono c5cov
  rw [card_unm R.rows R.r n hrl hR.rows_inj, ← hkn, Nat.add_sub_cancel_left] at c5n
  rw [c5n] at c5lt c5mono c5cov

  obtain ⟨t6, r6, c6n, c6lt, c6mono, c6cov, c6reg, c6I, c6out, c6cost⟩ :=
    compl_spec (n := n) (inp := inp) KCOLS KCC KCNT2 KFND (rI KR) .dimension WC t5 (by decide) (by decide)
      (stab_rI _ (by simp [KR, KCC, KCNT2, KFND, WC])) Stab.dim
  simp only [eval_rI, IndexExpr.eval] at c6n c6lt c6mono c6cov
  have hr5 : t5.indices (iaddr KR 0) = R.r := by
    rw [← hrE]; exact c5I.arr KR (by simp [KR, KCR, KCNT, KFND, WC]) 0
  have hcols5 : arr t5 KCOLS = R.cols := by
    rw [← hcols]; funext i; exact c5I.arr KCOLS (by simp [KCOLS, KCR, KCNT, KFND, WC]) i
  simp only [hr5, hcols5] at c6n c6lt c6mono c6cov
  rw [card_unm R.cols R.r n hR.cols_lt hR.cols_inj, ← hkn, Nat.add_sub_cancel_left] at c6n
  rw [c6n] at c6lt c6mono c6cov

  have hk6 : arr t6 KK 0 = k := by
    rw [c6I.arr KK (by simp [KK, KCC, KCNT2, KFND, WC]), c5I.arr KK (by simp [KK, KCR, KCNT, KFND, WC])]
    exact hk
  have r7 := runs_sI (n := n) (inp := inp) KNK (.add .dimension (rI KK)) t6
  set t7 := setArr t6 KNK 0 ((IndexExpr.add .dimension (rI KK)).eval n t6.indices)
  have hk7 : arr t7 KK 0 = k := by simp only [t7, arr_setArr]; rw [if_neg (by simp [KK, KNK])]; exact hk6
  have hnk7 : arr t7 KNK 0 = n + k := by
    simp only [t7, arr_setArr, and_self, if_true, IndexExpr.eval, eval_rI]; exact congrArg (n + ·) hk6

  obtain ⟨t8, r8, hpk8, c8reg, c8out, c8cost, c8I⟩ := pow2P_spec (n := n) (inp := inp) t7
  rw [hk7] at hpk8
  have hI8 : AgreeI (fun κ => κ = KPK ∨ κ = WP ∨ κ = KNK ∨ κ = KCC ∨ κ = KCNT2 ∨ κ = KFND ∨ κ = WC ∨
      κ = WC + 1) t8.indices t5.indices := by
    intro a ha
    have h1 := c8I a (fun κ i hκ => ha κ i (by rcases hκ with h|h <;> simp [h]))
    have h2 := (agreeI_setArr t6 KNK 0 ((IndexExpr.add .dimension (rI KK)).eval n t6.indices) (· = KNK) rfl)
      a (fun κ i hκ => ha κ i (by simp [hκ]))
    have h3 := c6I a (fun κ i hκ => ha κ i (by rcases hκ with h|h|h|h|h <;> simp [h]))
    rw [h1]; exact h2.trans h3
  have hcr8 : arr t8 KCR = arr t5 KCR := funext fun b =>
    hI8.arr KCR (by simp [KCR, KPK, WP, KNK, KCC, KCNT2, KFND, WC]) b
  have hcc8 : arr t8 KCC = arr t6 KCC := funext fun b => by
    rw [c8I.arr KCC (by simp [KCC, KPK, WP])]; simp only [t7, arr_setArr]; rw [if_neg (by simp [KCC, KNK])]
  have hreg8 : t8.registers = s.registers := by rw [c8reg]; show t6.registers = _; rw [c6reg, c5reg]
  have hmat8 : ∀ κ i j, mat t8 κ i j = mat s κ i j := fun κ i j => by unfold mat; rw [hreg8]
  have hout8 : t8.outputs = [] := by rw [c8out]; show t6.outputs = _; rw [c6out, c5out, hout]
  have hcost8 : t8.cost = s.cost := by rw [c8cost]; show t6.cost = _; rw [c6cost, c5cost]
  have hfr8 : Fresh t8 := by
    have hI85 : AgreeI (fun κ => κ = KPK ∨ κ = WP ∨ κ = KNK ∨ κ = KCC ∨ κ = KCNT2 ∨ κ = KFND ∨
        κ = WC ∨ κ = WC + 1 ∨ κ = KCR ∨ κ = KCNT) t8.indices s.indices := by
      intro a ha
      have h1 := hI8 a (fun κ i hκ => ha κ i (by rcases hκ with h|h|h|h|h|h|h|h <;> simp [h]))
      have h2 := c5I a (fun κ i hκ => ha κ i (by rcases hκ with h|h|h|h|h <;> simp [h]))
      rw [h1]; exact h2
    have e8 : Eff (fun _ => False) (fun κ => κ = KPK ∨ κ = WP ∨ κ = KNK ∨ κ = KCC ∨ κ = KCNT2 ∨ κ = KFND ∨
        κ = WC ∨ κ = WC + 1 ∨ κ = KCR ∨ κ = KCNT) s t8 :=
      Eff.of_agree (fun a _ => by rw [hreg8]) hI85 (hout8.trans hout.symm) (by simp [KCTR, KPK, WP, KNK, KCC,
          KCNT2, KFND, WC, KCR, KCNT])
    exact e8.fresh hfresh

  have hcrlt : ∀ b < k, arr t8 KCR b < n := fun b hb => by rw [hcr8]; exact (c5lt b hb).1
  have hcclt : ∀ b < k, arr t8 KCC b < n := fun b hb => by rw [hcc8]; exact (c6lt b hb).1
  set crF : Fin k → Fin n := fun b => ⟨arr t8 KCR b, hcrlt b b.2⟩
  set ccF : Fin k → Fin n := fun b => ⟨arr t8 KCC b, hcclt b b.2⟩
  have hcrinj : Function.Injective crF :=
    fin_inj_of_strict (arr t8 KCR) hcrlt (fun b b' h h' => by rw [hcr8]; exact c5mono b b' h h')
  have hcrr : ∀ i : Fin n, (∃ b, crF b = i) ↔ ∀ a < R.r, R.rows a ≠ i.val := by
    intro i; constructor
    · rintro ⟨b, rfl⟩; have := (c5lt b b.2).2; simp only [crF, hcr8]; exact this
    · intro hu
      obtain ⟨b, hb, hbe⟩ := c5cov i i.2 hu
      exact ⟨⟨b, hb⟩, Fin.ext (by simp only [crF, hcr8]; exact hbe)⟩
  have hccr : ∀ j : Fin n, (∃ b, ccF b = j) ↔ ∀ a < R.r, R.cols a ≠ j.val := by
    intro j; constructor
    · rintro ⟨b, rfl⟩; have := (c6lt b b.2).2; simp only [ccF, hcc8]; exact this
    · intro hu
      obtain ⟨b, hb, hbe⟩ := c6cov j j.2 hu
      exact ⟨⟨b, hb⟩, Fin.ext (by simp only [ccF, hcc8]; exact hbe)⟩
  have hunit : ∀ e, IsUnit (Bmat A crF ccF e).det := fun e =>
    rm_border_unit A hNn R hR hkn crF ccF hcrinj hcrr hccr _

  have hk8 : arr t8 KK 0 = k := by
    rw [c8I.arr KK (by simp [KK, KPK, WP])]; exact hk7
  have hnk8 : arr t8 KNK 0 = n + k := by
    rw [c8I.arr KNK (by simp [KNK, KPK, WP])]; exact hnk7
  obtain ⟨t9, r9, hphi9, hG9, e9, c9⟩ := epsLoop_spec (n := n) (inp := inp) M hM hω hω3 A k t8 hn
    (fun i j => by rw [hmat8]; exact hA i j) hnk8 hk8 hpk8 hcrlt hcclt hunit
    (by rw [hmat8]; exact hacc) (fun i j hi hj => by rw [hmat8]; exact hgacc i j hi hj) hfr8
  have hphi : mat t9 KACC 0 0 = phi A := by
    rw [hphi9, border_phi_sum crF ccF A, sum_bool_fun_eq_sum_range]
    rfl
  have hG : ∀ i j : Fin n, mat t9 KGACC i j = gradient A i j := by
    intro i j
    rw [hG9 i j, border_gradient_sum crF ccF A j i, sum_bool_fun_eq_sum_range]
    rfl

  have r10 := runs_output (n := n) (inp := inp) (Lt KACC) (Lt 0) (Lt 0) t9
  simp only [eval_Lt] at r10
  set t10 : MachineState F := { t9 with outputs := t9.outputs ++ [mat t9 KACC 0 0] }
  obtain ⟨t11, r11, ho11, c11⟩ := outG_spec (n := n) (inp := inp) g KGACC t10
  refine ⟨t11, ?_, ?_, ?_⟩
  · exact Runs.seq r5 (Runs.seq r6 (Runs.seq r7 (Runs.seq r8 (Runs.seq r9 (Runs.seq r10 r11)))))
  · rw [ho11]
    show t9.outputs ++ [mat t9 KACC 0 0] ++ _ = _
    rw [e9.out, hout8, hphi]
    simp only [List.nil_append, List.singleton_append, matrixEncoding]
    have : (fun i : Fin n => List.ofFn fun j : Fin n => mat t10 KGACC i j) =
        fun i => List.ofFn fun j => gradient A i j := by
      funext i; congr 1; funext j; exact hG i j
    rw [this]
  · rw [c11]; show (t9.cost : ℝ) ≤ _
    rw [← hcost8]; exact c9

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

theorem cost_arith (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3) (n : ℕ) (hn : 1 ≤ n) (H k : ℕ)
    (hH : 2 ^ H ≤ 2 * n) (hnH : n ≤ 2 ^ H) (hk : k ≤ 3) (rk pl : ℝ) :
    rk * ((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) n : ℕ) : ℝ) +
      (2 ^ k : ℕ) * (pl * ((n + k : ℕ) : ℝ) ^ ω + 1 + n * n) ≤
      (8 * |rk| + 8 * (64 * |pl| + 2)) * (n : ℝ) ^ ω := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmax : ((max (2 ^ H) n : ℕ) : ℝ) = ((2 ^ H : ℕ) : ℝ) := by rw [max_eq_left hnH]
  have h2H : ((2 ^ H : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast hH
  have h2H0 : (0 : ℝ) ≤ ((2 ^ H : ℕ) : ℝ) := by positivity
  have hnw : (0 : ℝ) ≤ (n : ℝ) ^ ω := by positivity

  have t1 : ((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((2 ^ H : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ ω := by
    have a1 : ((2 ^ H : ℕ) : ℝ) ^ (ω - 1) ≤ (2 * n : ℝ) ^ (ω - 1) :=
      Real.rpow_le_rpow h2H0 h2H (by linarith)
    have a2 : (2 * n : ℝ) ^ (ω - 1) * (2 * n) = (2 * n : ℝ) ^ ω := by
      rw [Real.rpow_sub_one (by positivity)]; field_simp
    have a3 : (2 * n : ℝ) ^ ω = (2 : ℝ) ^ ω * (n : ℝ) ^ ω := Real.mul_rpow (by norm_num) hn0.le
    have a4 : (2 : ℝ) ^ ω ≤ 8 := by
      calc (2 : ℝ) ^ ω ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hω3
        _ = 8 := by norm_num
    calc ((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((2 ^ H : ℕ) : ℝ) ≤ (2 * n : ℝ) ^ (ω - 1) * (2 * n) :=
          mul_le_mul a1 h2H h2H0 (by positivity)
      _ = (2 : ℝ) ^ ω * (n : ℝ) ^ ω := by rw [a2, a3]
      _ ≤ 8 * (n : ℝ) ^ ω := by nlinarith
  have hX0 : 0 ≤ ((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((2 ^ H : ℕ) : ℝ) := by positivity
  have T1 : rk * ((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) n : ℕ) : ℝ) ≤ 8 * |rk| * (n : ℝ) ^ ω := by
    rw [hmax, mul_assoc]
    calc rk * (((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((2 ^ H : ℕ) : ℝ))
        ≤ |rk| * (((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((2 ^ H : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self rk) hX0
      _ ≤ |rk| * (8 * (n : ℝ) ^ ω) := mul_le_mul_of_nonneg_left t1 (abs_nonneg rk)
      _ = 8 * |rk| * (n : ℝ) ^ ω := by ring

  have b1 : ((n + k : ℕ) : ℝ) ^ ω ≤ 64 * (n : ℝ) ^ ω := by
    have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have : ((n + k : ℕ) : ℝ) ≤ 4 * n := by push_cast; linarith
    calc ((n + k : ℕ) : ℝ) ^ ω ≤ (4 * n : ℝ) ^ ω := Real.rpow_le_rpow (by positivity) this (by linarith)
      _ = (4 : ℝ) ^ ω * (n : ℝ) ^ ω := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ 64 * (n : ℝ) ^ ω := by
        have : (4 : ℝ) ^ ω ≤ 64 := by
          calc (4 : ℝ) ^ ω ≤ (4 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hω3
            _ = 64 := by norm_num
        nlinarith
  have b2 : (1 : ℝ) ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' (by linarith)
  have b3 : (n : ℝ) * n ≤ (n : ℝ) ^ ω := by
    have : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hn' hω.le
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    nlinarith
  have b4 : ((2 ^ k : ℕ) : ℝ) ≤ 8 := by
    have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have b5 : pl * ((n + k : ℕ) : ℝ) ^ ω ≤ 64 * |pl| * (n : ℝ) ^ ω := by
    calc pl * ((n + k : ℕ) : ℝ) ^ ω ≤ |pl| * ((n + k : ℕ) : ℝ) ^ ω :=
          mul_le_mul_of_nonneg_right (le_abs_self pl) (by positivity)
      _ ≤ |pl| * (64 * (n : ℝ) ^ ω) := mul_le_mul_of_nonneg_left b1 (abs_nonneg pl)
      _ = 64 * |pl| * (n : ℝ) ^ ω := by ring
  have hin : pl * ((n + k : ℕ) : ℝ) ^ ω + 1 + n * n ≤ (64 * |pl| + 2) * (n : ℝ) ^ ω := by nlinarith
  have hin0 : 0 ≤ (64 * |pl| + 2) * (n : ℝ) ^ ω := by positivity
  have T2 : ((2 ^ k : ℕ) : ℝ) * (pl * ((n + k : ℕ) : ℝ) ^ ω + 1 + n * n) ≤ 8 * ((64 * |pl| + 2) * (n : ℝ) ^ ω) := by
    calc ((2 ^ k : ℕ) : ℝ) * (pl * ((n + k : ℕ) : ℝ) ^ ω + 1 + n * n)
        ≤ ((2 ^ k : ℕ) : ℝ) * ((64 * |pl| + 2) * (n : ℝ) ^ ω) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ ≤ 8 * ((64 * |pl| + 2) * (n : ℝ) ^ ω) := mul_le_mul_of_nonneg_right b4 hin0
  nlinarith

theorem pn_div (p q n : ℕ) (hq : q < n) : (p * n + q) / n = p ∧ (p * n + q) % n = q := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

section
variable {F : Type*} [Field F] [DecidableEq F]

def zeroOut (g : Bool) : AlgebraicProgram F :=
  seqs [.output (IE.fa (Lt KZ0) (Lt 0) (Lt 0)), outG g KZ0]

noncomputable def bigP (M : AlgebraicProgram F) (nₘ : ℕ) (g : Bool) : AlgebraicProgram F := seqs [
  minput 50 (Lt KA) .dimension, computeH,
  rankMinor M nₘ WS1 WS1 (Lt KA) (rI KH) .dimension KR KROWS KCOLS KINV KDET,
  sI KK (.sub .dimension (rI KR)),
  .branch (.less (rI KK) (Lt 4)) (lowP M nₘ g) (zeroOut g)]

noncomputable def mainProg (M : AlgebraicProgram F) (nₘ : ℕ) (g : Bool) : AlgebraicProgram F :=
  .branch (.less .dimension (Lt 2)) (zeroOut g) (bigP M nₘ g)

def s0 : MachineState F := ⟨fun _ => 0, fun _ => 0, [], 0, 0⟩
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem zeroOut_spec (g : Bool) (s : MachineState F) (hz : ∀ i j, mat s KZ0 i j = 0) :
    ∃ t, Runs n inp (zeroOut g) s t ∧
      t.outputs = s.outputs ++ (0 :: gOut g (matrixEncoding (0 : Matrix (Fin n) (Fin n) F))) ∧
      t.cost = s.cost := by
  have r1 := runs_output (n := n) (inp := inp) (Lt KZ0) (Lt 0) (Lt 0) s
  simp only [eval_Lt] at r1
  set t1 : MachineState F := { s with outputs := s.outputs ++ [mat s KZ0 0 0] }
  obtain ⟨t2, r2, ho2, c2⟩ := outG_spec (n := n) (inp := inp) g KZ0 t1
  refine ⟨t2, Runs.seq r1 r2, ?_, by rw [c2]; rfl⟩
  rw [ho2]
  show s.outputs ++ [mat s KZ0 0 0] ++ _ = _
  have : (fun i : Fin n => List.ofFn fun j : Fin n => mat t1 KZ0 i j) =
      fun i => List.ofFn fun j => (0 : Matrix (Fin n) (Fin n) F) i j := by
    funext i; congr 1; funext j; exact hz i j
  rw [this, hz, matrixEncoding]; simp

omit [DecidableEq F] in
theorem fresh_s0 : Fresh (s0 : MachineState F) := fun _ _ _ => ⟨rfl, rfl⟩

theorem bigP_spec [CharP F 2] (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (A : Matrix (Fin n) (Fin n) F) (hn : 2 ≤ n) (hinp : inp = matrixEncoding A) (g : Bool) :
    ∃ t, Runs n inp (bigP M nₘ g) s0 t ∧ t.outputs = phi A :: gOut g (matrixEncoding (gradient A)) ∧
      (t.cost : ℝ) ≤ (8 * |rkK ω Cₘ nₘ| + 8 * (64 * |plK ω Cₘ nₘ| + 2)) * (n : ℝ) ^ ω := by

  obtain ⟨t1, r1, hm1, e1, c1⟩ := minput_spec (n := n) (inp := inp) 50 (Lt KA) .dimension (s0 : MachineState F)
    (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
  simp only [eval_Lt, IndexExpr.eval] at hm1 e1
  have hKA1 : mat t1 KA = nat2 A := by
    funext p q
    rw [hm1]
    unfold nat2
    by_cases h : p < n ∧ q < n
    · simp only [h.1, h.2, and_self, ite_true, dite_true]
      rw [hinp, MK.matrixEncoding_getD]
      have hlt : p * n + q < n * n := by nlinarith [h.1, h.2]
      rw [dif_pos hlt]
      obtain ⟨d1, d2⟩ := pn_div p q n h.2
      simp only [d1, d2]
    · simp only [h, ite_false, dite_false]; rfl

  obtain ⟨t2, r2, hH1, hH2, -, -, c2reg, c2out, c2cost, c2I⟩ := computeH_spec (n := n) (inp := inp) t1
  set H := arr t2 KH 0
  replace hH2 := hH2 (by omega)
  have e2 : Eff (fun _ => False) (fun κ => κ = KH ∨ κ = KP2 ∨ κ = WH) t1 t2 :=
    Eff.of_agree (fun a _ => by rw [c2reg]) c2I c2out (by simp [KCTR, KH, KP2, WH])
  have hKA2 : mat t2 KA = nat2 A := by rw [← hKA1]; funext i j; unfold mat; rw [c2reg]
  have hfr2 : Fresh t2 := e2.fresh (e1.fresh fresh_s0)

  obtain ⟨t3, r3, hR3, e3, c3⟩ := rankMinor_spec (n := n) (inp := inp) M hM hω hω3 WS1 WS1 (Lt KA) (rI KH)
    .dimension KR KROWS KCOLS KINV KDET t2 (by decide) (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact Stab.lit _
      · exact stab_rI _ (by simp [KH, WS1])
      · exact Stab.dim)
    (by simp [KR, KROWS, KCOLS, WS1]) (by simp [KINV, KDET, KA, WS1]) (by simp [KINV, KDET, KA])
    (by simp [KR, KROWS, KCOLS]) hfr2
  simp only [eval_Lt, eval_rI, IndexExpr.eval] at hR3 c3
  have hH' : t2.indices (iaddr KH 0) = H := rfl
  rw [hH', hKA2] at hR3
  rw [hH'] at c3
  set R : RMRes F := ⟨arr t3 KR 0, arr t3 KROWS, arr t3 KCOLS, mat t3 KINV, mat t3 KDET 0 0⟩
  have hrank := (rm_top_rank A hH1 R hR3).1
  have hrn : R.r ≤ n := hR3.r_le_c

  have r4 := runs_sI (n := n) (inp := inp) KK (.sub .dimension (rI KR)) t3
  set t4 := setArr t3 KK 0 ((IndexExpr.sub .dimension (rI KR)).eval n t3.indices)
  have hk4 : arr t4 KK 0 = n - R.r := by
    simp only [t4, arr_setArr, and_self, if_true, IndexExpr.eval, eval_rI]; rfl
  have e4 : Eff (fun _ => False) (· = KK) t3 t4 := Eff.setArr _ _ _ _ (by decide)
  have e14 := ((e1.trans e2).trans e3).trans e4
  have hz : ∀ κ, ¬ (κ = KA ∨ κ = KINV ∨ κ = KDET ∨ WS1 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF) →
      ∀ i j, mat t4 κ i j = 0 := by
    intro κ hκ i j
    rw [e14.frF κ (by intro h; apply hκ; simp only [false_or, or_false] at h; tauto)]; rfl
  have hout4 : t4.outputs = [] := e14.out
  have hcost4 : (t4.cost : ℝ) ≤ rkK ω Cₘ nₘ * ((2 ^ H : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) n : ℕ) : ℝ) := by
    have : t4.cost = t3.cost := rfl
    rw [this]
    have h2c : t2.cost = 0 := by rw [c2cost, c1]; rfl
    rw [h2c] at c3; simpa using c3
  by_cases hk : n - R.r < 4
  ·
    obtain ⟨t, rt, hout, hcost⟩ := lowP_spec (n := n) (inp := inp) M hM hω hω3 A t4 (by omega)
      (fun i j => by
        rw [show mat t4 KA i j = mat t3 KA i j from rfl,
          e3.frF KA (by simp [KA, KINV, KDET, WS1, KBUF, KOBUF]), hKA2]
        simp [nat2])
      (2 ^ H) hH1 R hR3
      (by simp only [t4, arr_setArr]; rw [if_neg (by simp [KR, KK])])
      (by funext b; simp only [t4, arr_setArr]; rw [if_neg (by simp [KROWS, KK])])
      (by funext b; simp only [t4, arr_setArr]; rw [if_neg (by simp [KCOLS, KK])])
      (n - R.r) hk4 (by omega)
      (hz KACC (by simp [KACC, KA, KINV, KDET, WS1, KBUF, KOBUF]) 0 0)
      (fun i j _ _ => hz KGACC (by simp [KGACC, KA, KINV, KDET, WS1, KBUF, KOBUF]) i j)
      hout4 (e14.fresh fresh_s0) g
    refine ⟨t, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.branch_pos ?_ rt)))), hout, ?_⟩
    · simp only [IndexExpr.eval, eval_rI, eval_Lt]; show (if arr t4 KK 0 < 4 then 1 else 0) ≠ 0
      rw [hk4]; simp [hk]
    · have hca := cost_arith ω hω hω3 n (by omega) H (n - R.r) hH2 hH1 (by omega) (rkK ω Cₘ nₘ) (plK ω Cₘ nₘ)
      have hnk : n + (n - R.r) = n + (n - R.r) := rfl
      linarith
  ·
    obtain ⟨t, rt, hout, hcost⟩ := zeroOut_spec (n := n) (inp := inp) g t4
      (hz KZ0 (by simp [KZ0, KA, KINV, KDET, WS1, KBUF, KOBUF]))
    refine ⟨t, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.branch_neg ?_ rt)))), ?_, ?_⟩
    · simp only [IndexExpr.eval, eval_rI, eval_Lt]; show (if arr t4 KK 0 < 4 then 1 else 0) = 0
      rw [hk4]; simp [hk]
    · rw [hout, hout4, phi_eq_zero_of_rank A (by omega), gradient_eq_zero_of_rank A (by omega)]; rfl
    · have hca := cost_arith ω hω hω3 n (by omega) H 0 hH2 hH1 (by omega) (rkK ω Cₘ nₘ) 0
      rw [hcost]
      have hnw : (0:ℝ) ≤ (n:ℝ) ^ ω := by positivity
      have hpl : 0 ≤ 8 * 64 * |plK ω Cₘ nₘ| * (n:ℝ) ^ ω := by positivity
      have hnn : (0:ℝ) ≤ ((2 ^ 0 : ℕ) : ℝ) * (0 * ((n + 0 : ℕ) : ℝ) ^ ω + 1 + n * n) := by positivity
      simp only [abs_zero, mul_zero, zero_add] at hca
      nlinarith

theorem mainProg_spec [CharP F 2] (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (A : Matrix (Fin n) (Fin n) F) (hinp : inp = matrixEncoding A) (g : Bool) :
    ∃ t, Runs n inp (mainProg M nₘ g) s0 t ∧ t.outputs = phi A :: gOut g (matrixEncoding (gradient A)) ∧
      (2 ≤ n → (t.cost : ℝ) ≤ (8 * |rkK ω Cₘ nₘ| + 8 * (64 * |plK ω Cₘ nₘ| + 2)) * (n : ℝ) ^ ω) := by
  by_cases hn : n < 2
  · obtain ⟨t, rt, hout, -⟩ := zeroOut_spec (n := n) (inp := inp) g (s0 : MachineState F) (fun _ _ => rfl)
    refine ⟨t, Runs.branch_pos ?_ rt, ?_, fun h => absurd h (by omega)⟩
    · simp [IndexExpr.eval, hn]
    · rw [hout, phi_eq_zero_of_le_one (by omega) A, gradient_eq_zero_of_le_one (by omega) A]; rfl
  · obtain ⟨t, rt, hout, hcost⟩ := bigP_spec (n := n) (inp := inp) M hM hω hω3 A (by omega) hinp g
    refine ⟨t, Runs.branch_neg ?_ rt, hout, fun _ => hcost⟩
    simp [IndexExpr.eval, hn]

end
end OPS

namespace OddPermSum.Evaluation

theorem solution_test {F : Type*} [Field F] [CharP F 2]
    (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (M : AlgebraicProgram F) (Cₘ : ℝ) (nₘ : ℕ)
    (hM : MultipliesWithin M ω Cₘ nₘ) :
    ∃ (E : AlgebraicProgram F) (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
        ∃ (fuel : ℕ) (s : MachineState F),
          run E n (matrixEncoding A) fuel = some s ∧
          s.outputs = phi A :: matrixEncoding (gradient A) ∧
          (max 1 n₀ ≤ n → (s.cost : ℝ) ≤ C * (n : ℝ)^ω) := by
  letI : DecidableEq F := Classical.decEq F
  refine ⟨OPS.mainProg M nₘ true, 8 * |OPS.rkK ω Cₘ nₘ| + 8 * (64 * |OPS.plK ω Cₘ nₘ| + 2), 2, by positivity, ?_⟩
  intro n A
  obtain ⟨t, ⟨f, hf⟩, hout, hcost⟩ := OPS.mainProg_spec (n := n) (inp := matrixEncoding A) M hM hω hω3 A rfl true
  exact ⟨f, t, hf, hout, fun h => hcost (by omega)⟩

theorem solution_test36 {F : Type*} [Field F] [CharP F 2]
    (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (M : AlgebraicProgram F) (Cₘ : ℝ) (nₘ : ℕ)
    (hM : MultipliesWithin M ω Cₘ nₘ) :
    ∃ (E : AlgebraicProgram F) (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
        ∃ (fuel : ℕ) (s : MachineState F),
          run E n (matrixEncoding A) fuel = some s ∧
          s.outputs = [phi A] ∧
          (max 1 n₀ ≤ n → (s.cost : ℝ) ≤ C * (n : ℝ)^ω) := by
  letI : DecidableEq F := Classical.decEq F
  refine ⟨OPS.mainProg M nₘ false, 8 * |OPS.rkK ω Cₘ nₘ| + 8 * (64 * |OPS.plK ω Cₘ nₘ| + 2), 2, by positivity, ?_⟩
  intro n A
  obtain ⟨t, ⟨f, hf⟩, hout, hcost⟩ := OPS.mainProg_spec (n := n) (inp := matrixEncoding A) M hM hω hω3 A rfl false
  exact ⟨f, t, hf, hout, fun h => hcost (by omega)⟩

end OddPermSum.Evaluation
end

open OddPermSum.Evaluation

theorem solution {F : Type*} [Field F] [CharP F 2]
    (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (M : AlgebraicProgram F) (Cₘ : ℝ) (nₘ : ℕ)
    (hM : MultipliesWithin M ω Cₘ nₘ) :
    ∃ (E : AlgebraicProgram F) (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
        ∃ (fuel : ℕ) (s : MachineState F),
          run E n (matrixEncoding A) fuel = some s ∧
          s.outputs = phi A :: matrixEncoding (gradient A) ∧
          (max 1 n₀ ≤ n → (s.cost : ℝ) ≤ C * (n : ℝ)^ω) :=
  OddPermSum.Evaluation.solution_test ω hω hω3 M Cₘ nₘ hM
