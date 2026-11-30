-- Prove2me | solution 1 for OddPermSum.Evaluation.invertible_value_computation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:03:53.890313+00:00
-- url     : https://prove2.me/submissions/ca805ed9-d52a-4e76-9891-6ac5d63cd3dd

import Definitions.hex_17.hex_ef.Def_OPS716_Pipe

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

def KA4 : ℕ := 20
def KPHI4 : ℕ := 23
def KG4 : ℕ := 24
def KZ4 : ℕ := 30
def WS4 : ℕ := 1000

section
variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def m34Prog (M : AlgebraicProgram F) (nₘ : ℕ) : AlgebraicProgram F :=
  .branch (.less .dimension (Lt 1)) (.output (IE.fa (Lt KZ4) (Lt 0) (Lt 0)))
    (seqs [minput 50 (Lt KA4) .dimension, pipeline M nₘ WS4 WS4 (Lt KA4) .dimension KPHI4 KG4,
      .output (IE.fa (Lt KPHI4) (Lt 0) (Lt 0))])

def s04 : MachineState F := ⟨fun _ => 0, fun _ => 0, [], 0, 0⟩
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

omit [DecidableEq F] in
theorem fresh_s04 : Fresh (s04 : MachineState F) := fun _ _ _ => ⟨rfl, rfl⟩

omit [DecidableEq F] in
theorem menc_getD4 (A : Matrix (Fin n) (Fin n) F) (p q : ℕ) (hp : p < n) (hq : q < n) :
    (matrixEncoding A).getD (p * n + q) 0 = A ⟨p, hp⟩ ⟨q, hq⟩ := by
  rw [MK.matrixEncoding_getD]
  have hlt : p * n + q < n * n := by nlinarith
  rw [dif_pos hlt]
  have d1 : (p * n + q) / n = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, zero_add]
  have d2 : (p * n + q) % n = q := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  simp only [d1, d2]

theorem m34_spec [CharP F 2] (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) (hinp : inp = matrixEncoding A) :
    ∃ t, Runs n inp (m34Prog M nₘ) s04 t ∧ t.outputs = [phi A] ∧
      (1 ≤ n → (t.cost : ℝ) ≤ plK ω Cₘ nₘ * (n : ℝ) ^ ω) := by
  by_cases hn : n < 1
  · have r := runs_output (n := n) (inp := inp) (Lt KZ4) (Lt 0) (Lt 0) (s04 : MachineState F)
    refine ⟨_, Runs.branch_pos (by simp [IndexExpr.eval, hn]) r, ?_, fun h => absurd h (by omega)⟩
    show [] ++ [(0 : F)] = _
    rw [phi_eq_zero_of_le_one (by omega) A]; rfl
  obtain ⟨t1, r1, hm1, e1, c1⟩ := minput_spec (n := n) (inp := inp) 50 (Lt KA4) .dimension (s04 : MachineState F)
    (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
  simp only [eval_Lt, IndexExpr.eval] at hm1 e1
  have hT : toMat n (mat t1 KA4) = A := by
    ext i j
    simp only [toMat, hm1, i.2, j.2, and_self, ite_true]
    rw [hinp, menc_getD4 A i j i.2 j.2]
  obtain ⟨t2, r2, hphi2, -, e2, c2⟩ := pipeline_spec (n := n) (inp := inp) M hM hω hω3 WS4 WS4 (Lt KA4)
    .dimension KPHI4 KG4 t1 (by decide) (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl
      · exact Stab.lit _
      · exact Stab.dim)
    (by simp [KPHI4, KG4, KA4, WS4]) (by simp [KPHI4, KG4, KA4]) (by simp [IndexExpr.eval]; omega)
    (by simp only [eval_Lt, IndexExpr.eval]; rw [hT]; exact hA) (e1.fresh fresh_s04)
  simp only [eval_Lt, IndexExpr.eval] at hphi2 c2
  rw [hT] at hphi2
  have r3 := runs_output (n := n) (inp := inp) (Lt KPHI4) (Lt 0) (Lt 0) t2
  simp only [eval_Lt] at r3
  refine ⟨_, Runs.branch_neg (by simp [IndexExpr.eval, hn]) (Runs.seq r1 (Runs.seq r2 r3)), ?_, fun _ => ?_⟩
  · show t2.outputs ++ [mat t2 KPHI4 0 0] = _
    rw [e2.out, e1.out, hphi2]; rfl
  · show (t2.cost : ℝ) ≤ _
    have : t1.cost = 0 := by rw [c1]; rfl
    rw [this] at c2; simpa using c2

end
end OPS

namespace OddPermSum.Evaluation

theorem solution_test34 {F : Type*} [Field F] [CharP F 2]
    (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (M : AlgebraicProgram F) (Cₘ : ℝ) (nₘ : ℕ)
    (hM : MultipliesWithin M ω Cₘ nₘ) :
    ∃ (E : AlgebraicProgram F) (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
        ∃ (fuel : ℕ) (s : MachineState F),
          run E n (matrixEncoding A) fuel = some s ∧
          s.outputs = [phi A] ∧
          (max 1 n₀ ≤ n → (s.cost : ℝ) ≤ C * (n : ℝ)^ω) := by
  letI : DecidableEq F := Classical.decEq F
  refine ⟨OPS.m34Prog M nₘ, |OPS.plK ω Cₘ nₘ| + 1, 1, by positivity, ?_⟩
  intro n A hA
  obtain ⟨t, ⟨f, hf⟩, hout, hcost⟩ := OPS.m34_spec (n := n) (inp := matrixEncoding A) M hM hω hω3 A hA rfl
  refine ⟨f, t, hf, hout, fun h => (hcost (by omega)).trans ?_⟩
  have hnw : (0 : ℝ) ≤ (n : ℝ) ^ ω := by positivity
  nlinarith [le_abs_self (OPS.plK ω Cₘ nₘ)]

end OddPermSum.Evaluation
end

open OddPermSum.Evaluation

theorem solution {F : Type*} [Field F] [CharP F 2]
    (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (M : AlgebraicProgram F) (Cₘ : ℝ) (nₘ : ℕ)
    (hM : MultipliesWithin M ω Cₘ nₘ) :
    ∃ (E : AlgebraicProgram F) (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
        ∃ (fuel : ℕ) (s : MachineState F),
          run E n (matrixEncoding A) fuel = some s ∧
          s.outputs = [phi A] ∧
          (max 1 n₀ ≤ n → (s.cost : ℝ) ≤ C * (n : ℝ)^ω) :=
  OddPermSum.Evaluation.solution_test34 ω hω hω3 M Cₘ nₘ hM
