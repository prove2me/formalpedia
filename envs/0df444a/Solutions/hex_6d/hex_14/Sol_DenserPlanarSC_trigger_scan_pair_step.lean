-- Prove2me | solution 1 for DenserPlanarSC.trigger_scan_pair_step
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:40:07.602561+00:00
-- url     : https://prove2.me/submissions/08acfc78-9f4f-49c1-9a6b-bf0377dc1ee2

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}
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

private def dest : RGate w → Fin w
  | .not t | .cnot _ t | .toffoli _ _ t | .andUncompute _ _ t => t

private def Avoid (e : Fin w) (C : Circ w) := ∀ g ∈ C, dest g ≠ e
private lemma cat {e : Fin w} {C D : Circ w} (hc : Avoid e C) (hd : Avoid e D) :
    Avoid e (C ++ D) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc g) (hd g)

private def gateOR (a b p : Fin w) : Circ w := [.cnot a p,.cnot b p,.toffoli a b p]
private lemma runOR {a b p : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p) (s : W w) :
    evalCircuit (gateOR a b p) s = some (xorWire s p (s a || s b)) := by
  simp [evalCircuit,gateOR,RGate.apply,ab,ap,bp,xorWire]
  cases s a <;> cases s b <;> simp
private lemma noOR {a b p e : Fin w} (h : p ≠ e) : Avoid e (gateOR a b p) := by
  simp [Avoid,gateOR,dest,h]

private lemma undoXor (s : W w) (p t : Fin w) (h : p ≠ t) (b v : Bool) :
    xorWire (xorWire (xorWire s p b) t v) p b = xorWire s t v := by
  funext j
  by_cases hj : j = p
  · subst j; rw [xorAt,xorAway _ _ h,xorAt,xorAway _ _ h]; simp
  · rw [xorAway _ _ hj]
    simp [xorWire,Function.update_apply,hj,Ne.symm h]

private lemma undoOR {a b p t : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p)
    (at' : a ≠ t) (bt : b ≠ t) (pt : p ≠ t) (s : W w) (v : Bool) :
    evalCircuit (gateOR a b p) (xorWire (xorWire s p (s a || s b)) t v) =
    some (xorWire s t v) := by
  rw [runOR ab ap bp,xorAway _ _ at',xorAway _ _ bt,xorAway _ _ ap,xorAway _ _ bp,undoXor _ _ _ pt]

private def Ready (xs : List (Fin w)) (p q e : Fin w) : Prop :=
  xs.Nodup ∧ p ∉ xs ∧ q ∉ xs ∧ e ∉ xs ∧ p ≠ q ∧ p ≠ e ∧ q ≠ e
private def Result (xs : List (Fin w)) (p q e : Fin w) (C D : Circ w) :=
  Avoid e C ∧ Avoid e D ∧ toffoliCount C ≤ xs.length - 1 ∧ toffoliCount D ≤ xs.length - 1 ∧
  ∀ s : W w, ∃ u : W w, evalCircuit C s = some u ∧
    (s p = false → s q = false → u p = xs.any s) ∧
    ∀ t, t ∉ xs → t ≠ p → t ≠ q →
      u t = s t ∧ ∀ b, evalCircuit D (xorWire u t b) = some (xorWire s t b)

private lemma selfXor (s : W w) (i : Fin w) (b : Bool) :
    xorWire (xorWire s i b) i b = s := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · rw [xorAway _ _ h,xorAway _ _ h]
private lemma gated {a b t : Fin w} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) (s : W w) :
    evalCircuit [.toffoli a b t] s = some (xorWire s t (s a && s b)) := by
  simp [evalCircuit,RGate.apply,ab,at',bt]
private lemma undoAnd {a b p t : Fin w} (ab : a ≠ b) (ap : a ≠ p) (bp : b ≠ p)
    (at' : a ≠ t) (bt : b ≠ t) (pt : p ≠ t) (s : W w) (v : Bool) :
    evalCircuit [.toffoli a b p] (xorWire (xorWire s p (s a && s b)) t v) =
    some (xorWire s t v) := by
  rw [gated ab ap bp,xorAway _ _ at',xorAway _ _ bt,xorAway _ _ ap,xorAway _ _ bp,undoXor _ _ _ pt]

private lemma gateInv (g : RGate w) (s u : W w) (h : g.apply s = some u) :
    (match g with
      | .andUncompute a b t => RGate.toffoli a b t
      | f => f).apply u = some s := by
  cases g with
  | not t =>
    simp [RGate.apply] at h
    subst u; exact congrArg some (selfXor _ _ _)
  | cnot a t =>
    simp only [RGate.apply] at h
    split at h
    · next hat =>
        cases h
        simp [RGate.apply,hat,xorAway _ _ hat,selfXor]
    · contradiction
  | toffoli a b t =>
    simp only [RGate.apply] at h
    split at h
    · next cond =>
        obtain ⟨ab,at',bt⟩ := cond
        cases h
        simp [RGate.apply,ab,at',bt,xorAway _ _ at',xorAway _ _ bt,selfXor]
    · contradiction
  | andUncompute a b t =>
    simp only [RGate.apply] at h
    split at h
    · next cond =>
        obtain ⟨ab,at',bt,ht⟩ := cond
        cases h
        simp [RGate.apply,ab,at',bt,xorWire,← ht]
    · contradiction

private lemma uniqueInput (C : Circ w) {s v u : W w}
    (hs : evalCircuit C s = some u) (hv : evalCircuit C v = some u) : s = v := by
  induction C generalizing s v with
  | nil => exact Option.some.inj (hs.trans hv.symm)
  | cons g C ih =>
    have noneRun (L : Circ w) :
        L.foldl (fun r g => r.bind g.apply) (none : Option (W w)) = none := by
      induction L with
      | nil => rfl
      | cons g L h => exact h
    simp only [evalCircuit,List.foldl_cons,Option.bind_some] at hs hv
    cases h : g.apply s with
    | none => rw [h,noneRun] at hs; contradiction
    | some x =>
      cases k : g.apply v with
      | none => rw [k,noneRun] at hv; contradiction
      | some y =>
        rw [h] at hs
        rw [k] at hv
        have eq : x = y := ih hs hv
        subst y
        exact Option.some.inj ((gateInv g s x h).symm.trans (gateInv g v x k))

private lemma orDirty {e a b d t : Fin w} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ed : e ≠ d) (et : e ≠ t) (dt : d ≠ t) (at' : a ≠ t) (bt : b ≠ t) (s : W w) :
    evalCircuit (((gateOR a b d ++ [.toffoli e d t]) ++ gateOR a b d) ++ [.toffoli e d t]) s =
      some (xorWire s t (s e && (s a || s b))) := by
  have h := gated ed et dt (xorWire s d (s a || s b))
  rw [xorAt,xorAway _ _ ed] at h
  have H := chain (chain (chain (runOR ab ad bd s) h)
    (undoOR ab ad bd at' bt dt s _)) (gated ed et dt _)
  rw [H,xorAway _ _ et,xorAway _ _ dt]
  simp [xorWire]
  cases s e <;> cases s d <;> simp

private def Extra (zs : List (Fin w)) (p q A B : Fin w) :=
  A ∉ zs ∧ B ∉ zs ∧ A ≠ B ∧ A ≠ p ∧ A ≠ q ∧ B ≠ p ∧ B ≠ q


private def dirty (e a b d t : Fin w) : Circ w :=
  ((gateOR a b d ++ [.toffoli e d t]) ++ gateOR a b d) ++ [.toffoli e d t]
private lemma noAnd {a b t e : Fin w} (te : t ≠ e) : Avoid e [.toffoli a b t] := by
  simp [Avoid,dest,te]
private lemma noDirty {e x a b d t : Fin w} (de : d ≠ e) (te : t ≠ e) :
    Avoid e (dirty x a b d t) := cat (cat (cat (noOR de) (noAnd te)) (noOR de)) (noAnd te)


private lemma fire {A B H d p e : Fin w} (BH : B ≠ H) (Bd : B ≠ d) (Hd : H ≠ d)
    (Ad : A ≠ d) (Ap : A ≠ p) (dp : d ≠ p) (Bp : B ≠ p) (Hp : H ≠ p)
    (de : d ≠ e) (pe : p ≠ e) :
    Avoid e (dirty A B H d p) ∧
    (∀ s, evalCircuit (dirty A B H d p) s = some (xorWire s p (s A && (s B || s H)))) ∧
    ∀ (s : W w) t, t ≠ p → t ≠ A → t ≠ B → t ≠ H → ∀ v,
      evalCircuit (dirty A B H d p) (xorWire (xorWire s p (s A && (s B || s H))) t v) =
      some (xorWire s t v) := by
  have f := orDirty BH Bd Hd Ad Ap dp Bp Hp
  refine ⟨noDirty de pe,f,?_⟩
  intro s t tp tA tB tH v
  unfold dirty
  rw [f,xorAway _ _ (Ne.symm tA),xorAway _ _ (Ne.symm tB),xorAway _ _ (Ne.symm tH),
    xorAway _ _ Ap,xorAway _ _ Bp,xorAway _ _ Hp,undoXor _ _ _ (Ne.symm tp)]

private lemma makeTail (A B H d : Fin w) (xs : List (Fin w)) (p q e : Fin w)
    (h : Ready xs p q e) (extra : Extra xs p q A B)
    (more : Extra xs p q H d) (BH : B ≠ H) (Bd : B ≠ d) (Ad : A ≠ d) (de : d ≠ e) :
    ∃ C D : Circ w, Avoid e C ∧ Avoid e D ∧
    toffoliCount C ≤ xs.length + 4 ∧ toffoliCount D ≤ xs.length + 4 ∧
    ∀ s : W w, ∃ u : W w, evalCircuit C s = some u ∧
      (s p = false → s q = false → u p = (xs.any s || (s A && (s B || s H)))) ∧
      ∀ t, t ∉ xs → t ≠ p → t ≠ q →
        u t = s t ∧ (t ≠ A → t ≠ B → t ≠ H → ∀ b, evalCircuit D (xorWire u t b) = some (xorWire s t b)) := by
  obtain ⟨hn,hp,hq,he,pq,pe,qe⟩ := h
  obtain ⟨Ax,Bx,AB,Ap,Aq,Bp,Bq⟩ := extra
  obtain ⟨Hx,dx,Hd,Hp,Hq,dp,dq⟩ := more
  match heq : xs with
  | [] =>
    obtain ⟨hc,run,undo⟩ := fire BH Bd Hd Ad Ap dp Bp Hp de pe
    refine ⟨_,_,hc,hc,le_rfl,le_rfl,fun s => ⟨_,run s,by intro h _; simp [h],?_⟩⟩
    intro t _ tp _
    exact ⟨xorAway _ _ tp,undo s t tp⟩
  | [a] =>
    simp at hp hq
    have ap := Ne.symm hp
    have aq := Ne.symm hq
    obtain ⟨hc,run,undo⟩ := fire BH Bd Hd Ad Aq dq Bq Hq de qe
    refine ⟨_,_,cat hc (noOR (a := a) (b := q) pe),cat (noOR (a := a) (b := q) pe) hc,
      le_rfl,le_rfl,fun s => ⟨_,chain (run s) (runOR aq ap (Ne.symm pq) _),?_,?_⟩⟩
    · intro sp sq
      rw [xorAt,xorAway _ _ pq,xorAway _ _ aq,xorAt]
      simp [sp,sq]
    · intro t ht tp tq
      have at' : a ≠ t := by simp at ht; exact Ne.symm ht
      refine ⟨(xorAway _ _ tp).trans (xorAway _ _ tq),fun tA tB tH r => ?_⟩
      exact chain (undoOR aq ap (Ne.symm pq) at' (Ne.symm tq) (Ne.symm tp) _ r)
        (undo s t tq tA tB tH r)
  | a::b::ys =>
    let zs := ys

    have hh : a ≠ b ∧ a ∉ zs ∧ b ∉ zs ∧ zs.Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or] at hn
      unfold zs
      tauto
    have ev (i : Fin w) (hi : i ∉ a::b::ys) : i ≠ a ∧ i ≠ b ∧ i ∉ zs := by
      simp only [List.mem_cons,not_or] at hi
      exact ⟨hi.1,hi.2.1,by simpa [zs] using hi.2.2⟩
    obtain ⟨pa,pb,pz⟩ := ev p hp
    obtain ⟨qa,qb,qz⟩ := ev q hq
    obtain ⟨ea,eb,ez⟩ := ev e he
    obtain ⟨ab,az,bz,nz⟩ := hh
    obtain ⟨Aa,Ab,Az⟩ := ev A Ax
    obtain ⟨Ba,Bb,Bz⟩ := ev B Bx
    obtain ⟨Ha,Hb,Hz⟩ := ev H Hx
    obtain ⟨da,db,dz⟩ := ev d dx
    obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeTail A B H d zs a b e
      ⟨nz,az,bz,ez,ab,Ne.symm ea,Ne.symm eb⟩ ⟨Az,Bz,AB,Aa,Ab,Ba,Bb⟩ ⟨Hz,dz,Hd,Ha,Hb,da,db⟩ BH Bd Ad de
    refine ⟨(gateOR a b q ++ C) ++ gateOR q a p, (gateOR q a p ++ D) ++ gateOR a b q,
      cat (cat (noOR qe) hc) (noOR pe),cat (cat (noOR pe) hd) (noOR qe),?_,?_,?_⟩
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; unfold zs at tc; omega
    · have cost (i j k : Fin w) : toffoliCount (gateOR i j k) = 1 := rfl
      simp [cost]; unfold zs at td; omega
    intro s
    let v := xorWire s q (s a || s b)
    obtain ⟨u,hu,hit,off⟩ := run v
    have uq := (off q qz qa qb).1
    have up := (off p pz pa pb).1
    refine ⟨_,chain (chain (runOR ab (Ne.symm qa) (Ne.symm qb) s) hu)
      (runOR qa (Ne.symm pq) (Ne.symm pa) u),?_,?_⟩
    · intro sp sq
      have hx : zs.any v = zs.any s := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        apply exists_congr
        intro i
        by_cases hi : i ∈ zs
        · rw [show v i = s i from xorAway s _ (fun h => qz (h ▸ hi))]
        · simp [hi]
      have hq' : u q = (s a || s b) := by rw [uq]; simp [v,sq]
      have hp' : u p = false := by rw [up]; exact (xorAway _ _ pq).trans sp
      rw [xorAt,hq',hp']
      by_cases h : (s a || s b) = true
      · simp only [List.any_cons,← Bool.or_assoc,h]; simp
      have ha : s a = false := by cases ha : s a; rfl; simp [ha] at h
      have hb : s b = false := by cases hb : s b; rfl; simp [hb] at h
      rw [hit ((xorAway s _ (Ne.symm qa)).trans ha) ((xorAway s _ (Ne.symm qb)).trans hb),hx]
      rw [show v A = s A from xorAway _ _ Aq, show v B = s B from xorAway _ _ Bq, show v H = s H from xorAway _ _ Hq]
      simp [ha,hb,zs]
    · intro t ht tp tq
      obtain ⟨ta,tb,tz⟩ := ev t ht
      obtain ⟨ut,back⟩ := off t tz ta tb
      refine ⟨(xorAway _ _ tp).trans (ut.trans (xorAway _ _ tq)),fun tA tB tH r => ?_⟩
      exact chain (chain (undoOR qa (Ne.symm pq) (Ne.symm pa) (Ne.symm tq)
        (Ne.symm ta) (Ne.symm tp) u r) (back tA tB tH r))
        (undoOR ab (Ne.symm qa) (Ne.symm qb) (Ne.symm ta) (Ne.symm tb) (Ne.symm tq) s r)
termination_by xs.length
decreasing_by simp [heq]
theorem solution (w : ℕ) (gs : List (Fin w)) (A B H d z e : Fin w)
    (hn : (A::B::H::d::z::e::gs).Nodup) :
    ∃ C D : List (RGate w),
      (∀ g ∈ C ++ D, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ e) ∧
      toffoliCount C ≤ gs.length + 4 ∧ toffoliCount D ≤ gs.length + 4 ∧
      ∀ s : Fin w → Bool, s z = false →
      ∃ u : Fin w → Bool, evalCircuit C s = some u ∧
        (u z || u (gs.headD z)) = (gs.any s || (s A && (s B || s H))) ∧
        ∀ t, t ∉ gs → t ≠ z → u t = s t ∧
          (t ≠ A → t ≠ B → t ≠ H → ∀ b,
            evalCircuit D (xorWire u t b) = some (xorWire s t b)) := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  obtain ⟨⟨AB,AH,Ad,Az,Ae,Ag⟩,⟨BH,Bd,Bz,Be,Bg⟩,⟨Hd,Hz,He,Hg⟩,⟨dz,de,dg⟩,⟨ze,zg⟩,eg,ng⟩ := hn
  have avoid {C D : Circ w} (hc : Avoid e C) (hd : Avoid e D) := cat hc hd
  match gs with
  | [] =>
    obtain ⟨hc,run,undo⟩ := fire BH Bd Hd Ad Az dz Bz Hz de ze
    refine ⟨_,_,avoid hc hc,le_rfl,le_rfl,fun s sz => ⟨_,run s,by simp [sz],?_⟩⟩
    intro t _ tz
    exact ⟨xorAway _ _ tz,undo s t tz⟩
  | [a] =>
    obtain ⟨hc,run,undo⟩ := fire BH Bd Hd Ad Az dz Bz Hz de ze
    simp at zg
    refine ⟨_,_,avoid hc hc,by change 4 ≤ 5; decide,by change 4 ≤ 5; decide,
      fun s sz => ⟨_,run s,?_,?_⟩⟩
    · rw [List.headD_cons,xorAway _ _ (Ne.symm zg)]; simp [sz,Bool.or_comm]
    intro t _ tz
    exact ⟨xorAway _ _ tz,undo s t tz⟩
  | a::b::ys =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at ng zg eg Ag Bg Hg dg
    obtain ⟨⟨ab,ay⟩,by',ny⟩ := ng
    obtain ⟨za,zb,zy⟩ := zg
    obtain ⟨ea,eb,ey⟩ := eg
    obtain ⟨Aa,Ab,Ay⟩ := Ag
    obtain ⟨Ba,Bb,By⟩ := Bg
    obtain ⟨Ha,Hb,Hy⟩ := Hg
    obtain ⟨da,db,dy⟩ := dg
    obtain ⟨C,D,hc,hd,tc,td,run⟩ := makeTail A B H d ys a b e
      ⟨ny,ay,by',ey,ab,Ne.symm ea,Ne.symm eb⟩ ⟨Ay,By,AB,Aa,Ab,Ba,Bb⟩
      ⟨Hy,dy,Hd,Ha,Hb,da,db⟩ BH Bd Ad de
    refine ⟨gateOR a b z ++ C,D ++ gateOR a b z,
      avoid (cat (noOR ze) hc) (cat hd (noOR ze)),?_,?_,?_⟩
    · simp [show toffoliCount (gateOR a b z) = 1 by rfl]; omega
    · simp [show toffoliCount (gateOR a b z) = 1 by rfl]; omega
    intro s sz
    let v := xorWire s z (s a || s b)
    obtain ⟨u,hu,hit,off⟩ := run v
    refine ⟨u,chain (runOR ab (Ne.symm za) (Ne.symm zb) s) hu,?_,?_⟩
    · have uz : u z = (s a || s b) := by
        rw [(off z zy za zb).1]; simp [v,sz]
      rw [uz,List.headD_cons]
      by_cases h : (s a || s b) = true
      · simp only [List.any_cons,← Bool.or_assoc,h]; simp
      have ha : s a = false := by cases ha : s a; rfl; simp [ha] at h
      have hb : s b = false := by cases hb : s b; rfl; simp [hb] at h
      have hv : v = s := by simp [v,ha,hb,xorWire]
      rw [hit ((xorAway s _ (Ne.symm za)).trans ha) ((xorAway s _ (Ne.symm zb)).trans hb),hv]
      simp [ha,hb]
    intro t ht tz
    simp only [List.mem_cons,not_or] at ht
    obtain ⟨ta,tb,ty⟩ := ht
    obtain ⟨ut,back⟩ := off t ty ta tb
    refine ⟨ut.trans (xorAway _ _ tz),fun tA tB tH r => ?_⟩
    exact chain (back tA tB tH r)
      (undoOR ab (Ne.symm za) (Ne.symm zb) (Ne.symm ta) (Ne.symm tb) (Ne.symm tz) s r)
