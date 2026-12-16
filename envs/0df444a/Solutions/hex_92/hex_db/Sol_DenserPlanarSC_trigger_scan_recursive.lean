-- Prove2me | solution 1 for DenserPlanarSC.trigger_scan_recursive
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:54:28.784854+00:00
-- url     : https://prove2.me/submissions/f17938d3-98c1-4011-be4d-cce5aac8fe10

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}

private abbrev Mode (w : ℕ) := Option (Fin w)
private abbrev Circ (w : ℕ) := List (RGate w)
private def ena (m : Mode w) (s : W w) : Bool :=
  match m with
  | none => true
  | some c => s c
private def free (m : Mode w) (i : Fin w) := m ≠ some i
private def pulse (m : Mode w) (k : Bool) (x : Fin w) : Circ w :=
  if k then match m with
  | none => [.not x]
  | some c => [.cnot c x]
  else []

@[simp] private lemma countApp (C D : Circ w) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]
@[simp] private lemma pulseCost (m : Mode w) (k : Bool) (x : Fin w) :
    toffoliCount (pulse m k x) = 0 := by cases k <;> cases m <;> rfl

private lemma chain {C D : Circ w} {s t u : W w} (h : evalCircuit C s = some t)
    (g : evalCircuit D t = some u) : evalCircuit (C ++ D) s = some u := by
  unfold evalCircuit at *
  rw [List.foldl_append,h,g]

@[simp] private lemma xorAt (s : W w) (i : Fin w) (b : Bool) :
    xorWire s i b i = (s i ^^ b) := by simp [xorWire]
private lemma xorAway (s : W w) {i j : Fin w} (b : Bool) (h : j ≠ i) :
    xorWire s i b j = s j := Function.update_of_ne h _ _
private lemma enaXor {m : Mode w} {i : Fin w} (h : free m i) (s : W w) (b : Bool) :
    ena m (xorWire s i b) = ena m s := by
  cases m with
  | none => rfl
  | some c =>
    exact xorAway s b (show c ≠ i by simpa [free] using h)

private lemma pulseRun (m : Mode w) (k : Bool) (x : Fin w)
    (h : k = true → free m x) (s : W w) :
    evalCircuit (pulse m k x) s = some (xorWire s x (k && ena m s)) := by
  cases k with
  | false => simp [pulse,evalCircuit,xorWire]
  | true =>
    cases m with
    | none => rfl
    | some c =>
      have hn : c ≠ x := by simpa [free] using h
      simp [pulse,evalCircuit,RGate.apply,ena,hn]

private def maj (a b c : Bool) := ((a ^^ c) && (b ^^ c)) ^^ c

private structure Safe (m : Mode w) (k : Bool) (x r t : Fin w) : Prop where
  xr : x ≠ r
  xt : x ≠ t
  rt : r ≠ t
  fx : free m x
  fr : k = true → free m r
  ft : free m t

private def mask (m : Mode w) (k : Bool) (x r : Fin w) :=
  pulse m k x ++ pulse m k r
private def masked (s : W w) (x r : Fin w) (b : Bool) :=
  xorWire (xorWire s x b) r b

private lemma maskRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) :
    evalCircuit (mask m k x r) s = some (masked s x r (k && ena m s)) := by
  have H := chain (pulseRun m k x (fun _ => h.fx) s) (pulseRun m k r h.fr _)
  rw [enaXor h.fx] at H
  exact H

private lemma maskedEna {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) (b : Bool) :
    (k && ena m (masked s x r b)) = (k && ena m s) := by
  by_cases hk : k = true
  · rw [masked,enaXor (h.fr hk),enaXor h.fx]
  · simp [hk]

private lemma undoMask {x r t : Fin w} (hxr : x ≠ r) (hxt : x ≠ t) (hrt : r ≠ t)
    (s : W w) (b z : Bool) :
    masked (xorWire (masked s x r b) t z) x r b = xorWire s t z := by
  funext i
  by_cases hi : i = x
  · subst i; simp [masked,xorAway _ _ hxr,xorAway _ _ hxt]
  by_cases hj : i = r
  · subst i; simp [masked,xorAway _ _ (Ne.symm hxr),xorAway _ _ hrt]
  by_cases ht : i = t
  · subst i; simp [masked,xorAway _ _ hi,xorAway _ _ hj]
  simp [masked,xorAway _ _ hi,xorAway _ _ hj,xorAway _ _ ht]

private def core (undo : Bool) (m : Mode w) (k : Bool) (x r t : Fin w) : Circ w :=
  mask m k x r ++ [if undo then .andUncompute x r t else .toffoli x r t] ++ mask m k x r

private def prodBit (a b c : Bool) := (a ^^ c) && (b ^^ c)
private lemma coreRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (undo : Bool) (s : W w)
    (hu : undo = true → s t = prodBit (s x) (s r) (k && ena m s)) :
    evalCircuit (core undo m k x r t) s =
      some (xorWire s t (prodBit (s x) (s r) (k && ena m s))) := by
  let b := k && ena m s
  let z := prodBit (s x) (s r) b
  let u := masked s x r b
  have hp : (u x && u r) = z := by
    simp [u,masked,z,prodBit,xorAway _ _ h.xr,xorAway _ _ (Ne.symm h.xr)]
  have ht : u t = s t := by
    simp [u,masked,xorAway _ _ (Ne.symm h.xt),xorAway _ _ (Ne.symm h.rt)]
  have mid : evalCircuit [if undo then RGate.andUncompute x r t else .toffoli x r t] u =
      some (xorWire u t z) := by
    cases undo with
    | false => simp [evalCircuit,RGate.apply,h.xr,h.xt,h.rt,hp]
    | true =>
      have hz : u t = z := ht.trans (hu rfl)
      simp [evalCircuit,RGate.apply,h.xr,h.xt,h.rt,hp,hz,xorWire]
  have back := maskRun h (xorWire u t z)
  rw [enaXor h.ft,show (k && ena m u) = b from maskedEna h s b] at back
  have H := chain (chain (maskRun h s) mid) back
  rw [show masked (xorWire u t z) x r b = xorWire s t z from undoMask h.xr h.xt h.rt s b z] at H
  exact H

private def forward (m : Mode w) (k : Bool) (x r t : Fin w) :=
  core false m k x r t ++ pulse m k t
private def eraseCarry (m : Mode w) (k : Bool) (x r t : Fin w) :=
  pulse m k t ++ core true m k x r t

@[simp] private lemma maskCost (m : Mode w) (k : Bool) (x r : Fin w) :
    toffoliCount (mask m k x r) = 0 := by simp [mask]
@[simp] private lemma forwardCost (m : Mode w) (k : Bool) (x r t : Fin w) :
    toffoliCount (forward m k x r t) = 1 := by
  rw [forward,countApp,core,countApp,countApp,maskCost,pulseCost]; rfl
@[simp] private lemma eraseCost (m : Mode w) (k : Bool) (x r t : Fin w) :
    toffoliCount (eraseCarry m k x r t) = 0 := by
  rw [eraseCarry,countApp,core,countApp,countApp,maskCost,pulseCost]; rfl
private lemma forwardRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) :
    evalCircuit (forward m k x r t) s = some (xorWire s t (maj (s x) (s r) (k && ena m s))) := by
  have H := chain (coreRun h false s (by simp)) (pulseRun m k t (fun _ => h.ft) _)
  rw [enaXor h.ft] at H
  simpa [forward,xorWire,Bool.xor_assoc,maj,prodBit] using H

private lemma eraseRun {m : Mode w} {k : Bool} {x r t : Fin w}
    (h : Safe m k x r t) (s : W w) (ht : s t = maj (s x) (s r) (k && ena m s)) :
    evalCircuit (eraseCarry m k x r t) s = some (Function.update s t false) := by
  let u := xorWire s t (k && ena m s)
  have hu : u t = prodBit (u x) (u r) (k && ena m u) := by
    unfold u
    rw [xorAt,xorAway _ _ h.xt,xorAway _ _ h.rt,enaXor h.ft,ht]
    simp [maj,prodBit]
  have H := coreRun h true u (fun _ => hu)
  rw [← hu] at H
  have eq : xorWire u t (u t) = Function.update s t false := by simp [xorWire,u]
  rw [eq] at H
  exact chain (pulseRun m k t (fun _ => h.ft) s) H
private def dest : RGate w → Fin w
  | .not t | .cnot _ t | .toffoli _ _ t | .andUncompute _ _ t => t

private def Avoid (e : Fin w) (C : Circ w) := ∀ g ∈ C, dest g ≠ e
private lemma cat {e : Fin w} {C D : Circ w} (hc : Avoid e C) (hd : Avoid e D) :
    Avoid e (C ++ D) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hc g) (hd g)

private abbrev Scan := ∀ n : ℕ, W n → Bool → W n → W n
private def Law (F : Scan) :=
  ∀ (n : ℕ) (m x : W (n+1)) (r : Bool),
    F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
      (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))
private lemma noPulse {e x : Fin w} (k : Bool) (h : free (some e) x) :
    Avoid e (pulse (some e) k x) := by
  cases k <;> simp_all [Avoid,pulse,free,dest,ne_comm]

private lemma noCarry {e x r t : Fin w} {k : Bool} (s : Safe (some e) k x r t)
    (hr : k = true → free (some e) r) :
    Avoid e (forward (some e) k x r t) ∧ Avoid e (eraseCarry (some e) k x r t) := by
  have hm : Avoid e (mask (some e) k x r) := by
    apply cat (noPulse _ s.fx)
    cases k with
    | false => simp [pulse,Avoid]
    | true => exact noPulse _ (hr rfl)
  have ht : t ≠ e := by simpa [free,ne_comm] using s.ft
  have hc (b : Bool) : Avoid e (core b (some e) k x r t) := by
    apply cat _ hm
    apply cat hm
    cases b <;> simp [Avoid,dest,ht]
  exact ⟨cat (hc false) (noPulse _ s.ft),cat (noPulse _ s.ft) (hc true)⟩


variable {N K : ℕ}
private abbrev Slots := ℕ → Bool
private structure Line (N K w : ℕ) where
  e : Fin w
  flag : W (N+2) → ℕ → Bool
  state : W (N+2) → ℕ → Slots → W w

private def fresh (a : Slots) (h l : ℕ) := ∀ q, h < q → q ≤ h+l → a q = false

private def Block (M : Line N K w) (i r p h l : ℕ) (C D : Circ w) :=
  Avoid M.e C ∧ Avoid M.e D ∧ toffoliCount C = l+1 ∧ toffoliCount D = l ∧
  ∀ (v : W (N+2)) (a : Slots), a 0 = v 0 → a r = M.flag v i → a p = false →
    fresh a h l →
    let u := Function.update a p (M.flag v (i+(l+1)))
    (∀ t, i+(l+1) ≤ t → evalCircuit C (M.state v t a) = some (M.state v t u)) ∧
    evalCircuit D (M.state v (i+(l+1)) u) = some (M.state v i a)

private def Atomic (M : Line N K w) :=
  ∀ (i r p : ℕ), i < N → r ≤ K → 0 < p → p ≤ K → r ≠ p → (r = 0 → i = 0) →
    ∃ C D E : Circ w, Block M i r p p 0 C D ∧ Avoid M.e E ∧ toffoliCount E = 0 ∧
      ∀ (v : W (N+2)) (a : Slots), a 0 = v 0 → a r = M.flag v i → a p = false →
        ∀ t, i+1 ≤ t →
        evalCircuit E (M.state v t (Function.update a p (M.flag v (i+1)))) =
          some (M.state v t a)

private def Span (M : Line N K w) (i r p h l k : ℕ) (C D E : Circ w) :=
  Avoid M.e C ∧ Avoid M.e D ∧ Avoid M.e E ∧ toffoliCount D = toffoliCount E ∧
  toffoliCount C + toffoliCount D ≤ 3^k ∧
  ∀ (v : W (N+2)) (a : Slots), a 0 = v 0 → a r = M.flag v i → a p = false →
    fresh a h k →
    let u := Function.update a p (M.flag v (i+l))
    (∀ t, i+l ≤ t → evalCircuit C (M.state v t a) = some (M.state v t u)) ∧
    evalCircuit D (M.state v (i+l) u) = some (M.state v i a) ∧
    ∀ t, i+l ≤ t → evalCircuit E (M.state v t u) = some (M.state v t a)

private lemma spanBuild (M : Line N K w) (one : Atomic M) (k l i r p h : ℕ)
    (pos : 0 < l) (cap : l ≤ 2^k) (len : i+l ≤ N) (space : h+k ≤ K)
    (rh : r ≤ h) (pp : 0 < p) (ph : p ≤ h) (rp : r ≠ p) (start : r = 0 → i = 0) :
    ∃ C D E, Span M i r p h l k C D E := by
  induction k generalizing l i r p h with
  | zero =>
    have hl : l = 1 := by simp at cap; omega
    subst l
    obtain ⟨C,D,E,⟨ac,ad,cc,cd,run⟩,ae,ce,erase⟩ :=
      one i r p len (by omega) pp (by omega) rp start
    refine ⟨C,D,E,ac,ad,ae,by omega,by simp [cc,cd],?_⟩
    intro v a z f t _
    have H := run v a z f t (by intro j hj hk; omega)
    exact ⟨H.1,H.2,erase v a z f t⟩
  | succ k ih =>
    rw [pow_succ] at cap
    by_cases small : l ≤ 2^k
    · obtain ⟨C,D,E,ac,ad,ae,eq,c,go⟩ := ih l i r p h pos small len (by omega) rh pp ph rp start
      refine ⟨C,D,E,ac,ad,ae,eq,by rw [pow_succ]; omega,?_⟩
      exact fun v a z f t u => go v a z f t (fun j hj hk => u j hj (by omega))
    let b := 2^k
    let m := l-b
    have bp : 0 < b := pow_pos (by decide) _
    have split : i+b+m = i+l := by unfold m b; omega
    obtain ⟨A,B,F,aa,ab,af,eqA,ca,run⟩ :=
      ih b i r (h+1) (h+1) bp le_rfl (by omega) (by omega) (by omega) (by omega)
        le_rfl (by omega) start
    obtain ⟨C,D,E,ac,ad,ae,eqC,cc,go⟩ :=
      ih m (i+b) (h+1) p (h+1) (by omega) (by unfold b at *; omega) (by omega)
        (by omega) le_rfl pp (by omega) (by omega) (by omega)
    refine ⟨(A ++ C) ++ F,(A ++ D) ++ B,(A ++ E) ++ F,
      cat (cat aa ac) af,cat (cat aa ad) ab,cat (cat aa ae) af,
      by simp only [countApp]; omega,by simp only [countApp,pow_succ]; omega,?_⟩
    intro v s z u t f
    have clean := f (h+1) (by omega) (by omega)
    have sf : fresh s (h+1) k := fun j hj hk => f j (by omega) (by omega)
    let x := Function.update s (h+1) (M.flag v (i+b))
    have xp : x p = false := (Function.update_of_ne (by omega : p ≠ h+1) _ _).trans t
    have xf : fresh x (h+1) k := by
      intro j hj hk
      exact (Function.update_of_ne (by omega : j ≠ h+1) _ _).trans (sf j hj hk)
    have fst := run v s z u clean sf
    have nxt := go v x (by simp [x,z]) (by simp [x]) xp xf
    dsimp only at fst nxt ⊢
    rw [split] at nxt
    let y := Function.update s p (M.flag v (i+l))
    have yz : y 0 = v 0 := (Function.update_of_ne (by omega : 0 ≠ p) _ _).trans z
    have yr : y r = M.flag v i := (Function.update_of_ne rp _ _).trans u
    have yh : y (h+1) = false := (Function.update_of_ne (by omega : h+1 ≠ p) _ _).trans clean
    have yf : fresh y (h+1) k := by
      intro j hj hk
      exact (Function.update_of_ne (by omega : j ≠ p) _ _).trans (sf j hj hk)
    have swap : Function.update y (h+1) (M.flag v (i+b)) =
        Function.update x p (M.flag v (i+l)) := by
      funext j
      by_cases hj : j = p
      · subst j; simp [x,y,show p ≠ h+1 by omega]
      · simp [x,y,Function.update_apply,hj]
    have again := run v y yz yr yh yf
    dsimp only at again
    rw [swap] at again
    refine ⟨fun t ht => ?_,?_,fun t ht => ?_⟩
    · exact chain (chain (fst.1 t (by omega)) (nxt.1 t ht)) (again.2.2 t (by omega))
    · exact chain (chain (again.1 _ (by omega)) nxt.2.1) fst.2.1
    · exact chain (chain (again.1 t (by omega)) (nxt.2.2 t ht)) (fst.2.2 t (by omega))

private def Direct (M : Line N K w) (d : ℕ) :=
  ∀ r : ℕ, r ≤ K → (r=0 → d=0) →
  ∃ C : Circ w, Avoid M.e C ∧ toffoliCount C = 1 ∧
    ∀ (v : W (N+2)) (a : Slots), a 0 = v 0 → a r = M.flag v d →
    evalCircuit C (M.state v (d+1) a) = some (M.state v d a)

private lemma schedule (M : Line N K w) (one : Atomic M) (k n r i : ℕ)
    (space : r+k ≤ K) (len : i+n ≤ N) (start : r = 0 → i = 0)
    (cap : n < 2^k) (top : Direct M (i+n)) :
    ∃ C : Circ w, Avoid M.e C ∧ 2 * toffoliCount C ≤ 3^k+1 ∧
      ∀ (v : W (N+2)) (a : Slots), a 0 = v 0 → a r = M.flag v i → fresh a r k →
        evalCircuit C (M.state v (i+n+1) a) = some (M.state v i a) := by
  induction k generalizing n r i with
  | zero =>
    have : n = 0 := by simp at cap; omega
    subst n
    obtain ⟨C,hc,tc,go⟩ := top r (by omega) start
    exact ⟨C,hc,by simp [tc],fun v a z u _ => go v a z u⟩
  | succ k ih =>
    cases n with
    | zero =>
      obtain ⟨C,hc,tc,go⟩ := top r (by omega) start
      have positive : 0 < 3^k := pow_pos (by decide) _
      exact ⟨C,hc,by rw [tc,pow_succ]; omega,fun v a z u _ => go v a z u⟩
    | succ n =>
      rw [pow_succ] at cap
      let l := min (2^k-1) n
      have pos : 0 < 2^k := pow_pos (by decide) _
      have hl : l+1 ≤ 2^k := by unfold l; omega
      have hn : l ≤ n := min_le_right _ _
      have smaller : n-l < 2^k := by unfold l; omega
      obtain ⟨C,D,E,ac,ad,_,_,cc,run⟩ :=
        spanBuild M one k (l+1) i r (r+1) (r+1) (by omega) hl (by omega) (by omega)
          (by omega) (by omega) le_rfl (by omega) start
      obtain ⟨L,al,cl,go⟩ := ih (n-l) (r+1) (i+(l+1)) (by omega) (by omega) (by omega) smaller
        (by rw [show i+(l+1)+(n-l) = i+n.succ by omega]; exact top)
      refine ⟨(C ++ L) ++ D,cat (cat ac al) ad,?_,?_⟩
      · rw [countApp,countApp,pow_succ]
        unfold l at *
        omega
      intro v a az ar clean
      have fst := run v a az ar (clean (r+1) (by omega) (by omega))
        (fun j hj hj' => clean j (by omega) (by omega))
      let b := Function.update a (r+1) (M.flag v (i+(l+1)))
      have freeSlots : fresh b (r+1) k := by
        intro j hj hj'
        exact (Function.update_of_ne (by omega : j ≠ r+1) _ _).trans (clean j (by omega) (by omega))
      have rest := go v b (by simp [b,az]) (by simp [b]) freeSlots
      rw [show i+(l+1)+(n-l) = i+n.succ by omega] at rest
      exact chain (chain (fst.1 _ (by omega)) rest) fst.2.1

private def readB (x : W n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else false
private lemma readAt (x : W n) (i : Fin n) : readB x i.val = x i := by simp [readB]
private lemma readSucc (x : W (n+1)) (i : ℕ) :
    readB x (i+1) = readB (Fin.tail x) i := by
  by_cases h : i < n
  · rw [readB,readB,dif_pos h,dif_pos (by omega)]; rfl
  · simp [readB,h]

private def nextB (m x r : Bool) := if m then x && r else x || r
private def flow (m x : W n) (r : Bool) : ℕ → Bool
  | 0 => r
  | i+1 => nextB (readB m i) (readB x i) (flow m x r i)
private lemma tailFlow (m x : W (n+1)) (r : Bool) (i : ℕ) :
    flow m x r (i+1) = flow (Fin.tail m) (Fin.tail x) (nextB (m 0) (x 0) r) i := by
  induction i with
  | zero => simp [flow,readB]
  | succ i ih => rw [flow,ih,readSucc,readSucc]; rfl

private def Fscan : Scan := fun _ m r x i => x i ^^ (m i && flow m x r i.val)
private lemma lawScan : Law Fscan := by
  intro n m x r
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; rfl
  | succ i =>
    rw [Fin.cons_succ]
    simp only [Fscan,Fin.val_succ,tailFlow]; rfl

private def word (v : W (N+2)) : W N := Fin.tail (Fin.tail v)
private def flagB (m : W N) (v : W (N+2)) : ℕ → Bool
  | 0 => v 0
  | i+1 => v 0 && flow m (word v) (Fin.tail v 0) i
private def kind (m : W N) : ℕ → Bool
  | 0 => false
  | i+1 => !(readB m i)

private lemma flagStep (m : W N) (v : W (N+2)) (i : Fin N) :
    flagB m v (i.val+1) =
      maj (v i.castSucc.succ) (flagB m v i.val) (kind m i.val && v 0) := by
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero =>
    change (v 0 && Fin.tail v 0) = maj (Fin.tail v 0) (v 0) false
    simp [maj,Bool.and_comm]
  | succ i =>
    simp only [flagB,kind,flow]
    have he : readB (word v) i = v (⟨i+1,hi⟩ : Fin N).castSucc.succ := by
      rw [readB,dif_pos (by omega)]; rfl
    rw [he]
    generalize flow m (word v) (Fin.tail v 0) i = b
    cases v 0 <;> cases readB m i <;> cases v (⟨i+1,hi⟩ : Fin N).castSucc.succ <;> cases b <;> rfl

private def answer (m : W N) (v : W (N+2)) : W (N+2) :=
  Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
    (if v 0 then Fscan N m (Fin.tail v 0) (word v) else word v))
private lemma answerAt (m : W N) (v : W (N+2)) (i : Fin N) :
    answer m v i.succ.succ = (v i.succ.succ ^^ (m i && flagB m v (i.val+1))) := by
  simp only [answer,Fin.cons_succ,flagB]
  cases v 0 <;> simp [Fscan,word,Fin.tail]

private def dataAt (m : W N) (v : W (N+2)) (b : ℕ) : W (N+2) :=
  fun i => if i.val < b+2 then v i else answer m v i
private lemma dataZero (m : W N) (v : W (N+2)) : dataAt m v 0 = answer m v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [dataAt,answer]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [dataAt,answer,Fin.tail]
    | succ i => simp [dataAt]
private lemma dataEnd (m : W N) (v : W (N+2)) : dataAt m v N = v := by
  funext i; exact if_pos i.isLt

private lemma dataStep (m : W N) (v : W (N+2)) (i : Fin N) :
    xorWire (dataAt m v (i.val+1)) i.succ.succ (m i && flagB m v (i.val+1)) = dataAt m v i.val := by
  funext j
  by_cases h : j = i.succ.succ
  · subst j; rw [xorAt]; simp [dataAt,answerAt]
  · rw [xorAway _ _ h]
    have ne : j.val ≠ i.val+2 := fun he => h (Fin.ext he)
    unfold dataAt; split_ifs <;> first | rfl | omega

private lemma dataCut (m : W N) (v : W (N+2)) (d : ℕ)
    (tailOff : ∀ i : Fin N, d ≤ i.val → m i = false) : dataAt m v d = v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [dataAt]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [dataAt]
    | succ i =>
      unfold dataAt
      split
      · rfl
      · next h => simp [answerAt,tailOff i (by simp at h; omega)]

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

private abbrev Width (N K : ℕ) := N+2+K+0
private def wire (N K r : ℕ) (hr : r ≤ K) : Fin (Width N K) :=
  if h : 0 < r then anc (N+2) (⟨r-1,by omega⟩ : Fin K) else dat K (0 : Fin (N+2))
private def stateB (K : ℕ) (m : W N) (v : W (N+2)) (b : ℕ) (a : Slots) :=
  layout (dataAt m v b) (fun j : Fin K => a (j.val+1)) (fun _ : Fin 0 => false)
private def engine (K : ℕ) (m : W N) : Line N K (Width N K) :=
  ⟨dat K 0,flagB m,stateB K m⟩

private lemma rdD (m : W N) (v : W (N+2)) (b : ℕ) (a : Slots) (i : Fin (N+2)) :
    stateB K m v b a (dat K i) = dataAt m v b i := by
  simp only [stateB,layout,dat,Fin.append_left]
private lemma rdA (m : W N) (v : W (N+2)) (b : ℕ) (a : Slots) (i : Fin K) :
    stateB K m v b a (anc (N+2) i) = a (i.val+1) := by
  simp only [stateB,layout,anc,Fin.append_left,Fin.append_right]
private lemma rdE (m : W N) (v : W (N+2)) (b : ℕ) (a : Slots) :
    stateB K m v b a (dat K 0) = v 0 := by rw [rdD]; simp [dataAt]
private lemma rdW (m : W N) (v : W (N+2)) (b : ℕ) (a : Slots) (az : a 0 = v 0)
    (r : ℕ) (hr : r ≤ K) : stateB K m v b a (wire N K r hr) = a r := by
  unfold wire; split
  · rw [rdA]; congr 1; simp; omega
  · next h =>
      rw [rdE,← az,show r = 0 by omega]

private lemma updW (m : W N) (v : W (N+2)) (b : ℕ) (a : Slots)
    (p : ℕ) (pp : 0 < p) (hp : p ≤ K) (c : Bool) :
    Function.update (stateB K m v b a) (wire N K p hp) c =
    stateB K m v b (Function.update a p c) := by
  rw [wire,dif_pos pp]
  funext j
  cases j using Fin.addCases with
  | right i => exact Fin.elim0 i
  | left i =>
    cases i using Fin.addCases with
    | left l =>
      change Function.update (stateB K m v b a) (anc (N+2) (⟨p-1,by omega⟩ : Fin K)) c (dat K l) = stateB _ _ _ _ _ (dat K l)
      rw [Function.update_of_ne (different _ _),rdD,rdD]
    | right l =>
      change Function.update (stateB K m v b a) (anc (N+2) (⟨p-1,by omega⟩ : Fin K)) c (anc (N+2) l) = stateB _ _ _ _ _ (anc (N+2) l)
      rw [rdA]
      by_cases h : l.val+1 = p
      · have eq : l = (⟨p-1,by omega⟩ : Fin K) := Fin.ext (by simp; omega)
        rw [h,Function.update_self,eq,Function.update_self]
      · have ne : l ≠ (⟨p-1,by omega⟩ : Fin K) := by intro he; have := congrArg Fin.val he; simp at this; omega
        rw [Function.update_of_ne ((ancInj _).ne ne),rdA,Function.update_of_ne h]

private lemma updD (m : W N) (v : W (N+2)) (a : Slots) (i : Fin N) :
    xorWire (stateB K m v (i.val+1) a) (dat K i.succ.succ) (m i && flagB m v (i.val+1)) =
    stateB K m v i.val a := by
  funext j
  cases j using Fin.addCases with
  | right l => exact Fin.elim0 l
  | left l =>
    cases l using Fin.addCases with
    | left u =>
      change xorWire _ _ _ (dat K u) = stateB _ _ _ _ _ (dat K u)
      have H := congrFun (dataStep m v i) u
      by_cases h : u = i.succ.succ
      · subst u; rw [xorAt,rdD,rdD]; rw [xorAt] at H; exact H
      · rw [xorAway _ _ ((datInj K).ne h),rdD,rdD]; rw [xorAway _ _ h] at H; exact H
    | right u =>
      change xorWire _ _ _ (anc (N+2) u) = stateB _ _ _ _ _ (anc (N+2) u)
      rw [xorAway _ _ (Ne.symm (different _ _)),rdA,rdA]

private lemma atomicB (K : ℕ) (m : W N) : Atomic (engine K m) := by
  intro i r p hi hr pp hp rp first
  let j : Fin N := ⟨i,hi⟩
  let x := dat K j.castSucc.succ
  let y := dat K j.succ.succ
  let e := dat K (0 : Fin (N+2))
  let R := wire N K r hr
  let P := wire N K p hp
  let k := kind m i
  have pd (l : Fin (N+2)) : dat K l ≠ P := by
    unfold P wire; rw [dif_pos pp]; exact different _ _
  have rd (l : Fin (N+2)) (hl : l ≠ 0) : dat K l ≠ R := by
    unfold R wire; split
    · exact different _ _
    · exact (datInj _).ne hl
  have nrp : R ≠ P := by
    unfold R P wire; rw [dif_pos pp]; split
    · apply (ancInj _).ne
      intro he; have := congrArg Fin.val he; simp at this; omega
    · exact different _ _
  have xe : e ≠ x := (datInj _).ne (Ne.symm (Fin.succ_ne_zero _))
  have ye : e ≠ y := (datInj _).ne (Ne.symm (Fin.succ_ne_zero _))
  have safe : Safe (some e) k x R P := by
    refine ⟨rd _ (Fin.succ_ne_zero _),pd _,nrp,by simpa [free] using xe,?_,by simpa [free] using pd 0⟩
    intro hk
    have hpos : 0 < r := by
      by_contra! hz
      have he := first (by omega)
      simp [k,he,kind] at hk
    simp only [free,ne_eq,Option.some.injEq]
    unfold R wire
    rw [dif_pos hpos]
    exact different _ _
  obtain ⟨nf,nb⟩ := noCarry safe safe.fr
  let C := forward (some e) k x R P
  let E := eraseCarry (some e) k x R P
  let T := pulse (some P) (m j) y
  have nt : Avoid e T := by cases h : m j <;> simp [T,h,pulse,Avoid,dest,Ne.symm ye]
  have formula (v : W (N+2)) (a : Slots) (az : a 0 = v 0) (ar : a r = flagB m v i)
      (b : ℕ) (hb : i ≤ b) :
      let s := stateB K m v b a
      maj (s x) (s R) (k && ena (some e) s) = flagB m v (i+1) := by
    dsimp only [x,R,ena,e]
    rw [rdD,rdW _ _ _ _ az,ar,rdE]
    have hx : dataAt m v b j.castSucc.succ = v j.castSucc.succ :=
      if_pos (by simp [j]; omega)
    rw [hx]; exact (flagStep m v j).symm
  have erase (v : W (N+2)) (a : Slots) (az : a 0 = v 0) (ar : a r = flagB m v i)
      (ap : a p = false) (b : ℕ) (hb : i ≤ b) :
      evalCircuit E (stateB K m v b (Function.update a p (flagB m v (i+1)))) =
        some (stateB K m v b a) := by
    let u := Function.update a p (flagB m v (i+1))
    have uz : u 0 = v 0 := (Function.update_of_ne (by omega : 0 ≠ p) _ _).trans az
    have ur : u r = flagB m v i := (Function.update_of_ne rp _ _).trans ar
    have H := eraseRun safe (stateB K m v b u) (by
      rw [formula v u uz ur b hb]
      unfold P
      rw [rdW _ _ _ _ uz]; simp [u])
    unfold P at H
    rw [updW _ _ _ _ _ pp] at H
    have heq : Function.update u p false = a := by
      unfold u; rw [Function.update_idem,← ap,Function.update_eq_self]
    rw [heq] at H
    exact H
  refine ⟨C,T ++ E,E,⟨nf,cat nt nb,forwardCost _ _ _ _ _,by simp [T,E],?_⟩,nb,eraseCost _ _ _ _ _,fun v a az ar ap b hb => erase v a az ar ap b (by omega)⟩
  intro v a az ar ap _
  constructor
  · intro b hb
    have H := forwardRun safe (stateB K m v b a)
    rw [formula v a az ar b (by omega),xorWire] at H
    unfold P at H
    rw [rdW _ _ _ _ az,ap,Bool.false_xor,updW _ _ _ _ _ pp] at H
    exact H
  · let u := Function.update a p (flagB m v (i+1))
    have uz : u 0 = v 0 := (Function.update_of_ne (by omega : 0 ≠ p) _ _).trans az
    have H := pulseRun (some P) (m j) y (fun _ => by simp only [free,ne_eq,Option.some.injEq]; exact Ne.symm (pd j.succ.succ))
      (stateB K m v (i+1) u)
    simp only [ena,P,rdW _ _ _ _ uz,show u p = flagB m v (i+1) by simp [u]] at H
    have hdata : xorWire (stateB K m v (i+1) u) y (m j && flagB m v (i+1)) =
        stateB K m v i u := updD m v u j
    rw [hdata] at H
    exact chain H (erase v a az ar ap i (by omega))

private lemma directB (K : ℕ) (m : W N) (j : Fin N) (hj : m j = true) :
    Direct (engine K m) j.val := by
  intro r hr first
  let i := j.val
  let x := dat K j.castSucc.succ
  let y := dat K j.succ.succ
  let e := dat K (0 : Fin (N+2))
  let R := wire N K r hr
  let k := kind m i
  have rd (l : Fin (N+2)) (hl : l ≠ 0) : dat K l ≠ R := by
    unfold R wire; split
    · exact different _ _
    · exact (datInj _).ne hl
  have nrp : R ≠ y := Ne.symm (rd _ (Fin.succ_ne_zero _))
  have xy : x ≠ y := (datInj K).ne (by intro he; have H := congrArg Fin.val he; simp at H)
  have xe : e ≠ x := (datInj _).ne (Ne.symm (Fin.succ_ne_zero _))
  have ye : e ≠ y := (datInj _).ne (Ne.symm (Fin.succ_ne_zero _))
  have safe : Safe (some e) k x R y := by
    refine ⟨rd _ (Fin.succ_ne_zero _),xy,nrp,by simpa [free] using xe,?_,by simpa [free] using ye⟩
    intro hk
    have hpos : 0 < r := by
      by_contra! hz
      have he := first (by omega)
      simp [k,i,he,kind] at hk
    simp only [free,ne_eq,Option.some.injEq]
    unfold R wire
    rw [dif_pos hpos]
    exact different _ _
  obtain ⟨nf,_⟩ := noCarry safe safe.fr
  have formula (v : W (N+2)) (a : Slots) (az : a 0 = v 0) (ar : a r = flagB m v i)
      (b : ℕ) (hb : i ≤ b) :
      let s := stateB K m v b a
      maj (s x) (s R) (k && ena (some e) s) = flagB m v (i+1) := by
    dsimp only [x,R,ena,e]
    rw [rdD,rdW _ _ _ _ az,ar,rdE]
    have hx : dataAt m v b j.castSucc.succ = v j.castSucc.succ :=
      if_pos (by simp [i] at *; omega)
    rw [hx]; exact (flagStep m v j).symm
  refine ⟨_,nf,forwardCost _ _ _ _ _,?_⟩
  intro v a az ar
  have H := forwardRun safe (stateB K m v (i+1) a)
  rw [formula v a az ar (i+1) (by omega)] at H
  have U := updD (K:=K) m v a j
  rw [hj,Bool.true_and] at U
  rw [show xorWire (stateB K m v (i+1) a) y (flagB m v (i+1)) = stateB K m v i a from U] at H
  exact H
theorem solution :
    ∃ F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool,
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n k : ℕ) (m : Fin n → Bool) (j : Fin n), m j = true →
    (∀ i : Fin n, j.val+1 ≤ i.val → m i = false) → j.val < 2^k →
    ∃ C : List (RGate (n+2+k+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := k) (e := 0) C (fun _ => True)
        (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
          (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
           else Fin.tail (Fin.tail v)))) ∧
      toffoliCount C ≤ (3^k+1)/2 := by
  refine ⟨Fscan,lawScan,?_⟩
  intro n k m j hj tailOff cap
  obtain ⟨C,noC,cost,run⟩ := schedule (engine k m) (atomicB k m) k j.val 0 0
    (by omega) (by omega) (by simp) cap (by simpa using directB k m j hj)
  refine ⟨C,?_,?_,by omega⟩
  · intro g hg
    specialize noC g hg
    cases g <;> exact noC
  intro v _ δ
  let a : Slots := fun i => if i = 0 then v 0 else false
  have clean : fresh a 0 k := by intro i hi _; simp [a,hi.ne']
  have H := run v a rfl rfl clean
  have hd : δ = fun _ => false := funext fun i => Fin.elim0 i
  rw [hd]
  simp only [engine,Nat.zero_add,stateB,dataCut m v (j.val+1) tailOff,dataZero,a,Nat.succ_ne_zero,if_false] at H
  exact H
