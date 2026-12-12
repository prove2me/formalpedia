-- Prove2me | solution 1 for P06FirstOneExactRecoding
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:15:26.815409+00:00
-- url     : https://prove2.me/submissions/8bcd5844-21e9-45a3-8be5-ad847344275c

import Definitions.hex_51.hex_86.Def_P06FirstOne

namespace FirstHit
open Gates Template
variable {k n : Nat} {ext : Bool}
abbrev Cube (n : Nat) := Fin n → Bool

def insertBit (b : Bool) (v : Cube n) : Cube (n+1) := Fin.cases b v

def parity : (n : Nat) → (Cube n → Bool) → Bool
  | 0, f => f (fun _ => false)
  | n+1, f => xor (parity n (fun v => f (insertBit false v))) (parity n (fun v => f (insertBit true v)))

theorem parity_xor (f g : Cube n → Bool) : parity n (fun v => xor (f v) (g v)) = xor (parity n f) (parity n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,parity]
    rw [ih (fun v => f (insertBit false v)) (fun v => g (insertBit false v)),
        ih (fun v => f (insertBit true v)) (fun v => g (insertBit true v))]
    exact (by decide : ∀ u v w x : Bool, xor (xor u v) (xor w x) = xor (xor u w) (xor v x)) _ _ _ _

theorem parity_omitted (j : Fin n) (f : Cube n → Bool)
    (h : ∀ x y, (∀ i, i ≠ j → x i = y i) → f x = f y) : parity n f = false := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [parity]
    refine Fin.cases ?_ (fun j => ?_) j h
    · intro hp
      have he : (fun v => f (insertBit false v)) = (fun v => f (insertBit true v)) := by
        funext v
        apply hp
        intro i
        refine Fin.cases ?_ (fun _ _ => rfl) i
        exact fun hh => (hh rfl).elim
      rw [he]; simp
    · intro hp
      have hz (b : Bool) : parity n (fun v => f (insertBit b v)) = false := by
        apply ih j
        intro x y e
        apply hp
        intro i
        refine Fin.cases (fun _ => rfl) (fun i hi => ?_) i
        exact e i (by intro w; subst i; exact hi rfl)
      rw [hz,hz]; rfl

theorem parity_constant (n : Nat) (b : Bool) : parity (n+1) (fun _ => b) = false := by
  rw [parity]; simp

theorem parity_point (f : Cube n → Bool) (h : ∀ x, f x = true ↔ ∀ i, x i = false) : parity n f = true := by
  induction n with
  | zero => exact (h _).mpr fun _ => rfl
  | succ n ih =>
    have eq : (fun v => f (insertBit true v)) = (fun _ => false) := by
      funext v
      cases he : f (insertBit true v) with
      | false => rfl
      | true => have bad : true = false := (h _).mp he 0; contradiction
    rw [parity,eq,ih (fun v => f (insertBit false v)) (by
      intro x; rw [h]; constructor
      · exact fun p i => p i.succ
      · intro p i; exact Fin.cases rfl (fun j => p j) i)]
    cases n with
    | zero => rfl
    | succ n => rw [parity_constant]; rfl

theorem parity_or (hn : 0 < n) (f : Cube n → Bool)
    (h : ∀ x, f x = false ↔ ∀ i, x i = false) : parity n f = true := by
  have e := parity_point (fun x => xor (f x) true) (by intro x; simp [h])
  rw [parity_xor] at e
  cases n with
  | zero => omega
  | succ n => simpa [parity_constant] using e

theorem cover_size (m : Nat) (l : List Nat) (h : ∀ i, i < m → i ∈ l) : m ≤ l.length := by
  induction m generalizing l with
  | zero => omega
  | succ m ih =>
    have sub : m ≤ (l.erase m).length := ih _ fun i hi =>
      (List.mem_erase_of_ne (by omega : i ≠ m)).mpr (h i (by omega))
    have hh := h m (by omega)
    have hm := List.length_pos_of_mem hh
    rw [List.length_erase_of_mem hh] at sub
    omega

/-- No word shorter than the number of bits can see every bit if each
    source atom depends on just one bit. This includes nonlinear words. -/
theorem cube_lower {d : Nat} (hn : 0 < n) (a : Cube n → Atom k ext → Bool)
    (dep : Atom k ext → Fin n)
    (locality : ∀ j x y, x (dep j) = y (dep j) → a x j = a y j)
    (origin : ∀ x, (∀ i, x i = false) → ∃ e, a x = weak bits e)
    (away : ∀ x, ¬(∀ i, x i = false) → ∃ e, a x = strong bits e)
    (h : Refutes k ext d) : n ≤ d := by
  obtain ⟨p,hp,hs,hw⟩ := h
  by_cases ok : n ≤ d
  · exact ok
  have odd : parity n (fun x => eval bits (a x) p) = true := by
    apply parity_or hn
    intro x
    by_cases z : ∀ i, x i = false
    · obtain ⟨e,hx⟩ := origin x z
      rw [hx,hw]; exact iff_of_true rfl z
    · obtain ⟨e,hx⟩ := away x z
      rw [hx,hs]; exact iff_of_false (by decide) z
  have even (p : Source (Atom k ext)) (hp : ∀ w ∈ p, w.length ≤ d) :
      parity n (fun x => eval bits (a x) p) = false := by
    induction p with
    | nil =>
      change parity n (fun _ => false) = false
      cases n with
      | zero => omega
      | succ n => exact parity_constant n _
    | cons w p ih =>
      let l := w.map (fun j => (dep j).val)
      have missing : ∃ i : Fin n, i.val ∉ l := by
        apply Classical.byContradiction
        intro no
        have hcov := cover_size n l (by
          intro i hi; exact Classical.byContradiction fun hh => no ⟨⟨i,hi⟩,hh⟩)
        simp [l] at hcov
        have := hp w (by simp); omega
      obtain ⟨j,hj⟩ := missing
      have hword : parity n (fun x => evMono true (· && ·) (a x) w) = false := by
        apply parity_omitted j
        intro x y hh
        have hm : w.map (a x) = w.map (a y) := by
          apply List.map_congr_left
          intro t ht
          apply locality t x y
          apply hh
          intro he
          exact hj (List.mem_map.mpr ⟨t,ht,congrArg Fin.val he⟩)
        unfold evMono; rw [hm]
      change parity n (fun x => xor (evMono true (· && ·) (a x) w) (eval bits (a x) p)) = false
      rw [parity_xor,hword,ih (fun t ht => hp t (by simp [ht]))]; rfl
  rw [even p hp] at odd; contradiction

def rawIndex : Branch k → Fin (k+1)
  | none => 0
  | some i => i.succ

def origEnv (v : Cube (k+1)) : Env k false Bool
  | .s i => v i.succ
  | .x j => !v (rawIndex j)
  | .p h _ => nomatch h

def origMap (v : Cube (k+1)) : Atom k false → Bool
  | .var u => origEnv v u
  | .unit j => v (rawIndex j)
  | _ => false

def origDep : Atom k false → Fin (k+1)
  | .var (.s i) => i.succ
  | .var (.x j) | .unit j => rawIndex j
  | _ => 0

theorem pre_zero (v : Cube (k+1)) (n : Nat) (h : n ≤ k) (hp : pre bits (origEnv v) n h = true) :
    ∀ i : Fin k, i.val < n → v i.succ = false := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (pre bits (origEnv v) n (by omega) && xor true (v (Fin.succ ⟨n,h⟩))) = true at hp
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hp
    intro i hi
    by_cases he : i.val = n
    · have hh : i = ⟨n,h⟩ := Fin.ext he
      rw [hh]; simpa using h2
    · exact ih (by omega) h1 i (by omega)

theorem orig_lower {d : Nat} (h : Refutes k false d) : k+1 ≤ d := by
  apply cube_lower (by omega : 0 < k+1) origMap origDep _ _ _ h
  · intro j x y e
    cases j with
    | var u => cases u with
      | s i => exact e
      | x t => exact congrArg Bool.not e
      | p h _ => contradiction
    | unit t => exact e
    | _ => rfl
  · intro x z
    refine ⟨origEnv x, ?_⟩
    funext j
    cases j with
    | unit t => exact z _
    | _ => rfl
  · intro x nz
    refine ⟨origEnv x, ?_⟩
    funext j
    cases j with
    | var => rfl
    | boolean u => change false = (_ && xor true _); cases origEnv x u <;> rfl
    | unit t => change x (rawIndex t) = xor true (!x (rawIndex t)); simp
    | cond t =>
      cases t with
      | some i =>
        change false = ((pre bits (origEnv x) i.val (by omega) && x i.succ) && !x i.succ)
        cases x i.succ <;> simp
      | none =>
        change false = (pre bits (origEnv x) k (by omega) && !x 0)
        cases hp : pre bits (origEnv x) k (by omega) with
        | false => rfl
        | true =>
          cases e : x 0 with
          | true => rfl
          | false => exact (nz fun i => Fin.cases e (fun j => pre_zero x k (by omega) hp j j.isLt) i).elim
    | _ => contradiction

/-- Two bits suffice for the lower bound after re-encoding. All prefix
    variables have the same value, and every selector is zero. -/
def shortEnv (x : Cube 2) : Env k true Bool
  | .s _ => false
  | .p _ _ => !x 0
  | .x none => !x 1
  | .x (some _) => true

def shortMap (x : Cube 2) : Atom k true → Bool
  | .var u => shortEnv x u
  | .start _ => x 0
  | .unit none => x 1
  | _ => false

def shortDep : Atom k true → Fin 2
  | .var (.x none) | .unit none => 1
  | _ => 0

theorem short_lower {d : Nat} (h : Refutes k true d) : 2 ≤ d := by
  apply cube_lower (by decide : 0 < 2) (shortMap (k:=k)) shortDep _ _ _ h
  · intro j x y he
    cases j with
    | var u => cases u with
      | p _ _ => exact congrArg Bool.not he
      | s => rfl
      | x b => cases b with
        | none => exact congrArg Bool.not he
        | some => rfl
    | start => exact he
    | unit t => cases t with
      | none => exact he
      | some => rfl
    | _ => rfl
  · intro x z
    refine ⟨shortEnv x, ?_⟩
    funext j
    cases j with
    | start => exact z 0
    | unit t => cases t with
      | none => exact z 1
      | some => rfl
    | _ => rfl
  · intro x nz
    refine ⟨shortEnv x, ?_⟩
    funext j
    cases j with
    | var => rfl
    | boolean u => change false = (shortEnv x u && xor true (shortEnv x u)); cases shortEnv x u <;> rfl
    | unit t => cases t <;> simp [shortMap,strong,shortEnv,bits]
    | cond t =>
      cases t with
      | some i => simp [shortMap,strong,guard,atPrefix,bits,shortEnv]
      | none =>
        change false = (!x 0 && !x 1)
        cases e : x 0 with
        | true => rfl
        | false =>
          cases f : x 1 with
          | true => rfl
          | false =>
            exfalso; apply nz; intro i
            have hh : i = 0 ∨ i = 1 := by omega
            rcases hh with rfl|rfl <;> assumption
    | _ => cases e : x 0 <;> simp [shortMap,strong,bits,shortEnv,e]

end FirstHit

namespace FirstHit
open Gates Template
variable {k d d₂ : Nat} {R : Type} {ext : Bool}
abbrev Form (k : Nat) (ext : Bool) := (R : Type) → F2Ops R → Env k ext R → R

def plus (s t : Form k ext) : Form k ext := fun R o e => o.a (s R o e) (t R o e)
def times (s t : Form k ext) : Form k ext := fun R o e => o.m (s R o e) (t R o e)

/-- A source expression of bounded degree. When `b` is true the expression
    must also vanish on clearing every placeholder. -/
def Lifted (b : Bool) (d : Nat) (f : Form k ext) : Prop :=
  ∃ p : Source (Atom k ext), (∀ w ∈ p, w.length ≤ d) ∧
    (∀ (R : Type) (o : F2Ops R) (e : Env k ext R), eval o (strong o e) p = f R o e) ∧
    (b = true → ∀ (R : Type) (o : F2Ops R) (e : Env k ext R), eval o (weak o e) p = o.z)

variable {a b : Bool} {s t : Form k ext}

theorem Lifted.relax (h : Lifted a d s) (bound : d ≤ d₂) (hb : b = true → a = true) :
    Lifted b d₂ s := by
  obtain ⟨p,hp,hs,hw⟩ := h
  exact ⟨p,fun w h' => Nat.le_trans (hp w h') bound,hs,fun u => hw (hb u)⟩

theorem Lifted.changeForm (h : Lifted a d s)
    (eq : ∀ (R : Type) (o : F2Ops R) (e : Env k ext R), s R o e = t R o e) : Lifted a d t := by
  rw [← show s = t from funext fun R => funext fun o => funext fun e => eq R o e]
  exact h

theorem azRight (o : F2Ops R) (x : R) : o.a x o.z = x := by rw [o.ac, o.az]
theorem muRight (o : F2Ops R) (x : R) : o.m x o.u = x := by rw [o.mc, o.mu]
theorem mzRight (o : F2Ops R) (x : R) : o.m x o.z = o.z := by rw [o.mc, o.mz]
theorem distRight (o : F2Ops R) (x y z : R) : o.m (o.a x y) z = o.a (o.m x z) (o.m y z) := by
  rw [o.mc _ z, o.dist, o.mc z x, o.mc z y]

theorem catEval (o : F2Ops R) (v : Atom k ext → R) (p r : Source (Atom k ext)) :
    eval o v (p ++ r) = o.a (eval o v p) (eval o v r) := by
  induction p with
  | nil => exact (o.az _).symm
  | cons w p ih =>
    change o.a (evMono o.u o.m v w) (eval o v (p ++ r)) =
      o.a (o.a (evMono o.u o.m v w) (eval o v p)) (eval o v r)
    rw [ih, o.aa]

theorem Lifted.add (h : Lifted a d s) (h' : Lifted a d t) : Lifted a d (plus s t) := by
  obtain ⟨p,hp,hs,hw⟩ := h
  obtain ⟨r,hr,ht,hv⟩ := h'
  refine ⟨p ++ r, ?_, ?_, ?_⟩
  · intro w hm
    exact (List.mem_append.mp hm).elim (hp w) (hr w)
  · intro R o e
    rw [catEval,hs,ht]; rfl
  · intro h R o e
    rw [catEval,hw h,hv h,o.az]

def crossProd {α : Type} (p r : Source α) := p.flatMap fun u => r.map fun v => u ++ v

theorem wordCat {α : Type} (o : F2Ops R) (v : α → R) (w z : List α) :
    evMono o.u o.m v (w ++ z) = o.m (evMono o.u o.m v w) (evMono o.u o.m v z) := by
  induction w with
  | nil => exact (o.mu _).symm
  | cons i w ih =>
    change o.m (v i) (evMono o.u o.m v (w ++ z)) =
      o.m (o.m (v i) (evMono o.u o.m v w)) (evMono o.u o.m v z)
    rw [ih,o.ma]

theorem rowEval (o : F2Ops R) (v : Atom k ext → R) (w : List (Atom k ext))
    (r : Source (Atom k ext)) : eval o v (r.map (w ++ ·)) =
      o.m (evMono o.u o.m v w) (eval o v r) := by
  induction r with
  | nil => exact (mzRight o _).symm
  | cons z r ih =>
    change o.a (evMono o.u o.m v (w ++ z)) (eval o v (r.map (w ++ ·))) =
      o.m (evMono o.u o.m v w) (o.a (evMono o.u o.m v z) (eval o v r))
    rw [wordCat o,ih,o.dist]

theorem crossEval (o : F2Ops R) (v : Atom k ext → R) (p r : Source (Atom k ext)) :
    eval o v (crossProd p r) = o.m (eval o v p) (eval o v r) := by
  induction p with
  | nil => exact (o.mz _).symm
  | cons w p ih =>
    change eval o v (r.map (w ++ ·) ++ crossProd p r) =
      o.m (o.a (evMono o.u o.m v w) (eval o v p)) (eval o v r)
    rw [catEval,rowEval,ih,distRight]

theorem Lifted.mul (h : Lifted a d s) (h' : Lifted b d₂ t) :
    Lifted (a || b) (d+d₂) (times s t) := by
  obtain ⟨p,hp,hs,hw⟩ := h
  obtain ⟨r,hr,ht,hv⟩ := h'
  refine ⟨crossProd p r, ?_, ?_, ?_⟩
  · intro w hm
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hm
    rw [List.length_append]
    exact Nat.add_le_add (hp u hu) (hr v hv')
  · intro R o e
    rw [crossEval,hs,ht]; rfl
  · intro h R o e
    rw [crossEval]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [hw h,o.mz]
    · rw [hv h,mzRight]

theorem one (k : Nat) (ext : Bool) (d : Nat) :
    Lifted (k:=k) (ext:=ext) false d (fun _ o _ => o.u) := by
  exact ⟨[[]],by simp,fun _ o _ => azRight o _,by simp⟩

theorem varL (v : Var k ext) : Lifted false 1 (fun _ _ x => x v) := by
  refine ⟨[[.var v]],by simp,?_,by simp⟩
  intro R o e
  change o.a (o.m (e v) o.u) o.z = _
  rw [azRight,muRight]

theorem slot (j : Atom k ext) (h : ∀ R (o : F2Ops R) (e : Env k ext R), weak o e j = o.z) :
    Lifted true 1 (fun _ o e => strong o e j) := by
  refine ⟨[[j]],by simp,?_,?_⟩
  · intro R o e
    change o.a (o.m (strong o e j) o.u) o.z = _
    rw [azRight,muRight]
  · intro _ R o e
    change o.a (o.m (weak o e j) o.u) o.z = _
    rw [azRight,muRight,h]

theorem liftedPre (n : Nat) (hn : n ≤ k) :
    Lifted (ext:=false) (k:=k) false n (fun _ o e => pre o e n hn) := by
  induction n with
  | zero => exact one k false 0
  | succ n ih =>
    let i : Fin k := ⟨n,hn⟩
    exact (ih (by omega)).mul ((one k false 1).add (varL (.s i)))

theorem branchLift (j : Branch k) (h : Lifted (ext:=ext) false d (fun _ o e => guard o e j)) :
    Lifted (ext:=ext) true (d+1) (fun _ o e => guard o e j) := by
  have hu := slot (ext:=ext) (.unit j) (by intros; rfl)
  have hc := slot (ext:=ext) (.cond j) (by intros; rfl)
  apply ((h.mul hu).add (hc.relax (by omega) id)).changeForm
  intro R o e
  change o.a (o.m (guard o e j) (o.a o.u (e (.x j)))) (o.m (guard o e j) (e (.x j))) = _
  rw [o.dist,muRight,o.aa,o.self,azRight]

theorem telescope (o : F2Ops R) (u x : R) :
    o.a (o.a o.u u) (o.m u x) = o.a o.u (o.m u (o.a o.u x)) := by
  rw [o.dist,muRight,o.aa]

theorem raw_acc (n : Nat) (hn : n ≤ k) :
    Lifted (k:=k) (ext:=false) true (k+1) (fun _ o e => o.a o.u (pre o e n hn)) := by
  induction n with
  | zero => exact ⟨[],by simp,fun _ o _ => (o.self _).symm,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let i : Fin k := ⟨n,hn⟩
    have hg : Lifted (k:=k) (ext:=false) false (n+1) (fun _ o e => guard o e (some i)) :=
      (liftedPre n (by omega)).mul (varL (.s i))
    have hs := branchLift (some i) hg
    apply ((ih (by omega)).add (hs.relax (by omega) id)).changeForm
    intro R o e
    exact telescope o (pre o e n (by omega)) (e (.s i))

theorem finish (h : Lifted (k:=k) (ext:=ext) true d (fun _ o _ => o.u)) : Refutes k ext d := by
  obtain ⟨p,hp,hs,hw⟩ := h
  exact ⟨p,hp,hs,hw rfl⟩

theorem raw_upper (k : Nat) : Refutes k false (k+1) := by
  apply finish
  have hz := branchLift (k:=k) none (liftedPre k (Nat.le_refl k))
  apply ((raw_acc k (Nat.le_refl k)).add hz).changeForm
  intro R o e
  change o.a (o.a o.u (pre o e k (by omega))) (pre o e k (by omega)) = o.u
  rw [o.aa,o.self,azRight]

/-- The three summands are (1+w)Z, x(A+C), (h+w)Y. -/
theorem quadratic_step (o : F2Ops R) (h w s x : R) :
    o.a (o.a (o.m (o.a o.u w) (o.m (o.m h s) x))
      (o.m x (o.a (o.m w (o.a o.u h)) (o.m (o.a o.u w) (o.m h (o.a o.u s))))))
      (o.m (o.a h w) (o.a o.u x)) = o.a h w := by
  have h1 : o.a (o.m (o.a o.u w) (o.m h s))
      (o.a (o.m w (o.a o.u h)) (o.m (o.a o.u w) (o.m h (o.a o.u s)))) = o.a h w := by
    rw [o.ac (o.m w _),← o.aa,← o.dist,← o.dist,o.ac o.u s,← o.aa s,o.self,o.az,
        muRight,distRight,o.mu,o.dist w,muRight,
        o.ac w (o.m w h),o.aa,← o.aa (o.m w h),o.self,o.az]
  rw [← o.ma _ _ x,o.mc _ x,← o.dist,h1,o.dist (o.a h w),muRight,
      o.mc x,o.ac (o.a h w) (o.m (o.a h w) x),← o.aa,o.self,o.az]

theorem encoded_step (i : Fin k) :
    Lifted (k:=k) (ext:=true) true 2 (fun _ o e => o.a (e (.p rfl i.castSucc)) (e (.p rfl i.succ))) := by
  have hh := varL (ext:=true) (.p rfl i.castSucc)
  have hw := varL (ext:=true) (.p rfl i.succ)
  have hu := slot (ext:=true) (.unit (some i)) (by intros; rfl)
  have hc := slot (ext:=true) (.cond (some i)) (by intros; rfl)
  have ha := slot (ext:=true) (.gateA rfl i) (by intros; rfl)
  have hb := slot (ext:=true) (.gateC rfl i) (by intros; rfl)
  have t₁ := ((one k true 1).add hw).mul hc
  have t₂ := (varL (.x (some i))).mul (ha.add hb)
  have t₃ := (hh.add hw).mul hu
  apply ((t₁.add t₂).add t₃).changeForm
  intro R o e
  exact quadratic_step o (e (.p rfl i.castSucc)) (e (.p rfl i.succ)) (e (.s i)) (e (.x (some i)))

theorem encoded_acc (n : Nat) (hn : n ≤ k) :
    Lifted (k:=k) (ext:=true) true 2 (fun _ o e => o.a o.u (e (.p rfl ⟨n,by omega⟩))) := by
  induction n with
  | zero => exact (slot (k:=k) (ext:=true) (.start rfl) (by intros; rfl)).relax (by omega) id
  | succ n ih =>
    let i : Fin k := ⟨n,hn⟩
    apply ((ih (by omega)).add (encoded_step i)).changeForm
    intro R o e
    change o.a (o.a o.u (e (.p rfl i.castSucc))) (o.a (e (.p rfl i.castSucc)) (e (.p rfl i.succ))) = o.a o.u (e (.p rfl i.succ))
    rw [o.aa,← o.aa (e (.p rfl i.castSucc)),o.self,o.az]

theorem encoded_upper (k : Nat) : Refutes k true 2 := by
  apply finish
  have hz := branchLift (k:=k) (ext:=true) none (varL (.p rfl ⟨k,by omega⟩))
  apply ((encoded_acc k (Nat.le_refl k)).add hz).changeForm
  intro R o e
  change o.a (o.a o.u (e (.p rfl ⟨k,by omega⟩))) (e (.p rfl ⟨k,by omega⟩)) = o.u
  rw [o.aa,o.self,azRight]

theorem gate_bool (w h s : Bool) :
    ((w && xor true h) = false ∧ (w && s) = false ∧ (xor true w && (h && xor true s)) = false) ↔
      w = (h && xor true s) := by decide +revert +kernel

theorem unique_prefix (k : Nat) : Conservative k := by
  intro x
  let p : Fin (k+1) → Bool := fun i => pre bits x i.val (by omega)
  refine ⟨p,⟨rfl,?_⟩,?_,?_⟩
  · intro i
    exact (gate_bool (p i.succ) (p i.castSucc) (x (.s i))).mpr rfl
  · intro q hq
    have hstep (i : Fin k) := (gate_bool (q i.succ) (q i.castSucc) (x (.s i))).mp (hq.2 i)
    have he (n : Nat) (hn : n ≤ k) : q ⟨n,by omega⟩ = pre bits x n hn := by
      induction n with
      | zero =>
        have h0 : xor true (q 0) = false := hq.1
        change q 0 = true; simpa using h0
      | succ n ih =>
        let i : Fin k := ⟨n,hn⟩
        have a := hstep i
        have b : q i.castSucc = pre bits x n (by omega) := ih (by omega)
        rw [b] at a; exact a
    exact funext fun i => he i.val (by omega)
  · intro j; cases j <;> rfl

end FirstHit

theorem solution : ∀ k : Nat, 1 ≤ k → FirstHit.Conservative k ∧ FirstHit.Exact k false (k+1) ∧ FirstHit.Exact k true 2 := by
  intro k _
  exact ⟨FirstHit.unique_prefix k, ⟨FirstHit.raw_upper k, fun _ h => FirstHit.orig_lower h⟩,
    ⟨FirstHit.encoded_upper k, fun _ h => FirstHit.short_lower h⟩⟩
