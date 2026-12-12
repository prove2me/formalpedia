-- Prove2me | solution 1 for MinSharing.scan_compiles
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:24:29.437788+00:00
-- url     : https://prove2.me/submissions/9e2754e1-5727-46bd-b734-0d063a5623e6

import Definitions.hex_10.hex_3d.Def_MinSharing_CostedScan
import Definitions.hex_41.hex_d0.Def_MegiddoLP_MachineDSL
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MegiddoLP.MachineDSL
namespace MinSharing.Scan

def Keep (r : ℕ) (s t : MState) : Prop :=
  (∀ i, i < r → t.regs i = s.regs i) ∧ t.mem = s.mem ∧ t.ptrs 1 = s.ptrs 1

theorem Keep.refl {r : ℕ} (s : MState) : Keep r s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Keep.trans {r q : ℕ} {s t u : MState} (h : Keep r s t) (g : Keep q t u)
    (hr : r ≤ q := by omega) : Keep r s u :=
  ⟨fun i hi => (g.1 i (by omega)).trans (h.1 i hi), g.2.1.trans h.2.1,
    g.2.2.trans h.2.2⟩

variable {X L : Type} {S : Source X L} {T : X → ℕ} {a b c : X → ℝ}

def Ready (S : Source X L) (ρ : L → ℕ) (x : X) (s : MState) : Prop :=
  (∀ i : ℕ, s.mem i = S.mem x i) ∧ (∀ i, s.regs (ρ i) = S.par x i)

theorem Ready.keep {ρ : L → ℕ} {x : X} {s t : MState} {r : ℕ}
    (h : Ready S ρ x s) (g : Keep r s t) (hr : ∀ i, ρ i < r) : Ready S ρ x t :=
  ⟨fun i => by rw [g.2.1, h.1], fun i => (g.1 _ (hr i)).trans (h.2 i)⟩

def Eval (S : Source X L) (T : X → ℕ) (a : X → ℝ) : Prop :=
  ∀ (r : ℕ) (ρ : L → ℕ), (∀ i, ρ i < r) → ∃ (p : Stmt) (K : ℕ),
    ∀ x s, Ready S ρ x s → ∃ t, Runs p s t (K * (T x + 1)) ∧ Keep r s t ∧ t.regs r = a x

theorem loop (r N C : ℕ) (p : Stmt) (I : ℕ → MState → Prop)
    (h : ∀ i s, i ≤ N → I i s → (0 < s.regs r ↔ i < N))
    (step : ∀ i s, i < N → I i s → ∃ t, Runs p s t C ∧ I (i+1) t)
    {s} (hs : I 0 s) :
    ∃ t, Runs (.whilePos r p) s t (N * (C + 2) + 1) ∧ I N t := by
  suffices main : ∀ k i s, i + k = N → I i s →
      ∃ t, Runs (.whilePos r p) s t (k * (C + 2) + 1) ∧ I N t from
    main N 0 s (by omega) hs
  intro k
  induction k with
  | zero =>
    intro i s hi hs
    have eq : i = N := by omega
    subst i
    refine ⟨s, ?_, hs⟩
    simpa using (Runs.whilePos_exit (body := p)
      (not_lt.mp (mt (h N s le_rfl hs).mp (lt_irrefl N))))
  | succ k ih =>
    intro i s hi hs
    obtain ⟨t,hp,ht⟩ := step i s (by omega) hs
    obtain ⟨u,hu,hiu⟩ := ih (i+1) t (by omega) ht
    exact ⟨u, (Runs.whilePos_step ((h i s (by omega) hs).mpr (by omega)) hp hu).mono
      (by rw [Nat.succ_mul]; omega), hiu⟩

def move (r i : ℕ) : Stmt :=
  .seq (.prim (.const r 0)) (.prim (.add r r i))

theorem moved {r i : ℕ} (hi : r ≠ i) (s : MState) :
    ∃ t, Runs (move r i) s t 2 ∧ Keep r s t ∧ t.regs r = s.regs i ∧
      ∀ j, j ≠ r → t.regs j = s.regs j := by
  refine ⟨_, (Runs.prim (.const r 0) s).seq (Runs.prim (.add r r i) _), ?_, ?_, ?_⟩
  · exact ⟨fun j hj => by simp [Prim.step, Function.update_of_ne (show j ≠ r by omega)], rfl, rfl⟩
  · simp [Prim.step, Function.update_of_ne hi.symm]
  · intro j hj
    simp [Prim.step, Function.update_of_ne hj]

theorem Eval.const (c : ℝ) : Eval S T (fun _ => c) := by
  intro r ρ hr
  refine ⟨.prim (.const r c), 1, fun x s _ =>
    ⟨_, (Runs.prim _ s).mono (by omega), ⟨?_, rfl, rfl⟩, ?_⟩⟩
  · intro i hi
    simp [Prim.step, Function.update_of_ne (show i ≠ r by omega)]
  · simp [Prim.step]

theorem Eval.par (i : L) : Eval S T (fun x => S.par x i) := by
  intro r ρ hr
  refine ⟨move r (ρ i), 2, ?_⟩
  intro x s hs
  obtain ⟨t,ht,hk,he,_⟩ := moved (ne_of_gt (hr i)) s
  exact ⟨t, ht.mono (by omega), hk, he.trans (hs.2 i)⟩

theorem Eval.bin (f : ℝ → ℝ → ℝ) (p : ℕ → Prim)
    (hp : ∀ r s, Keep r s ((p r).step s) ∧
      ((p r).step s).regs r = f (s.regs r) (s.regs (r+1)))
    (ha : Eval S T a) (hb : Eval S T b) :
    Eval S T (fun x => f (a x) (b x)) := by
  intro r ρ hr
  obtain ⟨pa,ka,ha⟩ := ha r ρ hr
  obtain ⟨pb,kb,hb⟩ := hb (r+1) ρ (fun i => Nat.lt_succ_of_lt (hr i))
  refine ⟨.seq (.seq pa pb) (.prim (p r)), ka+kb+1, ?_⟩
  intro x s hs
  obtain ⟨t,ht,hkt,het⟩ := ha x s hs
  obtain ⟨u,hu,hku,heu⟩ := hb x t (hs.keep hkt hr)
  have hh := hp r u
  refine ⟨_, ((ht.seq hu).seq (Runs.prim (p r) u)).mono ?_,
    (hkt.trans hku).trans hh.1, ?_⟩
  · rw [add_mul, add_mul, one_mul]
    omega
  · rw [hh.2,heu,hku.1 _ (by omega),het]

theorem Eval.branch (ha : Eval S T a) (hb : Eval S T b) (hc : Eval S T c) :
    Eval S T (fun x => if a x ≤ 0 then b x else c x) := by
  intro r ρ hr
  obtain ⟨pa,ka,ha⟩ := ha r ρ hr
  obtain ⟨pb,kb,hb⟩ := hb r ρ hr
  obtain ⟨pc,kc,hc⟩ := hc r ρ hr
  refine ⟨.seq pa (.ifLeZero r pb pc), ka+kb+kc+2, ?_⟩
  intro x s hs
  obtain ⟨t,ht,hkt,het⟩ := ha x s hs
  by_cases h : a x ≤ 0
  · simp only [if_pos h]
    obtain ⟨u,hu,hku,heu⟩ := hb x t (hs.keep hkt hr)
    exact ⟨u,(ht.seq (Runs.ifLeZero_true (het.trans_le h) hu)).mono
      (by simp only [add_mul]; omega), hkt.trans hku, heu⟩
  · simp only [if_neg h]
    obtain ⟨u,hu,hku,heu⟩ := hc x t (hs.keep hkt hr)
    exact ⟨u,(ht.seq (Runs.ifLeZero_false (by rwa [het]) hu)).mono
      (by simp only [add_mul]; omega), hkt.trans hku, heu⟩

theorem Eval.read {j : X → ℕ} (hj : Eval S T (fun x => (j x : ℝ))) (cost : ∀ x, j x ≤ T x) :
    Eval S T (fun x => S.mem x (j x)) := by
  intro r ρ hr
  obtain ⟨p,k,hp⟩ := hj r ρ hr
  let step : Stmt := .seq (.prim (.pinc 0)) (.prim (.sub r r (r+1)))
  let init : Stmt := .seq (.prim (.pset 0 0)) (.prim (.const (r+1) 1))
  refine ⟨.seq (.seq (.seq p init) (.whilePos r step)) (.prim (.load r 0)), k+4, ?_⟩
  intro x s hs
  obtain ⟨t,ht,hkt,het⟩ := hp x s hs
  let I := fun (i : ℕ) u => Keep r s u ∧ u.regs r = (j x : ℝ) - i ∧
    u.regs (r+1) = 1 ∧ u.ptrs 0 = i
  let u := (Prim.const (r+1) 1).step ((Prim.pset 0 0).step t)
  have hi : Runs init t u 2 := (Runs.prim _ _).seq (Runs.prim _ _)
  have hu : I 0 u := by
    refine ⟨hkt.trans (q := r) ?_, ?_, ?_, ?_⟩
    · exact ⟨fun i h => by simp [u, Prim.step, show i ≠ r+1 by omega], rfl, by simp [u,Prim.step]⟩
    all_goals simp [u, Prim.step, het]
  have hcond : ∀ i t, i ≤ j x → I i t → (0 < t.regs r ↔ i < j x) := by
    intro i t _ h
    rw [h.2.1, sub_pos]
    exact_mod_cast Iff.rfl
  have hstep : ∀ i t, i < j x → I i t → ∃ w, Runs step t w 2 ∧ I (i+1) w := by
    intro i t _ h
    refine ⟨_, (Runs.prim (.pinc 0) t).seq (Runs.prim (.sub r r (r+1)) _),
      h.1.trans (q := r) ?_, ?_, ?_, ?_⟩
    · exact ⟨fun l hl => by simp [Prim.step, show l ≠ r by omega], rfl, by simp [Prim.step]⟩
    · simp [Prim.step, h.2.1, h.2.2.1, sub_sub]
    · simp [Prim.step, h.2.2.1]
    · simp [Prim.step, h.2.2.2]
  obtain ⟨w,hw,hw'⟩ := loop r (j x) 2 step I hcond hstep hu
  refine ⟨_, (((ht.seq hi).seq hw).seq (Runs.prim (.load r 0) _)).mono ?_,
    hw'.1.trans (q := r) ?_, ?_⟩
  · rw [add_mul]
    have := cost x
    omega
  · exact ⟨fun l hl => by simp [Prim.step, show l ≠ r by omega], rfl, rfl⟩
  · simp [Prim.step, hw'.2.2.2, hw'.1.2.1, hs.1]

theorem block {d : ℕ} (v : X → Fin d → ℝ) (hv : ∀ i, Eval S T (fun x => v x i))
    (r : ℕ) (ρ : L → ℕ) (hr : ∀ i, ρ i < r) :
    ∃ (p : Stmt) (K : ℕ), ∀ x s, Ready S ρ x s →
      ∃ t, Runs p s t (K * (T x + 1)) ∧ Keep r s t ∧ ∀ i, t.regs (r + i.val) = v x i := by
  induction d generalizing r with
  | zero => exact ⟨.skip, 0, fun _ s _ => ⟨s, by simpa using Runs.skip s, Keep.refl s, fun i => Fin.elim0 i⟩⟩
  | succ d ih =>
    obtain ⟨p,k,hp⟩ := hv 0 r ρ hr
    obtain ⟨q,l,hq⟩ := ih (fun x i => v x i.succ) (fun i => hv i.succ)
      (r+1) (fun i => Nat.lt_succ_of_lt (hr i))
    refine ⟨.seq p q, k+l, ?_⟩
    intro x s hs
    obtain ⟨t,ht,hkt,het⟩ := hp x s hs
    obtain ⟨u,hu,hku,heu⟩ := hq x t (hs.keep hkt hr)
    refine ⟨u, by rw [add_mul]; exact ht.seq hu, hkt.trans hku, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (hku.1 r (Nat.lt_succ_self _)).trans het
    | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using heu i

theorem copyBlock (r d q : ℕ) (h : r+d ≤ q) :
    ∃ p, ∀ s, ∃ t, Runs p s t (2*d) ∧ Keep r s t ∧
      ∀ i : Fin d, t.regs (r+i.val) = s.regs (q+i.val) := by
  induction d generalizing r q with
  | zero => exact ⟨.skip, fun s => ⟨s, by simpa using Runs.skip s, Keep.refl s, fun i => Fin.elim0 i⟩⟩
  | succ d ih =>
    obtain ⟨p,hp⟩ := ih (r+1) (q+1) (by omega)
    refine ⟨.seq (move r q) p, ?_⟩
    intro s
    obtain ⟨t,ht,hkt,het,hrest⟩ := moved (show r ≠ q by omega) s
    obtain ⟨u,hu,hku,heu⟩ := hp t
    refine ⟨u,(ht.seq hu).mono (by omega), hkt.trans hku, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (hku.1 r (Nat.lt_succ_self _)).trans het
    | succ i =>
      have hh := (heu i).trans (hrest _ (by omega))
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

def tick (r q : ℕ) : Stmt :=
  .seq (.seq (.prim (.const q 1)) (.prim (.sub r r q))) (.prim (.add (r+1) (r+1) q))

theorem tick_spec {r q : ℕ} (h : r+1 < q) (s : MState) :
    ∃ t, Runs (tick r q) s t 3 ∧ Keep r s t ∧ t.regs r = s.regs r - 1 ∧
      t.regs (r+1) = s.regs (r+1) + 1 ∧
      ∀ j, r+2 ≤ j → j < q → t.regs j = s.regs j := by
  refine ⟨_, ((Runs.prim (.const q 1) s).seq (Runs.prim (.sub r r q) _)).seq
    (Runs.prim (.add (r+1) (r+1) q) _), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_,rfl,rfl⟩
    intro i hi
    simp [Prim.step, show i ≠ r+1 by omega, show i ≠ r by omega, show i ≠ q by omega]
  · simp [Prim.step, show r ≠ q by omega]
  · simp [Prim.step, show r+1 ≠ q by omega, show q ≠ r by omega]
  · intro j hj hj'
    simp [Prim.step, show j ≠ r+1 by omega, show j ≠ r by omega, show j ≠ q by omega]

theorem Eval.scan {U N : X → ℕ} {d : ℕ} (u : X → ℕ → Fin d → ℝ) (j : Fin d)
    (hn : Eval S T (fun x => (N x : ℝ)))
    (hi : ∀ i, Eval S T (fun x => u x 0 i))
    (hs : ∀ i, Eval (S.enter N u) (fun p => U p.1) (fun p => u p.1 (p.2.val + 1) i)) :
    Eval S (fun x => T x + N x * (U x + 1)) (fun x => u x (N x) j) := by
  intro r ρ hr
  let q := r+2+d
  let ρ' : L ⊕ Option (Fin d) → ℕ := Sum.elim ρ (fun
    | none => r+1
    | some i => r+2+i.val)
  have hr' : ∀ i, ρ' i < q := by
    rintro (i|(_|i))
    · exact (hr i).trans (by unfold q; omega)
    · change r+1 < q
      unfold q
      omega
    · change r+2+i.val < q
      unfold q
      omega
  obtain ⟨pn,kn,hpn⟩ := hn r ρ hr
  obtain ⟨pi,ki,hpi⟩ := block (fun x => u x 0) hi (r+2) ρ
    (fun i => (hr i).trans (by omega))
  obtain ⟨ps,ks,hps⟩ := block (S := S.enter N u) (T := fun p => U p.1)
    (fun p => u p.1 (p.2.val+1)) hs q ρ' hr'
  obtain ⟨pc,hpc⟩ := copyBlock (r+2) d q le_rfl
  let body := Stmt.seq (.seq ps pc) (tick r q)
  let init := Stmt.seq (.seq pn (.prim (.const (r+1) 0))) pi
  refine ⟨.seq (.seq init (.whilePos r body)) (move r (r+2+j.val)),
    kn+ki+4+(ks+2*d+5), ?_⟩
  intro x s hready
  obtain ⟨t,ht,hkt,het⟩ := hpn x s hready
  let w := (Prim.const (r+1) 0).step t
  have hkw : Keep r s w :=
    hkt.trans (q := r) ⟨fun i hi => by simp [w,Prim.step,show i ≠ r+1 by omega], rfl, rfl⟩
  obtain ⟨v,hv,hkv,hev⟩ := hpi x w (hready.keep hkw hr)
  have hinit : Runs init s v (kn*(T x+1)+1+ki*(T x+1)) :=
    (ht.seq (Runs.prim _ _)).seq hv
  let I := fun (i : ℕ) (a : MState) => Keep r s a ∧ a.regs r = (N x : ℝ)-i ∧
    a.regs (r+1) = i ∧ ∀ l, a.regs (r+2+l.val) = u x i l
  have hv' : I 0 v := by
    refine ⟨hkw.trans hkv, ?_, ?_, hev⟩
    · rw [hkv.1 _ (by omega)]
      simp [w,Prim.step,het]
    · rw [hkv.1 _ (by omega)]
      simp [w,Prim.step]
  have hcond : ∀ i a, i ≤ N x → I i a → (0 < a.regs r ↔ i < N x) := by
    intro i a _ hi
    rw [hi.2.1,sub_pos]
    exact_mod_cast Iff.rfl
  have hstep : ∀ i a, i < N x → I i a → ∃ b,
      Runs body a b (ks*(U x+1)+2*d+3) ∧ I (i+1) b := by
    intro i a hi hI
    have ha := hready.keep hI.1 hr
    have hready' : Ready (S.enter N u) ρ' ⟨x,⟨i,hi⟩⟩ a := by
      refine ⟨ha.1, ?_⟩
      rintro (l|(_|l))
      · exact ha.2 l
      · exact hI.2.2.1
      · exact hI.2.2.2 l
    obtain ⟨a',ha',hka',hea'⟩ := hps _ _ hready'
    obtain ⟨b',hb',hkb',heb'⟩ := hpc a'
    obtain ⟨b,hb,hkb,hrb,hib,hvb⟩ := tick_spec (r := r) (q := q) (by unfold q;omega) b'
    have hqa : r+1 < q := by unfold q;omega
    refine ⟨b, (ha'.seq hb').seq hb, ((hI.1.trans hka').trans hkb').trans hkb, ?_, ?_, ?_⟩
    · rw [hrb,hkb'.1 _ (by omega),hka'.1 _ (by omega),hI.2.1]
      simp [sub_sub]
    · rw [hib,hkb'.1 _ (by omega),hka'.1 _ (by omega),hI.2.2.1]
      simp
    · intro l
      rw [hvb _ (by omega) (by unfold q; omega), heb']
      exact hea' l
  obtain ⟨z,hz,hz'⟩ := loop r (N x) _ body I hcond hstep hv'
  obtain ⟨z',hz'',hkz,hez,_⟩ := moved (show r ≠ r+2+j.val by omega) z
  refine ⟨z', ((hinit.seq hz).seq hz'').mono ?_, hz'.1.trans hkz, hez.trans (hz'.2.2.2 j)⟩
  nlinarith only [Nat.zero_le (kn * (N x * (U x + 1))), Nat.zero_le (ki * (N x * (U x + 1))),
    Nat.zero_le (4 * (N x * (U x + 1))), Nat.zero_le (4 * T x),
    Nat.zero_le ((ks+2*d+5) * (T x+1)), Nat.zero_le (N x * ((2*d+5) * (U x)))]

theorem compiled (h : Can S T a) : Eval S T a := by
  induction h with
  | const c => exact Eval.const c
  | par i => exact Eval.par i
  | add _ _ ha hb =>
    apply Eval.bin (· + ·) (fun r => .add r r (r+1)) _ ha hb
    intro r s
    exact ⟨⟨fun i hi => by simp [Prim.step, show i ≠ r by omega],rfl,rfl⟩, by simp [Prim.step]⟩
  | sub _ _ ha hb =>
    apply Eval.bin (· - ·) (fun r => .sub r r (r+1)) _ ha hb
    intro r s
    exact ⟨⟨fun i hi => by simp [Prim.step, show i ≠ r by omega],rfl,rfl⟩, by simp [Prim.step]⟩
  | mul _ _ ha hb =>
    apply Eval.bin (· * ·) (fun r => .mul r r (r+1)) _ ha hb
    intro r s
    exact ⟨⟨fun i hi => by simp [Prim.step, show i ≠ r by omega],rfl,rfl⟩, by simp [Prim.step]⟩
  | div _ _ ha hb =>
    apply Eval.bin (· / ·) (fun r => .div r r (r+1)) _ ha hb
    intro r s
    exact ⟨⟨fun i hi => by simp [Prim.step, show i ≠ r by omega],rfl,rfl⟩, by simp [Prim.step]⟩
  | branch _ _ _ ha hb hc => exact ha.branch hb hc
  | read _ h hj => exact hj.read h
  | @bound X L S T U a _ k h ha =>
    intro r ρ hr
    obtain ⟨p,l,hp⟩ := ha r ρ hr
    refine ⟨p,l*(k+1),?_⟩
    intro x s hs
    obtain ⟨t,ht,hk,he⟩ := hp x s hs
    exact ⟨t,ht.mono (by rw [mul_assoc];apply Nat.mul_le_mul_left;rw [add_mul,one_mul]
                         have := h x
                         omega),hk,he⟩
  | pull _ p q hm hv ha =>
    intro r ρ hr
    obtain ⟨st,k,hst⟩ := ha r (ρ ∘ q) (fun i => hr (q i))
    refine ⟨st,k,?_⟩
    intro y s hs
    exact hst (p y) s ⟨fun i => by rw [hs.1, hm], fun i => (hs.2 (q i)).trans (hv y i)⟩
  | scan u j _ _ _ hn hi hs => exact Eval.scan u j hn hi hs

end MinSharing.Scan
open MinSharing.Scan SmaleNinth

theorem solution {X : Type} (S : Source X Empty) (mem : X → ℤ → ℝ)
    (hm : ∀ x i, mem x (i : ℕ) = S.mem x i)
    (T U N : X → ℕ) {d : ℕ} (seed : X → Fin d → ℝ) (out : Frame N → ℝ)
    (hn : Can S T (fun x => (N x : ℝ))) (hs : ∀ j, Can S T (fun x => seed x j))
    (ho : Can (S.enter N (fun x _ => seed x)) (fun p => U p.1) out) :
    ∃ (R : RAMProgram) (K : ℕ), ∀ x, ∃ t : ℕ,
      t ≤ K * (T x + 1 + N x * (U x + 1)) ∧
      RAMHaltedWith R (RAMRun R (mem x) t) true ∧
      ∀ j : Fin (N x), (RAMRun R (mem x) t).mem (-(1 + (j.val : ℤ))) = out ⟨x,j⟩ := by
  let ρ : Empty → ℕ := Empty.elim
  let σ : Empty ⊕ Option (Fin d) → ℕ := Sum.elim ρ (fun
    | none => d+1
    | some j => j.val)
  have hσ : ∀ i, σ i < d+2 := by
    rintro (e|(_|i))
    · cases e
    · exact Nat.lt_succ_self _
    · change i.val < d+2
      omega
  obtain ⟨ps,ks,hps⟩ := block seed (fun j => compiled (hs j)) 0 ρ (fun i => Empty.elim i)
  obtain ⟨pn,kn,hpn⟩ := compiled hn d ρ (fun i => Empty.elim i)
  obtain ⟨po,ko,hpo⟩ := compiled ho (d+2) σ hσ
  let init := Stmt.seq (.seq (.seq ps pn) (.prim (.const (d+1) 0))) (.prim (.pset 1 (-1)))
  let body := Stmt.seq (.seq (.seq po (.prim (.store 1 (d+2)))) (.prim (.pdec 1))) (tick d (d+2))
  let prog := Stmt.seq init (.whilePos d body)
  let R := prog.compile 0 ++ [RAMInstr.accept]
  refine ⟨R,ks+kn+3+(ko+7), ?_⟩
  intro x
  let s : MState := ⟨fun _ => 0, fun _ => 0, mem x⟩
  have hs0 : Ready S ρ x s := ⟨hm x, fun i => Empty.elim i⟩
  obtain ⟨a,ha,hka,hea⟩ := hps x s hs0
  obtain ⟨b,hb,hkb,heb⟩ := hpn x a (hs0.keep hka (fun i => Empty.elim i))
  let c := (Prim.pset 1 (-1)).step ((Prim.const (d+1) 0).step b)
  have hinit : Runs init s c (ks*(T x+1)+kn*(T x+1)+1+1) :=
    ((ha.seq hb).seq (Runs.prim _ _)).seq (Runs.prim _ _)
  let I := fun (i : ℕ) (w : MState) =>
    w.regs d = (N x : ℝ)-i ∧ w.regs (d+1) = i ∧ w.ptrs 1 = -(1+(i:ℤ)) ∧
    (∀ j, w.regs j.val = seed x j) ∧ (∀ j : ℕ, w.mem j = S.mem x j) ∧
    ∀ j : Fin (N x), j.val < i → w.mem (-(1 + (j.val : ℤ))) = out ⟨x,j⟩
  have hc : I 0 c := by
    refine ⟨?_,?_,?_,?_,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · simp [c,Prim.step,heb]
    · simp [c,Prim.step]
    · simp [c,Prim.step]
    · intro j
      simpa [c, Prim.step, show j.val ≠ d+1 by omega, hkb.1 _ j.isLt] using hea j
    · intro j
      change b.mem j = _
      rw [hkb.2.1,hka.2.1]
      exact hm x j
  have hcond : ∀ i w, i ≤ N x → I i w → (0 < w.regs d ↔ i < N x) := by
    intro i w _ hw
    rw [hw.1,sub_pos]
    exact_mod_cast Iff.rfl
  have hstep : ∀ i w, i < N x → I i w →
      ∃ t, Runs body w t (ko*(U x+1)+1+1+3) ∧ I (i+1) t := by
    intro i w hi hw
    obtain ⟨hw1,hw2,hwp,hwv,hwm,hwo⟩ := hw
    have hready : Ready (S.enter N (fun x _ => seed x)) σ ⟨x,⟨i,hi⟩⟩ w := by
      refine ⟨hwm, ?_⟩
      rintro (e|(_|j))
      · cases e
      · exact hw2
      · exact hwv j
    obtain ⟨v,hv,hkv,hev⟩ := hpo _ w hready
    let u := (Prim.pdec 1).step ((Prim.store 1 (d+2)).step v)
    obtain ⟨t,ht,hkt,htr,hti,_⟩ := tick_spec (r := d) (q := d+2) (by omega) u
    refine ⟨t, ((hv.seq (Runs.prim _ _)).seq (Runs.prim _ _)).seq ht,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htr]
      change v.regs d - 1 = _
      rw [hkv.1 _ (by omega),hw1]
      simp [sub_sub]
    · rw [hti]
      change v.regs (d+1) + 1 = _
      rw [hkv.1 _ (by omega),hw2]
      simp
    · rw [hkt.2.2]
      simp [u,Prim.step,hkv.2.2,hwp]
      ring
    · intro j
      rw [hkt.1 _ j.isLt]
      change v.regs _ = _
      rw [hkv.1 _ (by omega),hwv]
    · intro j
      rw [hkt.2.1]
      simp only [u,Prim.step,hkv.2.1,hkv.2.2,hwp,
        Function.update_of_ne (show (j : ℤ) ≠ -(1+(i:ℤ)) by omega),hwm]
    · intro j hj
      rw [hkt.2.1]
      by_cases eq : j.val = i
      · have je : j = ⟨i,hi⟩ := Fin.ext eq
        subst j
        simp [u,Prim.step,hkv.2.2,hwp,hev]
      · have hne : -(1+(j.val:ℤ)) ≠ -(1+(i:ℤ)) := by omega
        simp only [u, Prim.step, hkv.2.2, hwp, hkv.2.1, Function.update_of_ne hne, hwo j (by omega)]
  obtain ⟨t,ht,ht'⟩ := loop d (N x) _ body I hcond hstep hc
  obtain ⟨k,hk,he⟩ := (hinit.seq ht) R 0 (SubprogramAt.self R).append_left
  have run : RAMRun R (mem x) k = t.toCfg (0+prog.codeLen) := he
  refine ⟨k, hk.trans ?_, ?_, ?_⟩
  · nlinarith only [Nat.zero_le ((ks+kn+3) * (N x * (U x+1))),
      Nat.zero_le (3*T x), Nat.zero_le ((ko+7)*(T x+1)), Nat.zero_le (7*N x*U x)]
  · rw [run]
    have ha' := (SubprogramAt.self R).append_right.singleton
    simpa [RAMHaltedWith, MState.toCfg] using ha'
  · intro j
    rw [run]
    exact ht'.2.2.2.2.2 j j.isLt
