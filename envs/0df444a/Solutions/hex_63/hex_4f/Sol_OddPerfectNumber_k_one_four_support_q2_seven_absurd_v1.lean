-- Prove2me | solution 1 for OddPerfectNumber.k_one_four_support_q2_seven_absurd_v1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T16:58:44.980049+00:00
-- url     : https://prove2.me/submissions/f9ed277f-5fb4-428b-9176-3621f9e6db0e

import Mathlib
/- Problem by WillR. Proof for Alexander Richard Towell by Shannon
(OpenAI Codex, GPT-6) and Codex subagents. Uses only Mathlib. -/

namespace SourceFree

def G (x n : ℕ) := ∑ i ∈ Finset.range n, x^i

namespace Cover

abbrev Fr := ℕ × ℕ
def val (x : Fr) : ℚ := (x.1:ℚ) / x.2
def times (x y : Fr) : Fr := (x.1*y.1, x.2*y.2)
def f (x n : ℕ) : Fr := ((x^(n+1)-1)/(x-1), x^n)

lemma val_nonneg (x : Fr) : 0 ≤ val x := by
  unfold val
  positivity

lemma val_times (x y : Fr) : val (times x y) = val x * val y := by
  simp only [times, val, Nat.cast_mul, div_mul_div_comm]

lemma fG {x : ℕ} (hx : 1 < x) (n : ℕ) : f x n = (G x (n+1), x^n) := by
  have H : G x (n+1) * (x-1) = x^(n+1)-1 := geom_sum_mul_of_one_le hx.le _
  unfold f
  rw [← H, Nat.mul_div_cancel _ (by omega : 0 < x-1)]

lemma f_sum {x : ℕ} (hx : 1 < x) (n : ℕ) :
    val (f x n) = ∑ j ∈ Finset.range (n+1), ((x:ℚ)⁻¹)^j := by
  have hq : (0:ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  induction n with
  | zero => simp [fG hx, G, val]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, fG hx, fG hx]
    have gr : G x (n+1+1) = x * G x (n+1) + 1 := by
      unfold G
      rw [Finset.sum_range_succ']
      simp [pow_succ', Finset.mul_sum]
    simp only [val,gr,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,inv_pow]
    field_simp
    ring

lemma f_mono {x y m n : ℕ} (hx : 1 < x) (hy : x ≤ y) (hm : m ≤ n) :
    val (f y m) ≤ val (f x n) := by
  rw [f_sum (hx.trans_le hy), f_sum hx]
  have hq : (0:ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  refine (Finset.sum_le_sum (s := Finset.range (m+1))
    (g := fun j => ((x:ℚ)⁻¹)^j) (fun j _ => ?_)).trans ?_
  · exact pow_le_pow_left₀ (by positivity)
      (by simpa only [one_div] using one_div_le_one_div_of_le hq (show (x:ℚ) ≤ y by exact_mod_cast hy)) _
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
      (fun i _ _ => by positivity)

lemma f_cap {x : ℕ} (hx : 1 < x) (n : ℕ) : val (f x n) ≤ val (x,x-1) := by
  have hp : 0 < x := by omega
  have h : G x (n+1) * (x-1) ≤ x*x^n := by
    rw [pow_succ' x n |>.symm]
    unfold G
    rw [geom_sum_mul_of_one_le hx.le]
    omega
  rw [fG hx]
  apply (div_le_div_iff₀ (show (0:ℚ) < (↑(x^n:ℕ):ℚ) by positivity)
    (show (0:ℚ) < (↑(x-1:ℕ):ℚ) by exact_mod_cast (show 0 < x-1 by omega))).mpr
  exact_mod_cast h

structure Band where
  lo : ℕ
  hi : ℕ

def Band.ok (b : Band) (v : ℕ) : Prop := b.lo ≤ v ∧ (b.hi = 0 ∨ v ≤ b.hi)
def pt (v : ℕ) : Band := ⟨v,v⟩
def ray (v : ℕ) : Band := ⟨v,0⟩
def Band.twice (b : Band) : Band := ⟨2*b.lo,2*b.hi⟩
lemma tok {b : Band} {v : ℕ} (hb : b.ok v) : b.twice.ok (2*v) := by
  simp only [Band.ok, Band.twice] at *
  omega

def down (x n : Band) : Fr := if x.hi = 0 then (1,1) else f x.hi n.lo
def up (x n : Band) : Fr := if n.hi = 0 then (x.lo,x.lo-1) else f x.lo n.hi

lemma enclosure {b k : Band} {x n : ℕ} (h : 1 < b.lo) (hb : b.ok x) (hk : k.ok n) :
    val (down b k) ≤ val (f x n) ∧ val (f x n) ≤ val (up b k) := by
  have hx := h.trans_le hb.1
  constructor
  · unfold down
    split
    · have a := f_mono hx le_rfl (Nat.zero_le n)
      simpa [fG hx,G,val] using a
    · next hn => exact f_mono hx (hb.2.resolve_left hn) hk.1
  · unfold up
    split
    · exact (f_mono h hb.1 le_rfl).trans (f_cap h _)
    · next hn => exact f_mono h hb.1 (hk.2.resolve_left hn)

end Cover

namespace Cover

structure X where
  p : ℕ
  r : ℕ
  s : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ

structure Box where
  p : Band
  r : Band
  s : Band
  a : Band
  b : Band
  c : Band
  e : Band

def volume (x : X) : Fr :=
  times (times (times (times (f 3 (2*x.a)) (f 7 (2*x.b))) (f x.r (2*x.c)))
    (f x.s (2*x.e))) (f x.p 1)

structure Facts (x : X) : Prop where
  hp : x.p.Prime
  hr : x.r.Prime
  hs : x.s.Prime
  hm : x.p%4 = 1
  hlt : x.r < x.s
  hpr : x.p ≠ x.r
  hps : x.p ≠ x.s
  eq : val (volume x) = 2

structure Fits (x : X) (t : Box) : Prop where
  p : t.p.ok x.p
  r : t.r.ok x.r
  s : t.s.ok x.s
  a : t.a.ok x.a
  b : t.b.ok x.b
  c : t.c.ok x.c
  e : t.e.ok x.e

def bound (g : Band → Band → Fr) (t : Box) : Fr :=
  times (times (times (times (g (pt 3) t.a.twice) (g (pt 7) t.b.twice))
    (g t.r t.c.twice)) (g t.s t.e.twice)) (g t.p (pt 1))

lemma combine {l x u m y v : Fr} (hx : val l ≤ val x ∧ val x ≤ val u)
    (hy : val m ≤ val y ∧ val y ≤ val v) :
    val (times l m) ≤ val (times x y) ∧ val (times x y) ≤ val (times u v) := by
  simp only [val_times]
  exact ⟨mul_le_mul hx.1 hy.1 (val_nonneg _) (val_nonneg _),
    mul_le_mul hx.2 hy.2 (val_nonneg _) (val_nonneg _)⟩

lemma pointOK (v : ℕ) : (pt v).ok v := ⟨le_rfl,Or.inr le_rfl⟩

lemma bounds {x : X} {t : Box} (z : Fits x t)
    (hp : 1 < t.p.lo) (hr : 1 < t.r.lo) (hs : 1 < t.s.lo) :
    val (bound down t) ≤ val (volume x) ∧ val (volume x) ≤ val (bound up t) := by
  exact combine (combine (combine (combine
    (enclosure (by decide : 1 < (pt 3).lo) (pointOK 3) (tok z.a))
    (enclosure (by decide : 1 < (pt 7).lo) (pointOK 7) (tok z.b)))
    (enclosure hr z.r (tok z.c))) (enclosure hs z.s (tok z.e)))
    (enclosure hp z.p (pointOK 1))

def excess (l : Fr) : Bool := decide (2*l.2 < l.1 ∧ 0 < l.2)
def deficit (u : Fr) : Bool := decide (u.1 < 2*u.2)

lemma too_big {l : Fr} (h : excess l = true) : 2 < val l := by
  have hd := of_decide_eq_true h
  apply (lt_div_iff₀ (by exact_mod_cast hd.2 : (0:ℚ) < l.2)).mpr
  exact_mod_cast hd.1

lemma too_small {u : Fr} (h : deficit u = true) : val u < 2 := by
  have hd : u.1 < 2*u.2 := of_decide_eq_true h
  apply (div_lt_iff₀ (by exact_mod_cast (show 0 < u.2 by omega) : (0:ℚ) < u.2)).mpr
  exact_mod_cast hd

def wrong (t : Box) : Bool :=
  decide (1 < t.p.lo ∧ 1 < t.r.lo ∧ 1 < t.s.lo) &&
  (excess (bound down t) || deficit (bound up t))

theorem not_wrong {x : X} {t : Box} (h : Facts x) (z : Fits x t) (e : wrong t = true) :
    False := by
  simp only [wrong, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨hp,hr,hs⟩,e⟩ := e
  have q := bounds z hp hr hs
  rw [h.eq] at q
  rcases e with e|e
  · exact (too_big e).not_ge q.1
  · exact (too_small e).not_ge q.2

end Cover

namespace Cover

inductive Axis where
  | p | r | s | a | b | c | e

def edit (t : Box) (g : Band → Band) : Axis → Box
  | .p => { t with p := g t.p }
  | .r => { t with r := g t.r }
  | .s => { t with s := g t.s }
  | .a => { t with a := g t.a }
  | .b => { t with b := g t.b }
  | .c => { t with c := g t.c }
  | .e => { t with e := g t.e }

def left (k : ℕ) (b : Band) : Band := ⟨b.lo,k⟩
def right (k : ℕ) (b : Band) : Band := ⟨k+1,b.hi⟩

lemma band_split {b : Band} {v : ℕ} (h : b.ok v) (k : ℕ) :
    (left k b).ok v ∨ (right k b).ok v := by
  by_cases hv : v ≤ k
  · exact .inl ⟨h.1,.inr hv⟩
  · exact .inr ⟨by change k+1 ≤ v; omega,h.2⟩

lemma cover_split {x : X} {t : Box} (z : Fits x t) (k : ℕ) (i : Axis) :
    Fits x (edit t (left k) i) ∨ Fits x (edit t (right k) i) := by
  cases i
  · rcases band_split z.p k with e0|e0
    · exact .inl ⟨e0,z.r,z.s,z.a,z.b,z.c,z.e⟩
    · exact .inr ⟨e0,z.r,z.s,z.a,z.b,z.c,z.e⟩
  · rcases band_split z.r k with e0|e0
    · exact .inl ⟨z.p,e0,z.s,z.a,z.b,z.c,z.e⟩
    · exact .inr ⟨z.p,e0,z.s,z.a,z.b,z.c,z.e⟩
  · rcases band_split z.s k with e0|e0
    · exact .inl ⟨z.p,z.r,e0,z.a,z.b,z.c,z.e⟩
    · exact .inr ⟨z.p,z.r,e0,z.a,z.b,z.c,z.e⟩
  · rcases band_split z.a k with e0|e0
    · exact .inl ⟨z.p,z.r,z.s,e0,z.b,z.c,z.e⟩
    · exact .inr ⟨z.p,z.r,z.s,e0,z.b,z.c,z.e⟩
  · rcases band_split z.b k with e0|e0
    · exact .inl ⟨z.p,z.r,z.s,z.a,e0,z.c,z.e⟩
    · exact .inr ⟨z.p,z.r,z.s,z.a,e0,z.c,z.e⟩
  · rcases band_split z.c k with e0|e0
    · exact .inl ⟨z.p,z.r,z.s,z.a,z.b,e0,z.e⟩
    · exact .inr ⟨z.p,z.r,z.s,z.a,z.b,e0,z.e⟩
  · rcases band_split z.e k with e0|e0
    · exact .inl ⟨z.p,z.r,z.s,z.a,z.b,z.c,e0⟩
    · exact .inr ⟨z.p,z.r,z.s,z.a,z.b,z.c,e0⟩

def locked (b : Band) : Bool := decide (b.lo = b.hi ∧ 0 < b.hi)
lemma fixed {b : Band} {v : ℕ} (h : b.ok v) (e : locked b = true) : v = b.lo := by
  simp only [locked,decide_eq_true_eq] at e
  unfold Band.ok at h
  omega

def invalid (t : Box) : Bool :=
  decide (0 < t.s.hi ∧ t.s.hi ≤ t.r.lo) ||
  (locked t.p && (decide (t.p.lo%4 ≠ 1) ||
    (locked t.r && decide (t.p.lo = t.r.lo)) ||
    (locked t.s && decide (t.p.lo = t.s.lo))))

lemma possible {x : X} {t : Box} (h : Facts x) (z : Fits x t)
    (e : invalid t = true) : False := by
  simp only [invalid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨hs,hr⟩|⟨h0,e⟩
  · exact h.hlt.not_ge (((z.s.2.resolve_left hs.ne').trans hr).trans z.r.1)
  · have hp := fixed z.p h0
    rcases e with ((e|⟨hr,e⟩)|⟨hs,e⟩)
    · exact e (hp ▸ h.hm)
    · exact h.hpr (hp.trans (e.trans (fixed z.r hr).symm))
    · exact h.hps (hp.trans (e.trans (fixed z.s hs).symm))

def divisor (b : Band) (d : ℕ) : Bool :=
  locked b && decide (1 < d ∧ d < b.lo ∧ b.lo % d = 0)

lemma no_divisor {b : Band} {v d : ℕ} (h : b.ok v) (hp : v.Prime)
    (e : divisor b d = true) : False := by
  simp only [divisor,Bool.and_eq_true,decide_eq_true_eq] at e
  rw [fixed h e.1] at hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero e.2.2.2) with hv|hv
  · exact e.2.1.ne hv.symm
  · exact e.2.2.1.ne hv

inductive Tree where
  | tip
  | dp (d : ℕ)
  | dr (d : ℕ)
  | ds (d : ℕ)
  | cut (i : Axis) (k : ℕ) (l r : Tree)

def check (t : Box) : Tree → Bool
  | .tip => invalid t || wrong t
  | .dp d => divisor t.p d
  | .dr d => divisor t.r d
  | .ds d => divisor t.s d
  | .cut i k l r => check (edit t (left k) i) l && check (edit t (right k) i) r

theorem certify {x : X} {t : Box} (h : Facts x) (z : Fits x t)
    {u : Tree} (hu : check t u = true) : False := by
  induction u generalizing t with
  | tip =>
    rw [check, Bool.or_eq_true] at hu
    exact hu.elim (possible h z) (not_wrong h z)
  | dp d => exact no_divisor z.p h.hp (d := d) hu
  | dr d => exact no_divisor z.r h.hr (d := d) hu
  | ds d => exact no_divisor z.s h.hs (d := d) hu
  | cut i k l r ihl ihr =>
    rw [check, Bool.and_eq_true] at hu
    rcases cover_split z k i with hl|hr
    · exact ihl hl hu.1
    · exact ihr hr hu.2

def root : Box := ⟨ray 5,ray 11,ray 12,ray 1,ray 1,ray 1,ray 1⟩

end Cover
namespace Cover

private def step0 : Tree := (.cut .a 2 (.cut .p 137 (.cut .b 1 (.cut .p 97 (.cut .c 1 (.cut .p 91 .tip .tip) .tip) .tip) (.cut .p 122 .tip (.cut .c 1 (.cut .p 124 (.cut .b 2 (.cut .p 123 .tip .tip) (.cut .p 123 .tip .tip)) .tip) (.cut .p 135 .tip (.cut .b 2 (.cut .e 1 .tip (.cut .p 136 .tip .tip)) (.cut .e 1 (.cut .p 136 .tip .tip) .tip)))))) .tip) (.cut .p 136 .tip (.cut .b 1 (.cut .p 164 (.cut .p 149 (.cut .c 1 (.cut .a 3 (.cut .p 137 (.cut .e 1 .tip .tip) .tip) (.cut .p 144 .tip (.cut .p 146 (.cut .a 4 (.cut .e 1 .tip (.cut .p 145 (.dp 5) .tip)) (.cut .e 1 (.cut .p 145 (.dp 5) .tip) .tip)) .tip))) .tip) (.cut .c 1 .tip (.cut .a 3 (.cut .p 152 .tip (.cut .p 153 (.dp 3) .tip)) (.cut .p 162 .tip (.cut .a 4 (.cut .e 1 .tip (.cut .p 163 .tip .tip)) (.cut .e 1 (.cut .p 163 .tip .tip) .tip)))))) .tip) .tip)))
private def step1 : Tree := (.cut .p 303 .tip (.cut .p 311 (.cut .b 2 (.cut .p 307 (.cut .a 4 (.cut .e 1 (.cut .p 304 .tip .tip) .tip) .tip) (.cut .a 4 (.cut .e 1 .tip (.cut .p 308 .tip .tip)) (.cut .e 1 (.cut .p 309 (.cut .p 308 .tip (.dp 3)) .tip) .tip))) (.cut .p 309 .tip (.cut .a 4 (.cut .e 1 .tip .tip) .tip))) (.cut .b 2 (.cut .a 4 .tip (.cut .p 313 (.cut .e 1 .tip (.cut .p 312 .tip (.cut .c 2 .tip (.cut .a 5 .tip (.cut .a 6 .tip .tip))))) .tip)) (.cut .a 4 (.cut .p 313 (.cut .e 1 .tip .tip) .tip) (.cut .p 313 .tip (.cut .e 1 (.cut .p 314 .tip .tip) (.cut .p 317 .tip (.cut .p 318 .tip .tip))))))))
private def step2 : Tree := (.cut .p 263 (.cut .c 1 (.cut .a 3 (.cut .p 229 (.cut .b 2 (.cut .p 226 (.cut .e 1 .tip .tip) .tip) (.cut .p 227 .tip (.cut .e 1 .tip .tip))) .tip) (.cut .p 247 .tip (.cut .p 257 (.cut .p 252 (.cut .b 2 (.cut .a 4 (.cut .p 250 (.cut .e 1 .tip .tip) .tip) (.cut .p 250 .tip (.cut .e 1 .tip .tip))) (.cut .a 4 (.cut .p 251 .tip .tip) .tip)) (.cut .b 2 (.cut .a 4 .tip (.cut .p 253 (.dp 11) .tip)) (.cut .a 4 (.cut .p 253 (.dp 11) .tip) (.cut .p 253 (.dp 11) (.cut .e 1 (.cut .p 254 .tip .tip) (.cut .p 256 .tip (.cut .a 5 .tip .tip))))))) .tip))) .tip) (.cut .c 1 .tip (.cut .p 270 .tip (.cut .a 3 (.cut .p 278 (.cut .p 274 (.cut .b 2 (.cut .e 1 .tip (.cut .p 273 .tip .tip)) .tip) (.cut .b 2 .tip (.cut .e 1 (.cut .p 275 .tip .tip) (.cut .p 277 .tip .tip)))) .tip) step1))))
private def step3 : Tree := (.cut .p 64 (.cut .p 63 (.cut .p 62 (.cut .p 61 (.cut .a 2 (.cut .b 1 (.cut .s 38 (.cut .s 37 (.cut .p 53 .tip (.cut .p 54 .tip (.cut .p 55 .tip .tip))) (.ds 2)) .tip) (.cut .s 37 .tip (.cut .s 38 (.ds 2) (.cut .s 39 (.ds 3) (.cut .s 40 (.ds 2) (.cut .p 53 .tip (.cut .p 54 .tip (.cut .p 55 .tip (.cut .p 56 .tip .tip))))))))) (.cut .b 1 (.cut .s 38 .tip (.cut .s 39 (.ds 3) (.cut .s 40 (.ds 2) (.cut .p 56 .tip (.cut .p 57 (.dp 3) (.cut .p 58 .tip (.cut .p 59 .tip (.cut .p 60 .tip .tip)))))))) .tip)) .tip) .tip) .tip) (.cut .p 65 (.dp 5) (.cut .p 66 .tip (.cut .p 67 .tip (.cut .p 68 .tip (.cut .p 69 (.dp 3) (.cut .p 70 .tip (.cut .p 71 .tip (.cut .p 72 .tip (.cut .a 2 .tip (.cut .b 1 .tip (.cut .s 37 .tip (.cut .s 38 (.ds 2) (.cut .s 39 (.ds 3) (.cut .s 40 (.ds 2) (.cut .p 73 (.cut .c 1 .tip (.cut .a 3 .tip (.cut .b 2 (.cut .a 4 .tip (.cut .e 1 (.cut .c 2 .tip (.cut .a 5 .tip .tip)) .tip)) .tip))) .tip))))))))))))))))
private def step4 : Tree := (.cut .a 2 (.cut .s 33 (.cut .s 32 (.cut .s 31 (.cut .b 1 .tip (.cut .p 95 .tip (.cut .p 104 (.cut .c 1 (.cut .p 96 .tip .tip) (.cut .p 103 .tip .tip)) .tip))) (.ds 2)) (.ds 3)) .tip) (.cut .s 33 (.cut .s 32 (.cut .s 31 (.cut .b 1 (.cut .p 103 .tip (.cut .c 1 (.cut .p 109 (.cut .a 3 (.cut .p 104 .tip .tip) (.cut .p 108 .tip (.cut .a 4 .tip (.cut .e 1 .tip .tip)))) .tip) (.cut .p 112 .tip (.cut .a 3 (.cut .p 113 (.cut .e 1 .tip (.cut .c 2 .tip .tip)) .tip) .tip)))) .tip) (.ds 2)) (.ds 3)) (.cut .s 34 (.ds 2) (.cut .s 35 (.ds 5) (.cut .s 36 (.ds 2) (.cut .b 1 .tip (.cut .p 91 (.cut .c 1 (.cut .p 85 (.cut .a 3 .tip (.cut .p 84 .tip (.dp 5))) .tip) (.cut .p 87 .tip (.cut .a 3 (.cut .p 88 .tip .tip) (.cut .p 90 .tip .tip)))) .tip)))))))
private def step5 : Tree := (.cut .p 164 (.cut .c 1 (.cut .a 3 (.cut .p 150 (.cut .b 2 .tip (.cut .e 1 (.cut .p 149 .tip .tip) .tip)) .tip) (.cut .p 157 .tip (.cut .p 161 (.cut .p 159 (.cut .b 2 (.cut .a 4 (.cut .e 1 .tip (.cut .p 158 .tip .tip)) (.cut .e 1 (.cut .p 158 .tip .tip) .tip)) .tip) (.cut .b 2 .tip (.cut .a 4 .tip (.cut .e 1 (.cut .p 160 .tip (.dp 7)) .tip)))) .tip))) .tip) (.cut .c 1 .tip (.cut .a 3 (.cut .p 166 .tip (.cut .p 169 (.cut .b 2 (.cut .p 167 .tip .tip) (.cut .p 168 .tip (.dp 13))) .tip)) (.cut .p 178 .tip (.cut .p 180 (.cut .b 2 (.cut .a 4 (.cut .e 1 .tip (.cut .p 179 .tip .tip)) .tip) .tip) (.cut .b 2 (.cut .a 4 .tip (.cut .p 181 (.cut .e 1 .tip .tip) .tip)) (.cut .a 4 (.cut .p 181 (.cut .e 1 .tip .tip) .tip) (.cut .p 182 .tip .tip))))))))
private def step6 : Tree := (.cut .s 30 (.ds 2) (.cut .p 183 (.cut .p 82 (.cut .s 35 (.cut .s 34 (.cut .s 33 (.cut .s 32 (.cut .s 31 (.cut .p 74 .tip (.cut .p 75 .tip (.cut .a 2 (.cut .b 1 (.cut .c 1 .tip (.cut .p 79 .tip .tip)) .tip) .tip))) (.ds 2)) (.ds 3)) (.ds 2)) (.ds 5)) (.cut .s 36 (.ds 2) step3)) (.cut .s 38 (.cut .s 37 (.cut .p 114 step4 (.cut .a 2 .tip (.cut .s 34 (.cut .s 33 (.cut .s 32 (.cut .s 31 (.cut .b 1 (.cut .p 119 (.cut .c 1 .tip (.cut .a 3 .tip (.cut .p 117 .tip (.cut .a 4 (.cut .p 118 .tip .tip) (.cut .p 118 .tip .tip))))) .tip) (.cut .p 148 .tip step5)) (.ds 2)) (.ds 3)) (.ds 2)) .tip))) (.ds 2)) .tip)) .tip))
private def step7 : Tree := (.cut .p 51 .tip (.cut .p 52 .tip (.cut .s 29 (.cut .p 90 .tip (.cut .p 181 (.cut .s 25 .tip (.cut .s 26 (.ds 2) (.cut .s 27 (.ds 3) (.cut .s 28 (.ds 2) step0)))) (.cut .s 25 (.cut .s 24 (.cut .s 23 (.cut .a 2 (.cut .p 606 .tip (.cut .b 1 (.cut .p 1229 (.cut .c 1 (.cut .p 638 (.cut .e 1 .tip .tip) .tip) (.cut .p 1109 .tip (.cut .e 1 (.cut .p 1116 (.cut .c 2 .tip .tip) .tip) (.cut .p 1220 .tip (.cut .c 2 .tip .tip))))) .tip) .tip)) .tip) (.ds 2)) (.ds 5)) (.cut .s 26 (.ds 2) (.cut .s 27 (.ds 3) (.cut .s 28 (.ds 2) (.cut .a 2 .tip (.cut .p 319 (.cut .b 1 .tip (.cut .p 224 .tip step2)) .tip)))))))) step6)))
private def step8 : Tree := (.cut .b 1 (.cut .s 69 (.cut .s 68 (.cut .s 67 (.cut .p 38 (.cut .p 37 (.cut .s 64 .tip (.cut .s 65 (.ds 5) (.cut .s 66 (.ds 2) (.cut .c 1 .tip .tip)))) .tip) (.cut .p 39 .tip (.cut .p 40 .tip (.cut .s 59 (.cut .c 1 .tip (.cut .a 3 .tip (.cut .a 4 (.cut .c 2 .tip (.cut .e 1 .tip .tip)) .tip))) .tip)))) (.ds 2)) (.ds 3)) .tip) (.cut .s 65 .tip (.cut .s 66 (.ds 2) (.cut .p 39 .tip (.cut .p 40 .tip (.cut .c 1 (.cut .s 67 (.cut .a 3 .tip .tip) .tip) (.cut .s 68 .tip (.cut .s 69 (.ds 3) (.cut .s 70 (.ds 2) (.cut .a 3 .tip (.cut .b 2 (.cut .a 4 .tip (.cut .c 2 .tip (.cut .a 5 .tip (.cut .e 1 .tip .tip)))) (.cut .a 4 (.cut .c 2 (.cut .e 1 (.cut .b 3 .tip .tip) .tip) .tip) .tip))))))))))))
private def step9 : Tree := (.cut .p 42 (.cut .p 41 (.cut .s 46 .tip (.cut .s 56 (.cut .s 55 (.cut .s 54 (.cut .s 53 (.cut .a 2 (.cut .b 1 (.cut .p 38 (.cut .p 37 (.cut .s 52 .tip (.cut .c 1 .tip .tip)) .tip) (.cut .p 39 .tip (.cut .p 40 .tip (.cut .s 47 (.cut .c 1 .tip .tip) .tip)))) (.cut .p 40 .tip (.cut .s 52 .tip (.cut .c 1 (.cut .b 2 .tip .tip) .tip)))) .tip) (.ds 2)) (.ds 5)) (.ds 2)) (.cut .s 57 (.ds 3) (.cut .s 58 (.ds 2) (.cut .a 2 (.cut .b 1 .tip (.cut .s 64 (.cut .s 63 (.cut .s 62 (.cut .s 61 (.cut .p 37 .tip (.cut .p 38 .tip (.cut .p 39 .tip .tip))) (.ds 2)) (.ds 3)) (.ds 2)) .tip)) step8))))) .tip) .tip)
private def step10 : Tree := (.cut .p 47 .tip (.cut .p 48 .tip (.cut .p 49 (.dp 7) (.cut .p 50 .tip (.cut .p 51 .tip (.cut .p 52 .tip (.cut .s 51 (.cut .s 50 (.cut .s 49 (.cut .s 48 (.cut .s 47 (.cut .a 2 .tip (.cut .b 1 (.cut .p 56 (.cut .p 55 (.cut .p 54 (.cut .p 53 (.cut .s 45 (.cut .s 44 (.cut .s 43 (.cut .c 1 (.cut .a 3 .tip .tip) .tip) (.ds 2)) (.ds 3)) .tip) .tip) .tip) .tip) .tip) (.cut .p 55 .tip (.cut .p 56 .tip (.cut .p 57 (.dp 3) (.cut .p 58 .tip (.cut .p 59 .tip (.cut .p 60 .tip (.cut .s 43 .tip (.cut .s 44 (.ds 2) (.cut .s 45 (.ds 3) (.cut .s 46 (.ds 2) .tip)))))))))))) (.ds 2)) (.ds 7)) (.ds 2)) (.ds 3)) .tip)))))))
private def step11 : Tree := (.cut .s 157 (.cut .b 1 (.cut .s 138 (.cut .s 127 (.cut .c 1 (.cut .a 3 .tip (.cut .s 124 .tip (.cut .s 125 (.ds 5) .tip))) .tip) (.cut .c 1 .tip (.cut .a 3 (.cut .s 130 .tip .tip) (.cut .s 137 .tip (.ds 2))))) .tip) .tip) (.cut .b 1 .tip (.cut .s 179 .tip (.cut .s 202 (.cut .c 1 (.cut .a 3 (.cut .s 181 (.cut .b 2 .tip .tip) .tip) (.cut .s 193 .tip (.cut .s 197 (.cut .b 2 (.cut .s 195 (.cut .a 4 .tip .tip) .tip) (.cut .s 195 .tip (.cut .a 4 .tip .tip))) .tip))) .tip) (.cut .c 1 .tip (.cut .a 3 (.cut .s 206 .tip (.cut .s 209 (.cut .b 2 (.cut .s 207 (.ds 3) .tip) .tip) .tip)) (.cut .s 225 .tip (.cut .s 228 (.cut .b 2 (.cut .a 4 (.cut .s 226 (.ds 2) .tip) .tip) .tip) (.cut .b 2 .tip (.cut .a 4 (.cut .s 229 (.cut .c 2 .tip .tip) .tip) (.cut .s 231 .tip (.ds 2))))))))))))
private def step12 : Tree := (.cut .s 111 (.cut .p 32 (.cut .p 31 (.cut .p 30 (.cut .p 29 (.cut .a 2 (.cut .s 83 .tip (.cut .b 1 (.cut .s 88 (.cut .c 1 .tip .tip) .tip) (.cut .s 108 .tip (.cut .c 1 (.cut .s 109 (.cut .b 2 .tip .tip) .tip) .tip)))) .tip) .tip) .tip) .tip) (.cut .p 33 (.dp 3) (.cut .p 34 .tip (.cut .p 35 .tip (.cut .p 36 .tip (.cut .a 2 .tip (.cut .s 87 (.cut .b 1 .tip (.cut .s 78 .tip (.cut .s 82 (.cut .c 1 (.cut .a 3 .tip (.cut .s 81 .tip (.ds 2))) .tip) (.cut .c 1 .tip (.cut .a 3 (.cut .s 83 .tip .tip) (.cut .s 86 .tip (.ds 3))))))) .tip))))))) (.cut .p 33 (.cut .p 32 (.cut .p 31 (.cut .p 30 (.cut .p 29 (.cut .a 2 (.cut .s 118 (.cut .b 1 .tip (.cut .c 1 .tip .tip)) .tip) (.cut .s 118 .tip step11)) .tip) .tip) .tip) (.dp 3)) .tip))
private def step13 : Tree := (.cut .s 22 .tip (.cut .s 41 (.cut .p 46 .tip (.cut .p 47 .tip (.cut .p 48 .tip (.cut .p 49 (.dp 7) (.cut .p 50 .tip step7))))) (.cut .s 42 (.ds 2) (.cut .p 67 (.cut .p 66 (.cut .p 65 (.cut .p 64 (.cut .p 63 (.cut .p 62 (.cut .p 61 (.cut .s 72 (.cut .s 71 (.cut .p 30 .tip (.cut .p 31 .tip (.cut .p 32 .tip (.cut .p 33 (.dp 3) (.cut .p 34 .tip (.cut .p 35 .tip (.cut .p 36 .tip (.cut .p 46 (.cut .p 45 (.cut .p 44 (.cut .p 43 step9 .tip) (.dp 3)) .tip) step10)))))))) (.ds 2)) (.cut .p 40 (.cut .p 39 (.cut .p 38 (.cut .p 37 step12 .tip) .tip) .tip) .tip)) .tip) .tip) .tip) (.dp 5)) .tip) .tip) .tip))))
private def step14 : Tree := (.cut .p 21 (.dp 3) (.cut .p 22 .tip (.cut .p 23 .tip (.cut .p 24 .tip (.cut .p 25 (.dp 5) (.cut .p 26 .tip (.cut .p 27 .tip (.cut .p 28 .tip (.cut .s 232 (.cut .a 1 (.cut .s 24 (.cut .s 23 (.cut .p 45 (.cut .p 44 (.cut .p 43 (.cut .p 42 (.cut .p 41 (.cut .p 33 (.cut .p 32 (.cut .p 31 (.cut .p 30 (.cut .p 29 (.cut .s 22 .tip (.cut .b 1 .tip .tip)) .tip) .tip) .tip) (.dp 3)) (.cut .p 34 .tip (.cut .p 35 .tip (.cut .p 36 .tip (.cut .s 20 (.cut .s 19 (.cut .b 1 (.cut .p 38 .tip (.cut .p 39 .tip .tip)) .tip) (.ds 2)) .tip))))) .tip) .tip) .tip) (.dp 3)) .tip) (.ds 2)) .tip) step13) .tip)))))))))
private def step15 : Tree := (.cut .p 14 .tip (.cut .p 15 .tip (.cut .p 16 .tip (.cut .s 17 (.cut .p 51 .tip (.cut .p 52 .tip (.cut .a 1 (.cut .p 64 (.cut .p 63 (.cut .p 62 (.cut .p 61 (.cut .b 1 (.cut .p 54 (.cut .p 53 (.cut .c 1 .tip .tip) .tip) .tip) (.cut .p 60 .tip (.cut .c 1 (.cut .e 1 .tip .tip) .tip))) .tip) .tip) .tip) .tip) .tip))) (.cut .s 18 (.ds 2) (.cut .p 17 (.cut .s 44 .tip (.cut .s 45 (.ds 3) (.cut .s 46 (.ds 2) (.cut .a 1 (.cut .s 53 (.cut .b 1 .tip (.cut .s 51 .tip (.cut .s 52 (.ds 2) (.cut .c 1 .tip .tip)))) .tip) .tip)))) (.cut .p 18 .tip (.cut .p 19 .tip (.cut .p 20 .tip step14)))))))))
private def step16 : Tree := (.cut .s 37 (.cut .p 29 .tip (.cut .p 30 .tip (.cut .p 31 .tip (.cut .p 32 .tip (.cut .p 33 (.dp 3) (.cut .p 34 .tip (.cut .p 35 .tip (.cut .p 36 .tip (.cut .s 36 (.cut .s 35 (.cut .s 34 (.cut .s 33 (.cut .s 32 (.cut .s 31 (.cut .a 2 (.cut .b 1 .tip .tip) .tip) (.ds 2)) (.ds 3)) (.ds 2)) (.ds 5)) (.ds 2)) .tip))))))))) (.cut .s 38 (.ds 2) (.cut .s 39 (.ds 3) (.cut .s 40 (.ds 2) (.cut .p 34 (.cut .p 33 (.cut .p 32 (.cut .p 31 (.cut .p 30 (.cut .p 29 (.cut .a 2 (.cut .b 1 .tip (.cut .s 41 .tip (.cut .s 42 (.ds 2) .tip))) (.cut .b 1 (.cut .s 43 .tip (.cut .s 44 (.ds 2) .tip)) .tip)) .tip) .tip) .tip) (.dp 3)) .tip) .tip)))))
private def step17 : Tree := (.cut .s 31 (.cut .a 2 (.cut .p 43 (.cut .p 42 (.cut .p 41 (.cut .b 1 .tip (.cut .s 29 .tip (.cut .s 30 (.ds 2) .tip))) .tip) .tip) .tip) (.cut .p 46 (.cut .p 45 (.cut .p 44 (.cut .p 43 (.cut .p 42 (.cut .p 41 (.cut .b 1 (.cut .s 30 .tip (.cut .a 3 (.cut .c 1 .tip (.cut .e 1 .tip .tip)) (.cut .c 1 (.cut .a 4 .tip (.cut .e 1 .tip .tip)) .tip))) .tip) .tip) .tip) .tip) (.dp 3)) .tip) (.cut .p 47 .tip (.cut .p 48 .tip (.cut .p 49 (.dp 7) (.cut .p 50 .tip (.cut .p 51 .tip (.cut .p 52 .tip (.cut .b 1 .tip (.cut .s 29 (.cut .a 3 .tip (.cut .c 1 .tip .tip)) .tip)))))))))) (.ds 2))
private def step18 : Tree := (.cut .b 1 (.cut .p 83 (.cut .a 3 (.cut .c 1 .tip (.cut .p 79 .tip (.cut .p 80 .tip .tip))) (.cut .c 1 (.cut .p 79 .tip (.cut .p 80 .tip .tip)) (.cut .p 82 .tip .tip))) .tip) (.cut .p 98 .tip (.cut .p 104 (.cut .a 3 (.cut .c 1 (.cut .p 100 (.cut .e 1 (.cut .p 99 .tip .tip) (.cut .p 99 .tip .tip)) .tip) (.cut .p 103 .tip .tip)) (.cut .c 1 (.cut .p 102 .tip (.cut .e 1 (.cut .p 103 .tip .tip) (.cut .p 103 .tip .tip))) .tip)) (.cut .a 3 .tip (.cut .c 1 .tip (.cut .p 107 .tip (.cut .p 108 .tip (.cut .e 1 (.cut .b 2 .tip (.cut .p 109 (.cut .a 4 .tip .tip) .tip)) (.cut .b 2 (.cut .p 109 (.cut .a 4 .tip .tip) .tip) (.cut .p 109 .tip .tip))))))))))
private def step19 : Tree := (.cut .p 347 (.cut .a 3 (.cut .c 1 (.cut .p 306 (.cut .e 1 .tip .tip) .tip) (.cut .p 338 .tip (.cut .e 1 (.cut .p 339 .tip .tip) .tip))) (.cut .c 1 (.cut .p 333 .tip (.cut .e 1 (.cut .p 339 (.cut .a 4 .tip (.cut .p 338 .tip .tip)) .tip) .tip)) .tip)) (.cut .a 3 (.cut .c 1 .tip (.cut .p 356 (.cut .e 1 .tip .tip) .tip)) (.cut .c 1 (.cut .p 357 (.cut .e 1 .tip (.cut .p 350 .tip (.cut .a 4 .tip (.cut .p 356 .tip (.dp 3))))) .tip) (.cut .p 393 .tip (.cut .e 1 (.cut .p 401 (.cut .a 4 .tip (.cut .p 400 .tip (.cut .a 5 .tip .tip))) .tip) (.cut .p 417 .tip (.cut .a 4 .tip (.cut .p 425 .tip .tip))))))))
private def step20 : Tree := (.cut .c 1 (.cut .p 2992 (.cut .p 2289 (.cut .e 1 (.cut .p 2083 (.cut .b 2 .tip (.cut .p 2078 .tip (.cut .b 3 .tip .tip))) .tip) .tip) (.cut .e 1 .tip (.cut .p 2537 .tip (.cut .b 2 (.cut .p 2540 (.cut .e 2 .tip .tip) .tip) (.cut .p 2978 .tip (.cut .b 3 (.cut .p 2981 (.cut .e 2 .tip .tip) .tip) (.cut .p 2988 .tip (.cut .e 2 (.cut .p 2989 (.dp 7) .tip) .tip)))))))) .tip) (.cut .p 11518 .tip (.cut .e 1 (.cut .p 40616 (.cut .b 2 (.cut .p 11887 (.cut .c 2 .tip (.cut .p 11884 .tip (.cut .c 3 .tip .tip))) .tip) (.cut .p 35053 .tip (.cut .p 37630 (.cut .c 2 (.cut .p 36611 (.cut .b 3 .tip (.cut .p 36578 .tip (.cut .b 4 .tip (.cut .p 36610 .tip .tip)))) .tip) .tip) (.cut .c 2 .tip (.cut .p 38683 .tip (.cut .b 3 (.cut .p 38707 (.cut .c 3 .tip .tip) .tip) (.cut .p 40549 .tip (.cut .p 40582 (.cut .b 4 (.cut .c 3 .tip (.cut .p 40575 .tip .tip)) .tip) (.cut .b 4 .tip (.cut .c 3 (.cut .p 40589 .tip (.cut .p 40590 .tip .tip)) (.cut .p 40615 .tip .tip))))))))))) .tip) .tip)))
private def step21 : Tree := (.cut .p 42627 (.cut .b 3 (.cut .p 42100 (.cut .a 6 .tip (.cut .p 41977 .tip (.cut .a 7 .tip (.cut .p 42087 .tip (.cut .a 8 .tip (.cut .p 42099 .tip .tip)))))) .tip) .tip) (.cut .b 3 .tip (.cut .p 43121 .tip (.cut .a 6 (.cut .p 43167 (.cut .b 4 .tip (.cut .p 43166 .tip .tip)) .tip) (.cut .p 44183 .tip (.cut .a 7 (.cut .p 44232 (.cut .b 4 .tip (.cut .p 44231 .tip .tip)) .tip) (.cut .p 44305 .tip (.cut .b 4 (.cut .p 44320 (.cut .a 8 .tip (.cut .p 44318 .tip (.cut .a 9 .tip .tip))) .tip) (.cut .p 44352 .tip (.cut .a 8 (.cut .p 44353 (.dp 17) .tip) (.cut .p 44366 .tip (.cut .a 9 (.cut .p 44367 .tip .tip) (.cut .p 44367 .tip (.cut .b 5 (.cut .p 44368 .tip (.dp 13)) (.cut .p 44368 .tip (.dp 13))))))))))))))))
private def step22 : Tree := (.cut .b 1 (.cut .p 293 .tip (.cut .p 426 step19 .tip)) (.cut .p 1853 .tip (.cut .a 3 step20 (.cut .c 1 (.cut .p 7527 .tip (.cut .e 1 (.cut .p 44369 (.cut .p 12872 (.cut .b 2 (.cut .a 4 .tip (.cut .p 11404 .tip (.cut .p 12188 (.cut .a 5 .tip (.cut .p 12096 .tip (.cut .a 6 .tip (.cut .p 12178 .tip (.cut .a 7 .tip (.cut .p 12187 .tip .tip)))))) .tip))) .tip) (.cut .b 2 .tip (.cut .a 4 (.cut .p 13411 .tip (.cut .p 13633 (.cut .b 3 .tip (.cut .p 13629 .tip (.cut .b 4 .tip .tip))) .tip)) (.cut .p 34016 .tip (.cut .a 5 (.cut .p 35481 (.cut .b 3 .tip (.cut .p 35450 .tip (.cut .b 4 .tip .tip))) .tip) (.cut .p 41017 .tip step21)))))) .tip) .tip)) .tip))))
private def step23 : Tree := (.cut .s 20 (.cut .s 19 (.cut .p 141 .tip (.cut .p 283 (.cut .a 2 (.cut .b 1 (.cut .p 154 (.cut .c 1 (.cut .p 144 (.cut .e 1 .tip (.cut .p 143 .tip .tip)) .tip) (.cut .p 150 .tip (.cut .e 1 .tip .tip))) .tip) (.cut .p 237 .tip (.cut .p 281 (.cut .p 257 (.cut .c 1 (.cut .p 249 (.cut .e 1 (.cut .p 240 (.cut .b 2 .tip .tip) .tip) (.cut .p 245 .tip (.cut .b 2 .tip .tip))) .tip) .tip) (.cut .c 1 .tip (.cut .p 265 .tip (.cut .e 1 (.cut .p 270 (.cut .b 2 (.cut .p 266 .tip .tip) .tip) .tip) (.cut .p 276 .tip (.cut .b 2 .tip .tip)))))) .tip))) .tip) (.cut .a 2 .tip step22))) (.ds 2)) (.ds 3))
private def step24 : Tree := (.cut .p 58 .tip (.cut .p 59 .tip (.cut .p 60 .tip (.cut .s 27 (.cut .s 26 (.cut .s 25 (.cut .s 24 (.cut .s 23 (.cut .p 121 (.cut .s 19 .tip (.cut .s 20 (.ds 2) (.cut .s 21 (.ds 3) (.cut .s 22 (.ds 2) (.cut .p 110 (.cut .p 78 (.cut .a 2 (.cut .b 1 (.cut .p 61 (.cut .c 1 .tip .tip) .tip) (.cut .p 72 .tip (.cut .p 75 (.cut .p 74 (.cut .p 73 (.cut .c 1 .tip .tip) .tip) .tip) .tip))) (.cut .b 1 (.cut .p 76 .tip (.cut .a 3 (.cut .c 1 (.cut .p 77 (.dp 7) .tip) .tip) .tip)) .tip)) (.cut .a 2 .tip step18)) .tip))))) (.cut .s 22 (.cut .s 21 step23 (.ds 2)) .tip)) (.ds 2)) (.ds 5)) (.ds 2)) (.ds 3)) .tip))))
private def step25 : Tree := (.cut .p 22 .tip (.cut .p 23 .tip (.cut .p 24 .tip (.cut .p 25 (.dp 5) (.cut .p 26 .tip (.cut .p 27 .tip (.cut .p 28 .tip (.cut .s 51 (.cut .s 50 (.cut .s 49 (.cut .s 48 (.cut .s 47 (.cut .a 1 .tip (.cut .p 57 (.cut .p 56 (.cut .p 55 (.cut .p 54 (.cut .p 53 (.cut .s 24 .tip (.cut .s 25 (.ds 5) (.cut .s 26 (.ds 2) (.cut .s 27 (.ds 3) (.cut .s 28 (.ds 2) (.cut .p 37 (.cut .s 29 .tip (.cut .s 30 (.ds 2) step16)) (.cut .p 38 .tip (.cut .p 39 .tip (.cut .p 40 .tip (.cut .s 34 (.cut .s 33 (.cut .s 32 step17 (.ds 3)) (.ds 2)) .tip)))))))))) .tip) .tip) .tip) (.dp 3)) step24)) (.ds 2)) (.ds 7)) (.ds 2)) (.ds 3)) .tip))))))))
private def step26 : Tree := (.cut .p 17 (.cut .s 27 .tip (.cut .s 28 (.ds 2) (.cut .a 1 (.cut .s 29 (.cut .b 1 .tip .tip) .tip) (.cut .s 261 .tip (.cut .a 2 (.cut .b 1 (.cut .s 296 (.cut .c 1 .tip .tip) .tip) (.cut .s 1032 .tip (.cut .s 2203 (.cut .c 1 (.cut .s 1100 (.cut .b 2 .tip (.cut .s 1098 .tip (.cut .b 3 .tip .tip))) .tip) (.cut .s 1937 .tip (.cut .b 2 (.cut .s 1947 (.cut .c 2 .tip .tip) .tip) (.cut .s 2184 .tip (.cut .c 2 (.cut .s 2190 (.cut .b 3 .tip .tip) .tip) (.cut .s 2197 .tip (.cut .b 3 .tip .tip))))))) .tip))) (.cut .b 1 (.cut .s 6150 .tip (.cut .a 3 (.cut .c 1 .tip .tip) .tip)) .tip)))))) (.cut .p 18 .tip (.cut .p 19 .tip (.cut .p 20 .tip (.cut .p 21 (.dp 3) step25)))))
private def step27 : Tree := (.cut .s 39 (.cut .s 38 (.cut .s 37 (.cut .r 26 .tip (.cut .r 27 (.dr 3) (.cut .r 28 (.dr 2) (.cut .a 2 (.cut .s 35 (.cut .s 34 (.cut .s 33 (.cut .s 32 (.cut .s 31 (.cut .r 30 .tip .tip) (.ds 2)) (.ds 3)) (.ds 2)) (.ds 5)) .tip) (.cut .s 33 .tip (.cut .s 34 (.ds 2) (.cut .s 35 (.ds 5) (.cut .s 36 (.ds 2) (.cut .b 1 (.cut .r 29 (.cut .a 3 .tip .tip) .tip) .tip))))))))) (.ds 2)) (.ds 3)) (.cut .s 40 (.ds 2) (.cut .r 29 (.cut .r 25 (.cut .r 24 (.cut .r 23 (.cut .a 2 (.cut .s 45 .tip (.cut .s 46 (.ds 2) (.cut .b 1 .tip (.cut .s 52 .tip .tip)))) .tip) (.dr 2)) (.dr 5)) (.cut .r 26 (.dr 2) (.cut .r 27 (.dr 3) (.cut .r 28 (.dr 2) (.cut .a 2 .tip (.cut .s 41 (.cut .b 1 .tip (.cut .a 3 .tip .tip)) .tip)))))) .tip)))
private def step28 : Tree := (.cut .r 21 (.cut .r 20 (.cut .r 19 (.cut .p 14 .tip (.cut .p 15 .tip (.cut .p 16 .tip (.cut .r 17 .tip (.cut .r 18 (.dr 2) (.cut .s 34 .tip (.cut .s 35 (.ds 5) (.cut .s 36 (.ds 2) (.cut .s 45 (.cut .s 44 (.cut .s 43 (.cut .a 2 (.cut .b 1 .tip (.cut .s 38 .tip .tip)) (.cut .b 1 (.cut .s 39 .tip (.cut .s 40 (.ds 2) .tip)) .tip)) (.ds 2)) (.ds 3)) .tip))))))))) (.dr 2)) (.dr 3)) (.cut .r 22 (.dr 2) (.cut .p 14 (.cut .p 13 (.cut .s 30 .tip step27) .tip) (.cut .p 15 .tip (.cut .p 16 .tip (.cut .s 31 (.cut .r 30 (.cut .r 24 (.cut .r 23 (.cut .a 2 .tip (.cut .b 1 (.cut .s 29 (.cut .a 3 .tip .tip) .tip) .tip)) (.dr 2)) .tip) .tip) .tip))))))
private def step29 : Tree := (.cut .r 17 .tip (.cut .r 18 (.dr 2) (.cut .r 20 (.cut .r 19 (.cut .s 80 .tip (.cut .a 2 (.cut .b 1 (.cut .s 81 (.ds 3) .tip) (.cut .s 103 .tip (.cut .s 105 (.cut .c 1 (.cut .s 104 (.ds 2) (.ds 3)) .tip) .tip))) (.cut .b 1 (.cut .s 113 .tip (.cut .a 3 (.cut .s 115 (.cut .c 1 .tip (.cut .s 114 (.ds 2) (.ds 5))) .tip) .tip)) .tip))) (.dr 2)) (.cut .r 21 (.dr 3) (.cut .r 22 (.dr 2) (.cut .s 67 (.cut .a 2 .tip (.cut .b 1 .tip (.cut .s 64 .tip (.cut .s 65 (.ds 5) (.cut .s 66 (.ds 2) (.cut .a 3 .tip (.cut .c 1 .tip (.cut .b 2 (.cut .a 4 .tip (.cut .a 5 (.cut .e 1 .tip .tip) .tip)) .tip)))))))) .tip))))))
private def step30 : Tree := (.cut .b 1 (.cut .s 121 (.cut .a 3 .tip (.cut .s 118 (.ds 2) (.cut .c 1 (.cut .s 119 (.ds 7) .tip) (.cut .s 120 .tip (.ds 11))))) .tip) (.cut .s 166 .tip (.cut .s 176 (.cut .a 3 (.cut .s 172 (.cut .c 1 (.cut .s 168 (.cut .b 2 .tip .tip) .tip) (.cut .s 170 .tip (.cut .b 2 .tip .tip))) .tip) .tip) (.cut .a 3 .tip (.cut .s 178 .tip (.cut .s 182 (.cut .c 1 (.cut .s 180 (.cut .b 2 (.cut .a 4 .tip .tip) .tip) (.cut .b 2 .tip (.cut .a 4 .tip .tip))) .tip) (.cut .c 1 .tip (.cut .s 183 (.ds 3) (.cut .s 185 (.cut .b 2 (.cut .a 4 .tip (.cut .s 184 (.ds 2) (.ds 5))) .tip) (.cut .b 2 .tip (.cut .a 4 .tip (.cut .s 186 (.ds 2) (.ds 11)))))))))))))
private def step31 : Tree := (.cut .s 235 (.cut .r 17 (.cut .a 2 (.cut .s 165 .tip (.cut .b 1 (.cut .s 171 (.cut .c 1 .tip .tip) .tip) .tip)) .tip) (.cut .r 18 (.dr 2) (.cut .a 2 .tip (.cut .s 187 step30 .tip)))) (.cut .r 18 (.cut .r 17 (.cut .a 2 (.cut .s 342 (.cut .b 1 .tip (.cut .s 314 .tip (.cut .c 1 (.cut .s 320 (.cut .b 2 .tip .tip) .tip) (.cut .s 335 .tip (.cut .b 2 .tip .tip))))) .tip) (.cut .s 420 .tip (.cut .b 1 (.cut .s 582 (.cut .s 488 (.cut .a 3 (.cut .s 460 (.cut .c 1 .tip (.cut .s 459 .tip (.ds 2))) .tip) .tip) (.cut .a 3 .tip (.cut .s 507 .tip (.cut .c 1 (.cut .s 520 (.cut .a 4 .tip (.cut .s 519 .tip (.ds 2))) .tip) (.cut .s 565 .tip (.cut .a 4 .tip (.cut .s 580 .tip (.cut .a 5 .tip (.cut .s 581 (.ds 7) (.ds 2)))))))))) .tip) .tip))) (.dr 2)) .tip))
private def step32 : Tree := (.cut .s 25 (.ds 5) (.cut .s 26 (.ds 2) (.cut .s 27 (.ds 3) (.cut .s 28 (.ds 2) (.cut .p 25 (.cut .p 24 (.cut .p 23 (.cut .p 22 (.cut .p 21 (.cut .p 20 (.cut .p 19 (.cut .p 18 (.cut .p 17 (.cut .s 57 (.cut .s 56 (.cut .s 55 (.cut .s 54 (.cut .s 53 step28 (.ds 2)) (.ds 5)) (.ds 2)) (.ds 3)) (.cut .s 58 (.ds 2) (.cut .r 24 (.cut .r 23 (.cut .s 117 (.cut .p 14 (.cut .p 13 step29 .tip) (.cut .p 15 .tip (.cut .p 16 .tip (.cut .r 17 .tip .tip)))) (.cut .p 15 (.cut .p 14 (.cut .p 13 (.cut .r 20 (.cut .r 19 step31 (.dr 2)) .tip) .tip) .tip) .tip)) (.dr 2)) .tip))) .tip) .tip) .tip) (.dp 3)) .tip) .tip) .tip) (.dp 5)) .tip)))))
private def step33 : Tree := (.cut .a 1 (.cut .p 14 (.cut .p 13 (.cut .s 27 (.cut .r 26 (.cut .r 19 (.cut .s 26 (.cut .s 25 (.cut .s 24 (.cut .s 23 (.cut .r 18 .tip (.cut .b 1 .tip .tip)) (.ds 2)) (.ds 5)) (.ds 2)) (.ds 3)) .tip) .tip) .tip) .tip) .tip) (.cut .p 34 (.cut .p 33 (.cut .p 32 (.cut .p 31 (.cut .p 30 (.cut .p 29 (.cut .s 23 (.cut .r 22 (.cut .r 21 (.cut .r 20 (.cut .r 19 (.cut .p 23 .tip (.cut .p 24 .tip (.cut .p 25 (.dp 5) (.cut .p 26 .tip (.cut .p 27 .tip (.cut .p 28 .tip (.cut .r 18 (.cut .r 17 (.cut .a 2 (.cut .b 1 .tip .tip) .tip) (.dr 2)) .tip))))))) (.dr 2)) (.dr 3)) (.dr 2)) .tip) (.cut .s 24 (.ds 2) step32)) .tip) .tip) .tip) (.dp 3)) .tip) .tip))
private def step34 : Tree := (.cut .p 50 (.cut .p 49 (.cut .p 48 (.cut .p 47 (.cut .p 46 (.cut .p 45 (.cut .p 44 (.cut .p 43 (.cut .p 42 (.cut .p 41 (.cut .r 187 (.cut .r 31 (.cut .s 19 (.cut .r 18 (.cut .r 17 (.cut .a 1 (.cut .p 16 .tip (.cut .p 17 .tip .tip)) (.cut .p 37 .tip (.cut .p 38 .tip (.cut .p 39 .tip (.cut .p 40 .tip (.cut .a 2 (.cut .b 1 .tip .tip) .tip)))))) (.dr 2)) .tip) (.cut .s 20 (.ds 2) (.cut .s 21 (.ds 3) (.cut .s 22 (.ds 2) step33)))) (.cut .s 32 .tip (.cut .r 32 (.dr 2) (.cut .s 33 .tip (.cut .r 33 (.dr 3) (.cut .s 34 .tip .tip)))))) .tip) .tip) .tip) .tip) (.dp 3)) .tip) .tip) .tip) (.dp 7)) .tip) .tip)
private def step35 : Tree := (.cut .r 13 (.cut .p 13 .tip (.cut .p 14 .tip (.cut .p 15 .tip (.cut .p 16 .tip (.cut .s 17 (.cut .p 28 .tip (.cut .a 1 (.cut .p 32 (.cut .p 31 (.cut .p 30 (.cut .p 29 (.cut .b 1 (.cut .c 1 .tip .tip) .tip) .tip) .tip) .tip) .tip) (.cut .p 1765 .tip (.cut .a 2 (.cut .b 1 (.cut .c 1 (.cut .p 2756 (.cut .e 1 .tip (.cut .p 2750 .tip (.cut .e 2 .tip .tip))) .tip) (.cut .p 8791 .tip (.cut .e 1 (.cut .p 9004 (.cut .c 2 .tip (.cut .p 9002 .tip (.cut .c 3 .tip .tip))) .tip) .tip))) .tip) .tip)))) (.cut .s 18 (.ds 2) step26)))))) (.cut .r 14 (.dr 2) (.cut .r 15 (.dr 3) (.cut .r 16 (.dr 2) (.cut .s 17 .tip (.cut .s 18 (.ds 2) (.cut .p 52 (.cut .p 51 step34 .tip) .tip)))))))
private def step36 : Tree := (.cut .r 11 (.cut .s 13 (.cut .p 22020 .tip (.cut .a 1 (.cut .b 1 (.cut .c 1 (.cut .e 1 (.cut .p 22021 (.dp 19) .tip) .tip) .tip) .tip) .tip)) (.cut .s 14 (.ds 2) (.cut .s 15 (.ds 3) (.cut .s 16 (.ds 2) (.cut .p 13 (.cut .s 181 .tip (.cut .a 1 (.cut .s 540 (.cut .b 1 (.cut .s 210 (.cut .c 1 .tip (.cut .s 209 .tip (.ds 2))) .tip) (.cut .s 375 .tip (.cut .c 1 (.cut .s 384 (.cut .b 2 .tip .tip) .tip) (.cut .s 521 .tip (.cut .b 2 (.cut .s 523 (.cut .c 2 .tip .tip) .tip) (.cut .s 537 .tip (.cut .c 2 (.cut .s 538 (.ds 2) .tip) (.cut .s 539 .tip (.ds 2))))))))) .tip) .tip)) step15))))) (.cut .r 12 (.dr 2) (.cut .s 13 .tip (.cut .s 14 (.ds 2) (.cut .s 15 (.ds 3) (.cut .s 16 (.ds 2) step35))))))

private def plan : Tree := (.cut .s 12 (.ds 2) (.cut .p 5 .tip (.cut .p 6 .tip (.cut .p 7 .tip (.cut .p 8 .tip (.cut .p 9 (.dp 3) (.cut .p 10 .tip (.cut .p 11 .tip (.cut .p 12 .tip step36)))))))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem exhausted : check root plan = true := by decide +kernel

theorem impossible {x : X} (h : Facts x) (z : Fits x root) : False :=
  certify h z exhausted

end Cover
/- Adapted from the preceding four-support proof for second prime ≥ 11.
The absent-three estimate now distinguishes seven from the other factors. -/

namespace SevenCoordinates

private lemma ratio (x n l : ℕ) (hx : l+1 ≤ x) :
    l * G x (n+1) ≤ (l+1)*x^n := by
  have he : G x n * (x-1) + 1 = x^n := by
    have aux := geom_sum_mul_add (x-1) n
    rw [Nat.sub_add_cancel (show 1 ≤ x by omega)] at aux
    exact aux
  have hl := Nat.mul_le_mul_left (G x n) (show l ≤ x-1 by omega)
  have hs : G x (n+1) = x^n + G x n := geom_sum_succ'
  rw [hs]
  linarith only [hl,he]

private lemma split_prime_power {m : ℕ} (hm : m ≠ 0) :
    m^2 = ∏ x ∈ m.primeFactors, x^(2*m.factorization x) ∧
    (∑ x ∈ (m^2).divisors, x) =
      ∏ x ∈ m.primeFactors, G x (2*m.factorization x + 1) := by
  have hmp : (m^2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by decide)
  constructor
  · have h := Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hm)
    simpa only [hmp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using h
  · rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hm)]
    simp only [hmp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one, G]

/-- Without 3 the four abundance factors give an upper bound of
(7/6)(11/10)^3, strictly below 5/3. -/
private lemma has_three {p m d : ℕ} (hp : 5 ≤ p) (hm : m ≠ 0)
    (hpow : ((p+1)/2)*d = ∏ x ∈ m.primeFactors, x^(2*m.factorization x))
    (hsum : (∏ x ∈ m.primeFactors, G x (2*m.factorization x + 1)) = p*d)
    (hcard : m.primeFactors.card = 4) (hseven : 7 ∈ m.primeFactors)
    (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ q = 7 ∨ 11 ≤ q) :
    3 ∈ m.primeFactors := by
  by_contra h3
  let S := m.primeFactors.erase 7
  let U := fun x => G x (2*m.factorization x+1)
  let V := fun x => x^(2*m.factorization x)
  have hsize : S.card = 3 := by
    rw [show S = m.primeFactors.erase 7 by rfl, Finset.card_erase_of_mem hseven, hcard]
  have hu : U 7 * (∏ x ∈ S, U x) = p*d := (Finset.mul_prod_erase _ U hseven).trans hsum
  have hv : V 7 * (∏ x ∈ S, V x) = ((p+1)/2)*d :=
    (Finset.mul_prod_erase _ V hseven).trans hpow.symm
  have hrest : (∏ x ∈ S, 10 * U x) ≤ ∏ x ∈ S, 11 * V x := by
    refine Finset.prod_le_prod' fun x hx => ?_
    obtain ⟨hx7,hxm⟩ := Finset.mem_erase.mp hx
    have hx3 : x ≠ 3 := by rintro rfl; exact h3 hxm
    exact ratio x _ 10 (((hsecond x hxm).resolve_left hx3).resolve_left hx7)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    hsize] at hrest
  have hlocal : 6 * U 7 ≤ 7 * V 7 := ratio 7 _ 6 (by decide)
  have hall : (6*10^3)*(p*d) ≤ (7*11^3)*(((p+1)/2)*d) := by
    rw [← hu, ← hv]
    calc
      _ = (6 * U 7) * (10^3 * ∏ x ∈ S, U x) := by ring
      _ ≤ (7 * V 7) * (11^3 * ∏ x ∈ S, V x) := Nat.mul_le_mul hlocal hrest
      _ = _ := by ring
  have hpd : 0 < p*d := by
    rw [← hsum, ← (split_prime_power hm).2, ← ArithmeticFunction.sigma_one_apply]
    exact ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hm)
  have hd := Nat.mul_le_mul_right d (show 5*((p+1)/2) ≤ 3*p by omega)
  linarith only [hpd, hd, hall]

private lemma order_four {m : ℕ} (hcard : m.primeFactors.card = 4)
    (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ q = 7 ∨ 11 ≤ q)
    (h3 : 3 ∈ m.primeFactors) (hseven : 7 ∈ m.primeFactors) :
    ∃ r s : ℕ, 11 ≤ r ∧ r < s ∧ m.primeFactors = {3,7,r,s} := by
  let f := m.primeFactors.orderEmbOfFin hcard
  have hm (i : Fin 4) : f i ∈ m.primeFactors := Finset.orderEmbOfFin_mem _ _ _
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have hs : m.primeFactors = {f 0, f 1, f 2, f 3} := by
    have he : Finset.univ.image f = m.primeFactors := Finset.image_orderEmbOfFin_univ _ _
    rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide] at he
    simpa only [Finset.image_insert, Finset.image_singleton] using he.symm
  rw [hs] at h3 hseven
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3 hseven
  have ha := hsecond _ (hm 0)
  have hb := hsecond _ (hm 1)
  have hc := hsecond _ (hm 2)
  have hzero : f 0 = 3 := by omega
  have hone : f 1 = 7 := by omega
  exact ⟨f 2, f 3, by omega, h23, by rw [hs, hzero, hone]⟩

end SevenCoordinates

theorem coords7 {p m d : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m^2 = ((p+1)/2)*d) (hsig : (∑ x ∈ (m^2).divisors,x) = p*d)
    (hcard : m.primeFactors.card = 4) (hseven : 7 ∈ m.primeFactors)
    (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ q = 7 ∨ 11 ≤ q) :
    ∃ r s a b c e : ℕ, r.Prime ∧ s.Prime ∧ 11 ≤ r ∧ r < s ∧
      5 ≤ p ∧ p ≠ r ∧ p ≠ s ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧
      m.primeFactors = {3,7,r,s} ∧
      ((p+1)/2)*d = 3^(2*a)*7^(2*b)*r^(2*c)*s^(2*e) ∧
      G 3 (2*a+1)*G 7 (2*b+1)*G r (2*c+1)*G s (2*e+1) = p*d := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hm0 : m ≠ 0 := by obtain ⟨j,hj⟩ := hm; omega
  obtain ⟨hA,hB⟩ := SevenCoordinates.split_prime_power hm0
  have hpow := hprod.symm.trans hA
  have hsum := hB.symm.trans hsig
  have h3 := SevenCoordinates.has_three hp5 hm0 hpow hsum hcard hseven hsecond
  obtain ⟨r,s,hr11,hrs,hset⟩ := SevenCoordinates.order_four hcard hsecond h3 hseven
  have hmemr : r ∈ m.primeFactors := by rw [hset]; simp
  have hmems : s ∈ m.primeFactors := by rw [hset]; simp
  have hpos (u : ℕ) (hu : u ∈ m.primeFactors) : 0 < m.factorization u :=
    (Nat.prime_of_mem_primeFactors hu).factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hu)
  have hne (u : ℕ) (hu : u ∈ m.primeFactors) : p ≠ u := by
    intro he
    rw [← he] at hu
    exact hpm (Nat.dvd_of_mem_primeFactors hu)
  refine ⟨r,s,m.factorization 3,m.factorization 7,m.factorization r,m.factorization s,
    Nat.prime_of_mem_primeFactors hmemr, Nat.prime_of_mem_primeFactors hmems,
    hr11,hrs,hp5,hne _ hmemr,hne _ hmems,hpos _ h3,hpos _ hseven,
    hpos _ hmemr,hpos _ hmems,hset,?_,?_⟩
  · rw [hset] at hpow
    simpa [show (3:ℕ) ≠ r by omega, show (3:ℕ) ≠ s by omega,
      show (7:ℕ) ≠ r by omega, show (7:ℕ) ≠ s by omega, hrs.ne, mul_assoc] using hpow
  · rw [hset] at hsum
    simpa [show (3:ℕ) ≠ r by omega, show (3:ℕ) ≠ s by omega,
      show (7:ℕ) ≠ r by omega, show (7:ℕ) ≠ s by omega, hrs.ne, mul_assoc] using hsum



/-- The five finite geometric factors of an Euler coordinate packet have
exact product two. The last exponent is one and p is odd. -/
theorem balance7 {p r s a b c e d : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hl : 11 ≤ r) (hrs : r < s)
    (fac : ((p+1)/2)*d = 3^(2*a)*7^(2*b)*r^(2*c)*s^(2*e))
    (tot : G 3 (2*a+1)*G 7 (2*b+1)*G r (2*c+1)*G s (2*e+1) = p*d) :
    Cover.val (Cover.times (Cover.times (Cover.times (Cover.times
      (Cover.f 3 (2*a)) (Cover.f 7 (2*b))) (Cover.f r (2*c)))
      (Cover.f s (2*e))) (Cover.f p 1)) = 2 := by
  have htwo : 2*((p+1)/2) = p+1 := by omega
  have hlast : G p (1+1) = p+1 := by simp [G, Finset.sum_range_succ, add_comm]
  let M := 3^(2*a)*7^(2*b)*r^(2*c)*s^(2*e)*p
  let S := G 3 (2*a+1)*G 7 (2*b+1)*G r (2*c+1)*G s (2*e+1)*G p (1+1)
  have hpos : 0 < M := by
    have hr : 0 < r := by omega
    have hs : 0 < s := by omega
    have hpp := hp.pos
    unfold M
    positivity
  have he : S = 2*M := by
    unfold S M
    rw [tot,hlast,← htwo,← fac]
    ring
  rw [Cover.fG (by decide : 1 < 3),Cover.fG (by decide : 1 < 7),
      Cover.fG (by omega : 1 < r),Cover.fG (by omega : 1 < s),Cover.fG hp.one_lt]
  simp only [Cover.times,Cover.val,pow_one]
  change (S : ℚ) / M = 2
  rw [div_eq_iff (show (M:ℚ) ≠ 0 by positivity)]
  exact_mod_cast he


end SourceFree

open SourceFree

theorem sevenCase (p m d : Nat) (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m) (hprod : m ^ 2 = ((p + 1) / 2) * d) (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d) (hcard : m.primeFactors.card = 4) (hseven : 7 ∈ m.primeFactors) (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ q = 7 ∨ 11 ≤ q) : False := by
  obtain ⟨r,s,a,b,c,e,hr,hs,hl,hrs,hp5,hpr,hps,ha,hb,hc,he,_,fac,tot⟩ :=
    coords7 hp hp4 hm hpm hprod hsig hcard hseven hsecond
  let x : Cover.X := ⟨p,r,s,a,b,c,e⟩
  have hx : Cover.Facts x :=
    ⟨hp,hr,hs,hp4,hrs,hpr,hps,balance7 hp hp4 hl hrs fac tot⟩
  apply Cover.impossible hx
  have hs12 : 12 ≤ s := by omega
  exact ⟨⟨hp5,.inl rfl⟩,⟨hl,.inl rfl⟩,⟨hs12,.inl rfl⟩,⟨ha,.inl rfl⟩,
    ⟨hb,.inl rfl⟩,⟨hc,.inl rfl⟩,⟨he,.inl rfl⟩⟩

namespace EarlierBound
/- Problem by WillR. Proof for Alexander Richard Towell by Shannon
(OpenAI Codex, GPT-6) and Codex subagents. Uses only Mathlib. -/

namespace SourceEleven

def G (x n : ℕ) := ∑ i ∈ Finset.range n, x^i

lemma G_mul (x a b : ℕ) (hx : 1 < x) :
    G x (a*b) = G x a * G (x^a) b := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  rw [mul_comm (G x a), mul_assoc]
  unfold G
  rw [geom_sum_mul_of_one_le hx.le, geom_sum_mul_of_one_le hx.le,
    geom_sum_mul_of_one_le (one_le_pow₀ hx.le),pow_mul]

lemma G_dvd (x a b : ℕ) (hx : 1 < x) (hab : a ∣ b) : G x a ∣ G x b := by
  obtain ⟨k,rfl⟩ := hab
  rw [G_mul x a k hx]
  exact dvd_mul_right _ _

lemma G_cast (x n t : ℕ) (hx : (x : ZMod t) = 1) :
    t ∣ G x n ↔ t ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp [G,hx]

lemma x_cast (x t : ℕ) (hx : x % t = 1) : (x : ZMod t) = 1 := by
  rw [← ZMod.natCast_mod x t, hx,Nat.cast_one]

/-- For an odd prime and x ≡ 1 mod t, the t-term geometric sum is t mod t². -/
lemma exact_one (x t : ℕ) (ht : t.Prime) (ht2 : 2 < t) (hx : x % t = 1) :
    ¬ t^2 ∣ G x t := by
  have he : x = 1 + t * (x/t) := by
    simpa only [hx] using (Nat.mod_add_div x t).symm
  have ec : (x : ZMod (t^2)) = 1 + (t : ZMod (t^2)) * ((x/t : ℕ) : ZMod (t^2)) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ZMod (t^2))) he
  have h := odd_sq_dvd_geom_sum₂_sub (1 : ZMod (t^2)) ((x/t : ℕ) : ZMod (t^2))
    (ht.odd_of_ne_two (by omega))
  have hzero : (t : ZMod (t^2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_self]
  rw [hzero, zero_dvd_iff,sub_eq_zero,← ec] at h
  have hcast : (G x t : ZMod (t^2)) = (t : ZMod (t^2)) := by
    simpa [G] using h
  intro hd
  have heq := (ZMod.natCast_eq_zero_iff t (t^2)).mp
    (hcast.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  have hle := Nat.le_of_dvd ht.pos heq
  nlinarith

lemma G_gt (x t : ℕ) (hx : 1 < x) (ht : 1 < t) : t < G x t := by
  calc
    t = ∑ _i ∈ Finset.range t, (1 : ℕ) := by simp
    _ < _ := Finset.sum_lt_sum (fun i _ => one_le_pow₀ hx.le)
      ⟨1,Finset.mem_range.mpr ht,by simpa using hx⟩

/-- A prime factor distinct from t sees x as an element of order t. -/
lemma prime_order (x t u : ℕ) (ht : t.Prime) (hu : u.Prime) (hne : u ≠ t)
    (hd : u ∣ G x t) : t ∣ u-1 := by
  let _ : Fact u.Prime := ⟨hu⟩
  let _ : Fact t.Prime := ⟨ht⟩
  have h1 : (x : ZMod u) ≠ 1 := by
    intro he
    have hub := (G_cast x t u he).mp hd
    exact hne ((Nat.dvd_prime ht).mp hub |>.resolve_left hu.ne_one)
  have h0 : (G x t : ZMod u) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (x : ZMod u)^t = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul]
    have hs : (∑ i ∈ Finset.range t, (x : ZMod u)^i) = 0 := by simpa [G] using h0
    rw [hs,zero_mul]
  have hne0 : (x : ZMod u) ≠ 0 := by
    intro hz
    rw [hz,zero_pow ht.ne_zero] at hpow
    exact zero_ne_one hpow
  have ho : orderOf (x : ZMod u) = t := orderOf_eq_prime hpow h1
  rw [← ho,orderOf_dvd_iff_pow_eq_one]
  exact ZMod.pow_card_sub_one_eq_one hne0

/-- The non-t part of G is greater than one. Under the source exclusion,
any of its prime divisors must be p. -/
lemma source (t y p d Q : ℕ) (ht : t.Prime) (ht2 : 2 < t)
    (hy : 1 < y) (hy1 : y % t = 1) (hp : p.Prime)
    (hY : G y t ∣ Q) (hQ : Q ∣ p*d)
    (hres : ∀ u : ℕ, u.Prime → u ∣ d → u ≠ t → u ∣ Q → ¬ t ∣ u-1) :
    p ∣ G y t ∧ t ∣ p-1 := by
  have htY : t ∣ G y t := (G_cast y t t (x_cast y t hy1)).mpr dvd_rfl
  obtain ⟨k,hk⟩ := htY
  have hk1 : k ≠ 1 := by
    intro he
    have hgt := G_gt y t hy ht.one_lt
    rw [hk,he,mul_one] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨u,hu,huk⟩ := Nat.exists_prime_and_dvd hk1
  have hut : u ≠ t := by
    rintro rfl
    apply exact_one y u ht ht2 hy1
    rw [hk,sq]
    exact Nat.mul_dvd_mul_left _ huk
  have huY : u ∣ G y t := by rw [hk]; exact dvd_mul_of_dvd_right huk _
  have hord := prime_order y t u ht hu hut huY
  have huQ := huY.trans hY
  have hup : u ∣ p := (hu.dvd_mul.mp (huQ.trans hQ)).resolve_right
    (fun hud => hres u hu hud hut huQ hord)
  have he : u = p := ((Nat.dvd_prime hp).mp hup).resolve_left hu.ne_one
  rw [← he]
  exact ⟨huY,hord⟩



/-- At a Fermat prime t, an odd geometric sum can vanish only for base 1 mod t. -/
lemma fermat_return {t x k : ℕ} (ht : t.Prime) (hf : ∃ w : ℕ, t-1 = 2^w)
    (h : t ∣ G x (2*k+1)) : x % t = 1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hg := (ZMod.natCast_eq_zero_iff _ _).mpr h
  unfold G at hg
  push_cast at hg
  have hp : (x : ZMod t)^(2*k+1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,hg,zero_mul]
  have hx : (x : ZMod t) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2*k+1 ≠ 0)] at hp
    exact zero_ne_one hp
  obtain ⟨w,hw⟩ := hf
  have hc : Nat.Coprime (t-1) (2*k+1) := by
    rw [hw]
    exact (Nat.coprime_two_left.mpr (show Odd (2*k+1) from ⟨k,rfl⟩)).pow_left w
  have one : (x : ZMod t) = 1 := orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_iff_pow_eq_one.mpr
      (ZMod.pow_card_sub_one_eq_one hx)) (orderOf_dvd_iff_pow_eq_one.mpr hp)
  exact Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff x 1 t).mp (by simpa using one))
    ht.one_lt

lemma own_factor (x k : ℕ) (hx : 1 < x) : ¬ x ∣ G x (k+1) := by
  have e : G x (k+1) = x * G x k + 1 := by rw [G,G,geom_sum_succ]
  rw [e]
  intro h
  exact (not_le.mpr hx) (Nat.le_of_dvd (by decide : 0 < 1)
    ((Nat.dvd_add_right (dvd_mul_right x (G x k))).mp h))



lemma source_mod_ne {u t : ℕ} (hu : Nat.Prime u) (ht : Nat.Prime t)
    (hne : u % t ≠ 1) : ¬ t ∣ u-1 := by
  intro hd
  have e := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [Nat.sub_add_cancel hu.pos,zero_add] at e
  exact hne (Nat.mod_eq_of_modEq e ht.one_lt)


private lemma bound (x n A B : ℕ) (h : B ≤ A) (hstep : A + B*x ≤ A*x) :
    B*G x (n+1) ≤ A*x^n := by
  induction n with
  | zero => simpa [G] using h
  | succ j ih =>
    have he : G x (j+1+1) = G x (j+1) + x^(j+1) := Finset.sum_range_succ _ _
    rw [he, mul_add, pow_succ]
    calc
      _ ≤ A*x^j + B*(x^j*x) := Nat.add_le_add_right ih _
      _ = (A+B*x)*x^j := by ring
      _ ≤ (A*x)*x^j := Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

private lemma times {A B x u C D y v : ℕ}
    (hx : A*x ≤ B*u) (hy : C*y ≤ D*v) : (A*C)*(x*y) ≤ (B*D)*(u*v) := by
  calc
    _ = (A*x)*(C*y) := by ring
    _ ≤ (B*u)*(D*v) := Nat.mul_le_mul hx hy
    _ = _ := by ring



theorem nonfive {p q r s a b c e d m : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hm : Odd m) (hpm : ¬ p ∣ m) (hprod : m^2=((p+1)/2)*d)
    (hr : r.Prime) (hs : s.Prime) (hl : 11 ≤ q) (hqr : q < r) (hrs : r < s)
    (supp : m.primeFactors = {3,q,r,s})
    (hc : ((p+1)/2)*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = p*d) :
    p = 5 := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hprod
    exact pow_ne_zero 2 hm0 hprod
  have h13 : p ≠ 13 := by
    rintro rfl
    have h7 : 7 ∣ m := (show Nat.Prime 7 by decide).dvd_of_dvd_pow (n := 2) (by
      rw [hprod]
      exact dvd_mul_right 7 d)
    have he := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 7 by decide,h7,hm0⟩
    rw [supp] at he
    simp at he
    omega
  have hr13 : 13 ≤ r := by
    obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
    omega
  have hs17 : 17 ≤ s := by
    by_contra! h
    interval_cases s <;> norm_num at hs <;> omega
  have h3 := bound 3 (2*a) 3 2 (by decide) (by decide)
  have h11 := bound q (2*b) 11 10 (by decide) (by omega)
  have h13r := bound r (2*c) 13 12 (by decide) (by omega)
  have prod := times (times h3 h11) h13r
  have lp : p < 19 := by
    have u := times prod (bound s (2*e) 17 16 (by decide) (by omega))
    rw [hg,←hc,←mul_assoc,←mul_assoc] at u
    have z := Nat.le_of_mul_le_mul_right u hd
    norm_num at z
    omega
  have ne17 : p ≠ 17 := by
    rintro rfl
    have hs19 : 19 ≤ s := by
      have hns : s ≠ 17 := by
        intro eq
        apply hpm
        exact Nat.dvd_of_mem_primeFactors (by rw [supp,eq]; simp)
      obtain ⟨k,hk⟩ := hs.odd_of_ne_two (by omega)
      omega
    have u := times prod (bound s (2*e) 19 18 (by decide) (by omega))
    rw [hg,←hc,←mul_assoc,←mul_assoc] at u
    have z := Nat.le_of_mul_le_mul_right u hd
    norm_num at z
  interval_cases p <;> norm_num at hp <;> omega

/-- A local contribution to the prime 5 requires two distinct support
primes congruent to 1 modulo 5. The second is supplied by the fifth block. -/
theorem fives {q r s a b c e d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d) :
    (q%5=1 ∧ r%5=1) ∨ (q%5=1 ∧ s%5=1) ∨ (r%5=1 ∧ s%5=1) := by
  have ht : Nat.Prime 5 := by decide
  have ret (x n : ℕ) (hx : x.Prime) (hxS : x = q ∨ x = r ∨ x = s)
      (hD : 5 ∣ G x (2*n+1)) (hp : G x (2*n+1) ∣ 5*d) :
      (q%5=1 ∧ r%5=1) ∨ (q%5=1 ∧ s%5=1) ∨ (r%5=1 ∧ s%5=1) := by
    have hx1 := fermat_return ht ⟨2,rfl⟩ hD
    have len := (G_cast x _ 5 (x_cast _ _ hx1)).mp hD
    by_contra hbad
    have no : ∀ u : ℕ, u.Prime → u ∣ d → u ≠ 5 → u ∣ G x (2*n+1) → ¬ 5 ∣ u-1 := by
      intro u hu hd _ hG
      have hne : u ≠ x := by
        rintro rfl
        exact own_factor u _ hx.one_lt hG
      apply source_mod_ne hu ht
      intro hu5
      have hd' : u ∣ 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e) :=
        hc ▸ dvd_mul_of_dvd_right hd 3
      have hloc : u = q ∨ u = r ∨ u = s := by
        rcases hu.dvd_mul.mp hd' with h|h
        · rcases hu.dvd_mul.mp h with h|h
          · rcases hu.dvd_mul.mp h with h|h
            · have he := (Nat.prime_dvd_prime_iff_eq hu (by decide : Nat.Prime 3)).mp
                (hu.dvd_of_dvd_pow h)
              omega
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hq).mp (hu.dvd_of_dvd_pow h))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hr).mp (hu.dvd_of_dvd_pow h)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hs).mp (hu.dvd_of_dvd_pow h)))
      rcases hloc with h|h|h <;> rcases hxS with hh|hh|hh <;> omega
    have hh := (source 5 x 5 d _ ht (by decide) hx.one_lt hx1 ht
        (G_dvd x 5 _ hx.one_lt len) hp no).2
    exact (by decide : ¬ 5 ∣ 5-1) hh
  have h5 : 5 ∣ G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) := by
    rw [hg]; exact dvd_mul_right _ _
  rw [ht.dvd_mul,ht.dvd_mul,ht.dvd_mul] at h5
  rcases h5 with (((h|h)|h)|h)
  · exact ((by decide : 3 % 5 ≠ 1) (fermat_return ht ⟨2,rfl⟩ h)).elim
  · exact ret q b hq (.inl rfl) h (by
      rw [← hg]
      exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  · exact ret r c hr (.inr (.inl rfl)) h (by
      rw [← hg]
      exact (dvd_mul_left _ _).mul_right _)
  · exact ret s e hs (.inr (.inr rfl)) h (by
      rw [← hg]; exact dvd_mul_left _ _)

/-- A second factor t in the geometric sum forces a second block of length t. -/
lemma two_blocks (t x n : ℕ) (ht : t.Prime) (ht2 : 2 < t)
    (hx : 1 < x) (hx1 : x % t = 1) (htn : t ∣ n) (h2 : t^2 ∣ G x n) :
    G x t * G (x^t) t ∣ G x n := by
  obtain ⟨k,rfl⟩ := htn
  have htY : t ∣ G x t := (G_cast x t t (x_cast x t hx1)).mpr dvd_rfl
  obtain ⟨c,hc⟩ := htY
  have htc : ¬ t ∣ c := by
    intro htc
    apply exact_one x t ht ht2 hx1
    rw [hc,sq]
    exact Nat.mul_dvd_mul_left _ htc
  rw [G_mul x t k hx, hc, mul_assoc, sq] at h2
  have htG : t ∣ G (x^t) k :=
    (ht.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left ht.pos h2)).resolve_left htc
  have he : ((x^t : ℕ) : ZMod t) = 1 := by rw [Nat.cast_pow,x_cast x t hx1,one_pow]
  have htk := (G_cast (x^t) k t he).mp htG
  rw [G_mul x t k hx]
  exact Nat.mul_dvd_mul_left _ (G_dvd _ _ _ (one_lt_pow₀ hx ht.ne_zero) htk)

private lemma three_base {x k : ℕ} (hd : 3 ∣ G x (2*k+1)) : x % 3 = 1 :=
  fermat_return (by decide) ⟨1,by decide⟩ hd

private lemma third_factor (x : ℕ) (hx : 1 < x) (hx3 : x % 3 = 1) :
    ∃ u : ℕ, u.Prime ∧ u ∣ G x 3 ∧ u % 3 = 1 := by
  have ht : Nat.Prime 3 := by decide
  have hd : 3 ∣ G x 3 := (G_cast x 3 3 (x_cast x 3 hx3)).mpr dvd_rfl
  obtain ⟨k,hk⟩ := hd
  have hk1 : k ≠ 1 := by
    intro he
    have hgt := G_gt x 3 hx (by decide)
    rw [hk,he,mul_one] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨u,hu,huk⟩ := Nat.exists_prime_and_dvd hk1
  have hne : u ≠ 3 := by
    intro he
    subst u
    apply exact_one x 3 ht (by decide) hx3
    rw [hk,sq]
    exact Nat.mul_dvd_mul_left _ huk
  have huG : u ∣ G x 3 := by rw [hk]; exact dvd_mul_of_dvd_right huk _
  refine ⟨u,hu,huG,?_⟩
  by_contra hnot
  exact source_mod_ne hu ht hnot (prime_order x 3 u ht hu hne huG)

private lemma nine_forces {x k q r s d : ℕ} (hx : 1 < x)
    (hxs : x = q ∨ x = r ∨ x = s)
    (hsrc : ∀ w : ℕ, w.Prime → w ∣ 5*d → w % 3 = 1 → w = q ∨ w = r ∨ w = s)
    (hg : G x (2*k+1) ∣ 5*d) (h9 : 9 ∣ G x (2*k+1)) :
    q % 3 = 1 ∧ r % 3 = 1 ∧ s % 3 = 1 := by
  have ht : Nat.Prime 3 := by decide
  have h3 := dvd_trans (by decide : 3 ∣ 9) h9
  have hx3 := three_base h3
  have htn := (G_cast x _ 3 (x_cast x 3 hx3)).mp h3
  have hpair := two_blocks 3 x (2*k+1) ht (by decide) hx hx3 htn h9
  obtain ⟨u,hu,huG,hu3⟩ := third_factor x hx hx3
  have hx33 : x^3 % 3 = 1 := by rw [Nat.pow_mod,hx3]
  obtain ⟨v,hv,hvG,hv3⟩ := third_factor (x^3) (one_lt_pow₀ hx (by decide)) hx33
  have huQ : u ∣ G x (2*k+1) := (dvd_mul_of_dvd_left huG _).trans hpair
  have hvQ : v ∣ G x (2*k+1) := (dvd_mul_of_dvd_right hvG _).trans hpair
  have hux : u ≠ x := by intro e; subst u; exact own_factor x _ hx huQ
  have hvx : v ≠ x := by intro e; subst v; exact own_factor x _ hx hvQ
  have huv : u ≠ v := by
    intro e
    subst v
    have hxpow : ((x^3 : ℕ) : ZMod u) = 1 := by
      rw [Nat.cast_pow]
      apply sub_eq_zero.mp
      rw [← geom_sum_mul]
      have he : (∑ i ∈ Finset.range 3, (x : ZMod u)^i) = 0 := by
        simpa only [G,Nat.cast_sum,Nat.cast_pow] using
          ((ZMod.natCast_eq_zero_iff _ _).mpr huG)
      rw [he,zero_mul]
    have hd := (G_cast (x^3) 3 u hxpow).mp hvG
    have hh := (Nat.prime_dvd_prime_iff_eq hu ht).mp hd
    omega
  have huS := hsrc u hu (huQ.trans hg) hu3
  have hvS := hsrc v hv (hvQ.trans hg) hv3
  omega

private lemma high_pair {y z : ℕ} (h : 27 ∣ y*z) (hy : ¬ 9 ∣ y) : 9 ∣ z := by
  have ht : Nat.Prime 3 := by decide
  by_cases h3 : 3 ∣ y
  · obtain ⟨w,rfl⟩ := h3
    have hw : ¬ 3 ∣ w := by
      intro hw
      exact hy (Nat.mul_dvd_mul_left 3 hw)
    rw [mul_assoc] at h
    have h9 : 9 ∣ w*z := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h
    exact ((ht.coprime_iff_not_dvd.mpr hw).pow_left 2).dvd_of_dvd_mul_left h9
  · have h9 := dvd_trans (by decide : 9 ∣ 27) h
    exact ((ht.coprime_iff_not_dvd.mpr h3).pow_left 2).dvd_of_dvd_mul_left h9

private lemma three_each {x y z : ℕ} (h : 27 ∣ x*y*z) (hy : ¬ 9 ∣ y) (hz : ¬ 9 ∣ z) :
    3 ∣ x := by
  have ht : Nat.Prime 3 := by decide
  by_contra hx
  rw [mul_assoc] at h
  have h27 : 27 ∣ y*z := ((ht.coprime_iff_not_dvd.mpr hx).pow_left 3).dvd_of_dvd_mul_left h
  exact hz (high_pair h27 hy)

/-- If the exponent of 3 is at least four, then each other support prime is
one modulo 3. Two blocks from a single base give two distinct such primes. -/
theorem three_bound {q r s a b c e d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hl : 11 ≤ q) (hqr : q < r) (hrs : r < s)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d) :
    a ≤ 1 ∨ (q % 3 = 1 ∧ r % 3 = 1 ∧ s % 3 = 1) := by
  by_cases ha : a ≤ 1
  · exact .inl ha
  right
  have h81 : 81 ∣ 3*d := by
    rw [hc]
    have h := pow_dvd_pow 3 (show 4 ≤ 2*a by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
  have h27 : 27 ∣ d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h81
  have ht : Nat.Prime 3 := by decide
  have hsrc (w : ℕ) (hw : w.Prime) (hd : w ∣ 5*d) (hw3 : w % 3 = 1) :
      w = q ∨ w = r ∨ w = s := by
    have hwd := (hw.dvd_mul.mp hd).resolve_left (fun h => by
      have e := (Nat.prime_dvd_prime_iff_eq hw (by decide : Nat.Prime 5)).mp h
      omega)
    have hws : w ∣ 3*d := dvd_mul_of_dvd_right hwd _
    rw [hc] at hws
    rcases hw.dvd_mul.mp hws with h1|h1
    · rcases hw.dvd_mul.mp h1 with h2|h2
      · rcases hw.dvd_mul.mp h2 with h3|h3
        · have he := (Nat.prime_dvd_prime_iff_eq hw ht).mp (hw.dvd_of_dvd_pow h3)
          omega
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hw hq).mp (hw.dvd_of_dvd_pow h3))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hw hr).mp (hw.dvd_of_dvd_pow h2)))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hw hs).mp (hw.dvd_of_dvd_pow h1)))
  have hqg : G q (2*b+1) ∣ 5*d := by
    rw [← hg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hrg : G r (2*c+1) ∣ 5*d := by
    rw [← hg]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hsg : G s (2*e+1) ∣ 5*d := by rw [← hg]; exact dvd_mul_left _ _
  by_cases hq9 : 9 ∣ G q (2*b+1)
  · exact nine_forces (by omega) (.inl rfl) hsrc hqg hq9
  by_cases hr9 : 9 ∣ G r (2*c+1)
  · exact nine_forces (by omega) (.inr (.inl rfl)) hsrc hrg hr9
  by_cases hs9 : 9 ∣ G s (2*e+1)
  · exact nine_forces (by omega) (.inr (.inr rfl)) hsrc hsg hs9
  have hall : 27 ∣ G q (2*b+1)*G r (2*c+1)*G s (2*e+1) := by
    have hcop := ht.coprime_iff_not_dvd.mpr (own_factor 3 (2*a) ht.one_lt)
    apply (hcop.pow_left 3).dvd_of_dvd_mul_left
    rw [← mul_assoc,← mul_assoc,hg]
    exact dvd_mul_of_dvd_right h27 _
  refine ⟨three_base (three_each hall hr9 hs9),?_,?_⟩
  · rw [mul_comm (G q _) (G r _)] at hall
    exact three_base (three_each hall hq9 hs9)
  · rw [mul_comm,← mul_assoc] at hall
    exact three_base (three_each hall hq9 hr9)

end SourceEleven

namespace SourceEleven

namespace FiveAbund

private lemma grow (x n : ℕ) : x * G x n ≤ G x (n+1) := by
  unfold G
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]
  omega

/-- Cross-multiplied lower bound from an initial geometric sum. -/
private lemma lower (x n k A B : ℕ) (h : k ≤ n) (h0 : A*x^k ≤ B*G x (k+1)) :
    A*x^n ≤ B*G x (n+1) := by
  induction n, h using Nat.le_induction with
  | base => exact h0
  | succ j _ ih =>
    calc
      _ = x * (A*x^j) := by rw [pow_succ]; ring
      _ ≤ x * (B*G x (j+1)) := Nat.mul_le_mul_left x ih
      _ = B * (x * G x (j+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (grow _ _)

/-- Uniform geometric upper bound, also for bases larger than the chosen one. -/
private lemma upper (x n A B : ℕ) (h : B ≤ A) (hstep : A + B*x ≤ A*x) :
    B*G x (n+1) ≤ A*x^n := by
  induction n with
  | zero => simpa [G] using h
  | succ j ih =>
    have he : G x (j+1+1) = G x (j+1) + x^(j+1) := Finset.sum_range_succ _ _
    rw [he, mul_add, pow_succ]
    calc
      _ ≤ A*x^j + B*(x^j*x) := Nat.add_le_add_right ih _
      _ = (A+B*x)*x^j := by ring
      _ ≤ (A*x)*x^j := Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

private lemma combine {A B x u C D y v : ℕ}
    (hx : A*x ≤ B*u) (hy : C*y ≤ D*v) : (A*C)*(x*y) ≤ (B*D)*(u*v) := by
  calc
    _ = (A*x)*(C*y) := by ring
    _ ≤ (B*u)*(D*v) := Nat.mul_le_mul hx hy
    _ = _ := by ring

private lemma prime5 {x : ℕ} (hp : x.Prime) (hl : 11 ≤ x) (hx : x%5 = 1) :
    x = 11 ∨ x = 31 ∨ 41 ≤ x := by
  have h := hp.eq_two_or_odd
  have h21 : x ≠ 21 := by intro he; subst x; norm_num at hp
  omega

private lemma prime3 {x : ℕ} (hp : x.Prime) (hl : 11 ≤ x) (hx : x%3 = 1) :
    x = 13 ∨ 19 ≤ x := by
  have h := hp.eq_two_or_odd
  omega

private lemma prime15 {x : ℕ} (hp : x.Prime) (hl : 11 ≤ x) (h3 : x%3 = 1) (h5 : x%5 = 1) :
    x = 31 ∨ x = 61 ∨ 151 ≤ x := by
  have h := hp.eq_two_or_odd
  have h91 : x ≠ 91 := by intro he; subst x; norm_num at hp
  have h121 : x ≠ 121 := by intro he; subst x; norm_num at hp
  omega

private lemma force13 {q r s a b c e d : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d)
    (ha1 : a = 1) : q = 13 ∨ r = 13 ∨ s = 13 := by
  have h13 : Nat.Prime 13 := by decide
  have h13d : 13 ∣ 5*d := by
    rw [← hg,ha1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  have hd := (h13.dvd_mul.mp h13d).resolve_left (by decide)
  have hprod := dvd_mul_of_dvd_right hd 3
  rw [hc] at hprod
  rcases h13.dvd_mul.mp hprod with h|h
  · rcases h13.dvd_mul.mp h with h|h
    · rcases h13.dvd_mul.mp h with h|h
      · exact ((show ¬ 13 ∣ 3 by decide) (h13.dvd_of_dvd_pow h)).elim
      · exact .inl ((Nat.prime_dvd_prime_iff_eq h13 hq).mp (h13.dvd_of_dvd_pow h)).symm
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq h13 hr).mp (h13.dvd_of_dvd_pow h)).symm)
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq h13 hs).mp (h13.dvd_of_dvd_pow h)).symm)

end FiveAbund

open FiveAbund

theorem five_abund {q r s a b c e d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hl : 11 ≤ q) (hqr : q < r) (hrs : r < s)
    (hc : 3*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e))
    (hg : G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = 5*d)
    (ha : 0 < a) (hb : 0 < b) (hcpos : 0 < c) (he : 0 < e)
    (threes : a ≤ 1 ∨ (q%3=1 ∧ r%3=1 ∧ s%3=1))
    (fives : (q%5=1 ∧ r%5=1) ∨ (q%5=1 ∧ s%5=1) ∨ (r%5=1 ∧ s%5=1)) : False := by
  have hr11 : 11 ≤ r := by omega
  have hs11 : 11 ≤ s := by omega
  have hd : 0 < d := by
    have h : 0 < 3*d := by
      rw [hc]
      have := hq.pos
      have := hr.pos
      have := hs.pos
      positivity
    omega
  have low {A B : ℕ}
      (h : A*(3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e)) ≤
            B*(G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1)))
      (hgt : B*5 < A*3) : False := by
    rw [← hc,hg,← mul_assoc,← mul_assoc] at h
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hgt hd)) h
  have high {A B : ℕ}
      (h : B*(G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1)) ≤
            A*(3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e)))
      (hlt : A*3 < B*5) : False := by
    rw [← hc,hg,← mul_assoc,← mul_assoc] at h
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hlt hd)) h
  have hs0 := lower s (2*e) 0 1 1 (by omega) (by simp [G])
  rcases threes with ha'|⟨hq3,hr3,hs3⟩
  · have ha1 : a = 1 := by omega
    have hf := force13 hq hr hs hc hg ha1
    have hcase : (q = 11 ∧ r = 13) ∨ (q = 13 ∧ 31 ≤ r ∧ 41 ≤ s) := by
      rcases fives with h|h|h
      · have := prime5 hq hl h.1
        have := prime5 hr hr11 h.2
        omega
      · have := prime5 hq hl h.1
        have := prime5 hs hs11 h.2
        omega
      · have := prime5 hr hr11 h.1
        have := prime5 hs hs11 h.2
        omega
    rcases hcase with ⟨hq11,hr13⟩|⟨hq13,hr31,hs41⟩
    · have h1 := lower 3 (2*a) 2 13 9 (by omega) (by decide)
      have h2 := lower q (2*b) 2 133 121 (by omega) (by rw [hq11]; decide)
      have h3 := lower r (2*c) 2 183 169 (by omega) (by rw [hr13]; decide)
      exact low (combine (combine (combine h1 h2) h3) hs0) (by decide)
    · have h1 : 9 * G 3 (2*a+1) ≤ 13 * 3^(2*a) := by rw [ha1]; decide
      have h2 := upper q (2*b) 13 12 (by decide) (by omega)
      have h3 := upper r (2*c) 31 30 (by decide) (by omega)
      have h4 := upper s (2*e) 41 40 (by decide) (by omega)
      exact high (combine (combine (combine h1 h2) h3) h4) (by decide)
  · have h1 := upper 3 (2*a) 3 2 (by decide) (by decide)
    rcases prime3 hq hl hq3 with hq13 | hq19
    · have hrf : r%5 = 1 ∧ s%5 = 1 := by omega
      have hr' := prime15 hr hr11 hr3 hrf.1
      have hs' := prime15 hs hs11 hs3 hrf.2
      by_cases hr31 : r = 31
      · by_cases ha2 : 2 ≤ a
        · have hl1 := lower 3 (2*a) 4 121 81 (by omega) (by decide)
          have hl2 := lower q (2*b) 2 183 169 (by omega) (by rw [hq13]; decide)
          have hl3 := lower r (2*c) 2 993 961 (by omega) (by rw [hr31]; decide)
          exact low (combine (combine (combine hl1 hl2) hl3) hs0) (by decide)
        · have hu1 : 9 * G 3 (2*a+1) ≤ 13 * 3^(2*a) := by rw [show a = 1 by omega]; decide
          have hu2 := upper q (2*b) 13 12 (by decide) (by omega)
          have hu3 := upper r (2*c) 31 30 (by decide) (by omega)
          have hu4 := upper s (2*e) 41 40 (by decide) (by omega)
          exact high (combine (combine (combine hu1 hu2) hu3) hu4) (by decide)
      · have h2 := upper q (2*b) 13 12 (by decide) (by omega)
        have h3 := upper r (2*c) 61 60 (by decide) (by omega)
        have h4 := upper s (2*e) 151 150 (by decide) (by omega)
        exact high (combine (combine (combine h1 h2) h3) h4) (by decide)
    · have hh : 31 ≤ r ∧ 61 ≤ s := by
        rcases fives with h|h|h
        · have := prime15 hq hl hq3 h.1
          have := prime15 hr hr11 hr3 h.2
          omega
        · have := prime15 hq hl hq3 h.1
          have := prime15 hs hs11 hs3 h.2
          omega
        · have := prime15 hr hr11 hr3 h.1
          have := prime15 hs hs11 hs3 h.2
          omega
      have h2 := upper q (2*b) 19 18 (by decide) (by omega)
      have h3 := upper r (2*c) 31 30 (by decide) (by omega)
      have h4 := upper s (2*e) 61 60 (by decide) (by omega)
      exact high (combine (combine (combine h1 h2) h3) h4) (by decide)

end SourceEleven

namespace SourceEleven
private lemma geom11 (q n : ℕ) (h : 11 ≤ q) : 10 * G q (n+1) ≤ 11*q^n := by
  have he : G q n * (q-1) + 1 = q^n := by
    have aux := geom_sum_mul_add (q-1) n
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega)] at aux
    exact aux
  have hl := Nat.mul_le_mul_left (G q n) (show 10 ≤ q-1 by omega)
  have hs : G q (n+1) = q^n + G q n := geom_sum_succ'
  omega

private lemma split_prime_power {m : ℕ} (hm : m ≠ 0) :
    m^2 = ∏ x ∈ m.primeFactors, x^(2*m.factorization x) ∧
    (∑ x ∈ (m^2).divisors, x) =
      ∏ x ∈ m.primeFactors, G x (2*m.factorization x + 1) := by
  have hmp : (m^2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by decide)
  constructor
  · have h := Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hm)
    simpa only [hmp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using h
  · rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hm)]
    simp only [hmp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one, G]

private lemma small_three {p m d : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hm : m ≠ 0)
    (hpow : ((p+1)/2)*d = ∏ x ∈ m.primeFactors, x^(2*m.factorization x))
    (hsum : (∏ x ∈ m.primeFactors, G x (2*m.factorization x + 1)) = p*d)
    (hcard : m.primeFactors.card = 4)
    (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q) :
    3 ∈ m.primeFactors := by
  by_contra h3
  have ht : (∏ x ∈ m.primeFactors, 10 * G x (2*m.factorization x + 1)) ≤
      ∏ x ∈ m.primeFactors, 11 * x^(2*m.factorization x) := by
    apply Finset.prod_le_prod'
    intro x hx
    exact geom11 x _ ((hsecond x hx).resolve_left fun he => h3 (he ▸ hx))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    hcard, hsum, ← hpow] at ht
  have hpd : 0 < p*d := by
    rw [← hsum, ← (split_prime_power hm).2, ← ArithmeticFunction.sigma_one_apply]
    exact ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hm)
  have aux := hp.two_le
  have hd := Nat.mul_le_mul_right d (show 5*((p+1)/2) ≤ 3*p by omega)
  nlinarith only [hpd, hd, ht]

end SourceEleven

namespace SourceEleven

private theorem order_four {m : ℕ} (hcard : m.primeFactors.card = 4)
    (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q)
    (h3 : 3 ∈ m.primeFactors) :
    ∃ q r s : ℕ, 11 ≤ q ∧ q < r ∧ r < s ∧ m.primeFactors = {3,q,r,s} := by
  let f := m.primeFactors.orderEmbOfFin hcard
  have hm (i : Fin 4) : f i ∈ m.primeFactors := Finset.orderEmbOfFin_mem _ _ _
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have hs : m.primeFactors = {f 0, f 1, f 2, f 3} := by
    have he : Finset.univ.image f = m.primeFactors := Finset.image_orderEmbOfFin_univ _ _
    rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide] at he
    simpa only [Finset.image_insert, Finset.image_singleton] using he.symm
  rw [hs] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  have ha := hsecond _ (hm 0)
  have hb := hsecond _ (hm 1)
  have he : f 0 = 3 := by omega
  exact ⟨f 1, f 2, f 3, by omega, h12, h23, by rw [hs, he]⟩

theorem coords {p m d : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m^2 = ((p+1)/2)*d) (hsig : (∑ x ∈ (m^2).divisors,x) = p*d)
    (hcard : m.primeFactors.card = 4) (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q) :
    ∃ q r s a b c e : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ 11 ≤ q ∧ q < r ∧ r < s ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧ m.primeFactors = {3,q,r,s} ∧
      ((p+1)/2)*d = 3^(2*a)*q^(2*b)*r^(2*c)*s^(2*e) ∧
      G 3 (2*a+1)*G q (2*b+1)*G r (2*c+1)*G s (2*e+1) = p*d := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero _)
  obtain ⟨hA,hB⟩ := split_prime_power hm0
  have hpow := hprod.symm.trans hA
  have hsum := hB.symm.trans hsig
  have h3 := small_three hp hp4 (by obtain ⟨k,hk⟩ := hm; omega) hpow hsum hcard hsecond
  obtain ⟨q,r,s,hq,hqr,hrs,hset⟩ := order_four hcard hsecond h3
  have hmemq : q ∈ m.primeFactors := by rw [hset]; simp
  have hmemr : r ∈ m.primeFactors := by rw [hset]; simp
  have hmems : s ∈ m.primeFactors := by rw [hset]; simp
  have hpos (u : ℕ) (hu : u ∈ m.primeFactors) : 0 < m.factorization u :=
    (Nat.prime_of_mem_primeFactors hu).factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hu)
  refine ⟨q,r,s,m.factorization 3,m.factorization q,m.factorization r,m.factorization s,
    Nat.prime_of_mem_primeFactors hmemq, Nat.prime_of_mem_primeFactors hmemr,
    Nat.prime_of_mem_primeFactors hmems, hq,hqr,hrs,hpos _ h3,hpos _ hmemq,
    hpos _ hmemr,hpos _ hmems,hset,?_,?_⟩
  · rw [hset] at hpow
    simpa [show (3:ℕ) ≠ q by omega, show (3:ℕ) ≠ r by omega,
      show (3:ℕ) ≠ s by omega, hqr.ne, hrs.ne, (hqr.trans hrs).ne, mul_assoc] using hpow
  · rw [hset] at hsum
    simpa [show (3:ℕ) ≠ q by omega, show (3:ℕ) ≠ r by omega,
      show (3:ℕ) ≠ s by omega, hqr.ne, hrs.ne, (hqr.trans hrs).ne, mul_assoc] using hsum

end SourceEleven

open SourceEleven

theorem elevenCase (p m d : Nat) (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m) (hprod : m ^ 2 = ((p + 1) / 2) * d) (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d) (hcard : m.primeFactors.card = 4) (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ 11 ≤ q) : False := by
  obtain ⟨q,r,s,a,b,c,e,hq,hr,hs,hl,hqr,hrs,ha,hb,hc,he,supp,fac,tot⟩ :=
    coords hp hp4 hm hpm hprod hsig hcard hsecond
  have pe := nonfive hp hp4 hm hpm hprod hr hs hl hqr hrs supp fac tot
  subst p
  change 3*d = _ at fac
  exact five_abund hq hr hs hl hqr hrs fac tot ha hb hc he
    (three_bound hq hr hs hl hqr hrs fac tot) (fives hq hr hs fac tot)

end EarlierBound

theorem solution (p m d : Nat) (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m) (hprod : m ^ 2 = ((p + 1) / 2) * d) (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d) (hcard : m.primeFactors.card = 4) (hsecond : ∀ q, q ∈ m.primeFactors → q = 3 ∨ q = 7 ∨ 11 ≤ q) : False := by
  by_cases h7 : 7 ∈ m.primeFactors
  · exact sevenCase p m d hp hp4 hm hpm hprod hsig hcard h7 hsecond
  apply EarlierBound.elevenCase p m d hp hp4 hm hpm hprod hsig hcard
  intro q hq
  rcases hsecond q hq with h|h|h
  · exact .inl h
  · exact False.elim (h7 (h ▸ hq))
  · exact .inr h
