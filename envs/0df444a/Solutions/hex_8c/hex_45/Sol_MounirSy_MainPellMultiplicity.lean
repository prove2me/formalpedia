-- Prove2me | solution 1 for MounirSy.MainPellMultiplicity
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:19.010722+00:00
-- url     : https://prove2.me/submissions/669e3ffe-69d5-4f90-bc1e-e120521d8d26

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/003-pell-multiplicity/PellMultiplicity.lean
import Definitions.hex_18.hex_7e.Def_MounirSy_PellMultiplicity

/-! # Arbitrarily many multipliers on critical arithmetic progressions
Mounir Sy. Developed with AI assistance. Lean 4.33.0 and Mathlib v4.33.0.
The principal result is PellMultiplicity.many_on_progressions.
-/
namespace PellMultiplicity
set_option maxHeartbeats 1800000








theorem pell_facts (n : ℕ) :
    0 < (pell n).1 ∧ (n : ℤ) < (pell n).2 ∧ (pell n).2 % 2 = 1 ∧
    (pell n).1^2 + 1 = 2*(pell n).2^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hp, hq, ho, he⟩ := ih
    rw [pell]
    dsimp only
    refine ⟨by omega, by omega, by omega, ?_⟩
    linear_combination he

theorem critical_parameter (n : ℕ) : (pell n).2 = 2 * s n + 1 := by
  have h := (pell_facts n).2.2.1
  unfold s
  omega

/-- The Pell update is invertible over every residue ring. -/
def Same (d : ℤ) (i j : ℕ) : Prop :=
  (pell i).1 ≡ (pell j).1 [ZMOD d] ∧ (pell i).2 ≡ (pell j).2 [ZMOD d]

theorem step_same {d : ℤ} {i j : ℕ} (h : Same d i j) :
    Same d (i+1) (j+1) :=
  ⟨(h.1.mul_left 3).add (h.2.mul_left 4), (h.1.mul_left 2).add (h.2.mul_left 3)⟩

theorem undo_same {d : ℤ} {i j : ℕ} (h : Same d (i+1) (j+1)) :
    Same d i j := by
  have a := (h.1.mul_left 3).sub (h.2.mul_left 4)
  have b := (h.2.mul_left 3).sub (h.1.mul_left 2)
  rw [pell, pell] at a b
  dsimp only at a b
  ring_nf at a b
  exact ⟨a,b⟩

theorem returns (D : ℕ) (hd : 0 < D) :
    ∃ P : ℕ, 0 < P ∧ ∀ t : ℕ, Same (D : ℤ) (0+P*t) 0 := by
  let reduce (x : ℤ) : Fin D := ⟨(x % (D : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (by omega : 0 < (D : ℤ))
    omega⟩
  let f (n : ℕ) := (reduce (pell n).1, reduce (pell n).2)
  have collide : ∃ i j, i < j ∧ f i = f j := by
    by_contra! hu
    have inj : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with l|l|l
      · exact (hu i j l e).elim
      · exact l
      · exact (hu j i l e.symm).elim
    have fin := Finite.of_injective f inj
    exact fin.not_infinite (inferInstance : Infinite ℕ)
  obtain ⟨i,j,ij,eq⟩ := collide
  have rem {x y : ℤ} (e : reduce x = reduce y) : x ≡ y [ZMOD (D : ℤ)] := by
    have k := congrArg Fin.val e
    dsimp [reduce] at k
    have a := Int.emod_nonneg x (show (D : ℤ) ≠ 0 by omega)
    have b := Int.emod_nonneg y (show (D : ℤ) ≠ 0 by omega)
    change x % (D : ℤ) = y % (D : ℤ)
    omega
  have back : ∀ (l P : ℕ), Same (D : ℤ) (P+l) l → Same (D : ℤ) P 0 := by
    intro l
    induction l with
    | zero => exact fun P e => e
    | succ l ih => exact fun P e => ih P (undo_same e)
  let P := j-i
  have first : Same (D : ℤ) P 0 := by
    apply back i
    rw [show P+i=j by unfold P; omega]
    exact ⟨rem (congrArg Prod.fst eq.symm), rem (congrArg Prod.snd eq.symm)⟩
  have shift (n : ℕ) : Same (D : ℤ) (P+n) n := by
    induction n with
    | zero => exact first
    | succ n ih => exact step_same ih
  refine ⟨P,by unfold P; omega,?_⟩
  intro t
  induction t with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
  | succ t ih =>
    rw [show 0+P*(t+1)=P+(0+P*t) by ring]
    exact ⟨(shift _).1.trans ih.1, (shift _).2.trans ih.2⟩

theorem seven_inverse {x : ℤ} (hx : ¬ (7 : ℤ) ∣ x) (k : ℕ) :
    ∃ a b : ℤ, a*x + b*7^k = 1 := by
  have h : ∃ c d : ℤ, c*x + 7*d = 1 := by
    rw [Int.dvd_iff_emod_eq_zero] at hx
    have w : x%7=1 ∨ x%7=2 ∨ x%7=3 ∨ x%7=4 ∨ x%7=5 ∨ x%7=6 := by omega
    rcases w with h|h|h|h|h|h
    · exact ⟨1,-(x/7),by omega⟩
    · exact ⟨4,-4*(x/7)-1,by omega⟩
    · exact ⟨5,-5*(x/7)-2,by omega⟩
    · exact ⟨2,-2*(x/7)-1,by omega⟩
    · exact ⟨3,-3*(x/7)-2,by omega⟩
    · exact ⟨6,-6*(x/7)-5,by omega⟩
  obtain ⟨c,d,hc⟩ := h
  induction k with
  | zero => exact ⟨0,1,by ring⟩
  | succ k ih =>
    obtain ⟨a,b,e⟩ := ih
    refine ⟨a+c*b*7^k,d*b,?_⟩
    rw [pow_succ]
    linear_combination e + (b*7^k)*hc

theorem cancel_seven {x y : ℤ} (hx : ¬ (7 : ℤ) ∣ x) (k : ℕ)
    (h : (7 : ℤ)^k ∣ x*y) : (7 : ℤ)^k ∣ y := by
  obtain ⟨a,b,e⟩ := seven_inverse hx k
  obtain ⟨z,hz⟩ := h
  exact ⟨a*z+b*y, by linear_combination -y*e + a*hz⟩

theorem unit_prod {x y : ℤ} (hx : ¬ (7 : ℤ) ∣ x) (hy : ¬ (7 : ℤ) ∣ y) :
    ¬ (7 : ℤ) ∣ x*y := by
  intro h
  exact hy (by simpa using cancel_seven hx 1 (by simpa using h : (7:ℤ)^1 ∣ x*y))

theorem strip {c : ℤ} (h : 0 < c) :
    ∃ (k : ℕ) (d : ℤ), c=7^k*d ∧ ¬ (7 : ℤ) ∣ d := by
  suffices q : ∀ n : ℕ, ∀ x : ℤ, 0 < x → x ≤ n →
      ∃ (k : ℕ) (d : ℤ), x=7^k*d ∧ ¬ (7 : ℤ) ∣ d by
    exact q c.toNat c h (by omega)
  intro n
  induction n with
  | zero => intro x hx he; omega
  | succ n ih =>
    intro x hx he
    by_cases w : (7:ℤ) ∣ x
    · obtain ⟨y,e⟩ := w
      obtain ⟨k,d,f,z⟩ := ih y (by omega) (by omega)
      exact ⟨k+1,d,by rw [e,f,pow_succ]; ring,z⟩
    · exact ⟨0,x,by ring,w⟩

def A (D : ℕ) := 2*(pell D).2 - (pell D).1
def C (D : ℕ) := (pell D).1 - (pell D).2

theorem shift (i D : ℕ) :
    (pell (i+D)).1 = A D * (pell i).1 + 2*C D * (pell i).2 ∧
    (pell (i+D)).2 = C D * (pell i).1 + A D * (pell i).2 := by
  induction i with
  | zero => simp [A,C,pell]; constructor <;> ring
  | succ i ih =>
    rw [Nat.succ_add, pell, pell]
    dsimp only
    rw [ih.1,ih.2]
    constructor <;> ring

/-- An allowed stride whose second coordinate has a large exact power of seven. -/
theorem stride (P K : ℕ) (hp : 0 < P) :
    ∃ (d e : ℕ) (c h : ℤ), 0 < d ∧ 0 < e ∧ (K:ℤ) < 7^e ∧
      ¬(7:ℤ) ∣ c ∧ C (P*d) = 2*7^e*c ∧ A (P*d) = 1+2*(7^e)^2*h := by
  let k := K+1
  have big : (K:ℤ) < 7^k := by
    exact_mod_cast (show K < (7:ℕ)^k from lt_of_le_of_lt (by unfold k; omega : K ≤ k)
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 7) k)))
  obtain ⟨d,hd,r⟩ := returns (2*7^k) (by positivity)
  let D := P*d
  have hs : Same (2*7^k) D 0 := by
    have z := r P
    rw [Nat.zero_add,Nat.mul_comm d P] at z
    push_cast at z
    exact z
  have f : (pell 0).1 = 1 := rfl
  have l : (pell 0).2 = 1 := rfl
  have ha : 2*7^k ∣ A D - 1 := by
    have w := ((hs.2.mul_left 2).sub hs.1).symm.dvd
    rw [f,l] at w
    exact w
  have hc : 2*7^k ∣ C D := by
    have w := (hs.1.sub hs.2).symm.dvd
    rw [f,l,sub_self,sub_zero] at w
    exact w
  have hnorm : A D ^ 2 - 2 * C D ^ 2 = 1 := by
    unfold A C
    linear_combination -(pell_facts D).2.2.2
  have hpos : 0 < C D := by
    have t : 0 < D := Nat.mul_pos hp hd
    obtain ⟨hx,hy,_,he⟩ := pell_facts D
    unfold C
    by_contra! h
    nlinarith only [he, mul_nonneg (by omega : 0 ≤ (pell D).2 - (pell D).1)
      (by omega : 0 ≤ (pell D).2 + (pell D).1),
      mul_nonneg (by omega : 0 ≤ (pell D).2-2) (by omega : 0 ≤ (pell D).2+2)]
  obtain ⟨w,hw⟩ := hc
  have hwpos := pos_of_mul_pos_right (hw ▸ hpos : 0 < 2*7^k*w) (by positivity)
  obtain ⟨j,c,hj,hc⟩ := strip hwpos
  let e := k+j
  have ce : C D = 2*7^e*c := by rw [hw,hj,pow_add]; ring
  have hp7 : (7:ℤ) ∣ A D - 1 := by
    have dv : (7:ℤ) ∣ 7^k := by unfold k; simp
    exact dvd_trans (dvd_mul_of_dvd_right dv 2) ha
  have heven : 2 ∣ A D - 1 := dvd_trans (dvd_mul_right _ _) ha
  obtain ⟨z,hz⟩ := heven
  have ct : (7:ℤ)^(e+e) ∣ z := by
    apply cancel_seven (x := A D + 1) (by omega)
    refine ⟨4*c^2,?_⟩
    rw [pow_add]
    rw [ce] at hnorm
    linarith only [hnorm, congrArg (· * (A D + 1)) hz]
  obtain ⟨h,hh⟩ := ct
  rw [pow_add] at hh
  exact ⟨d,e,c,h,hd,by unfold e k; omega,lt_of_lt_of_le big
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 7) (by unfold e; omega)),hc,ce,by
      change A D = _
      rw [hh] at hz
      linarith only [hz]⟩

theorem raw (k : ℕ) : ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧
    u^2 - 2*v^2 = 7^k ∧ ¬ (7:ℤ) ∣ (u+3*v) := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨u,v,hu,hv,e,d⟩ := ih
    refine ⟨3*u+2*v,u+3*v,by omega,by omega,?_,?_⟩
    · rw [pow_succ]
      linear_combination 7*e
    · omega

theorem normal {g : ℤ} (_hg : 0 < g) (div : 7 ∣ g)
    (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : gap x y = g)
    (hd : ¬ (7:ℤ) ∣ (x+3*y)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ gap u v = g ∧ ¬ (7:ℤ) ∣ (u+3*v) ∧
      (u > 2*v ∨ v > u) := by
  suffices h : ∀ n : ℕ, ∀ u v : ℤ, u+v ≤ n → 0 ≤ u → 0 ≤ v → gap u v = g →
      (¬ (7:ℤ) ∣ (u+3*v)) → ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ gap r s = g ∧
      ¬ (7:ℤ) ∣ (r+3*s) ∧ (r > 2*s ∨ s > r) by
    exact h (x+y).toNat x y (by omega) hx hy hn hd
  intro n
  induction n with
  | zero => intro u v h hu hv _ e; omega
  | succ n ih =>
    intro u v h hu hv e d
    have mul : (7:ℤ) ∣ u^2 - 2*v^2 := by
      rw [← e] at div
      unfold gap at div
      rcases le_total 0 (u^2-2*v^2) with a|a
      · rwa [abs_of_nonneg a] at div
      · rwa [abs_of_nonpos a,dvd_neg] at div
    have up : 0 < u := by
      by_contra! a
      have f : u=0 := by omega
      rw [f] at mul
      have z := unit_prod (show ¬ (7:ℤ) ∣ v by omega) (show ¬ (7:ℤ) ∣ v by omega)
      rw [zero_pow (by decide : 2 ≠ 0),pow_two] at mul
      omega
    have vp : 0 < v := by
      by_contra! a
      have f : v=0 := by omega
      have z := unit_prod (show ¬ (7:ℤ) ∣ u by omega) (show ¬ (7:ℤ) ∣ u by omega)
      rw [f,zero_pow (by decide : 2 ≠ 0),pow_two] at mul
      omega
    by_cases w : u > 2*v ∨ v > u
    · exact ⟨u,v,up,vp,e,d,w⟩
    apply ih (2*v-u) (u-v) (by omega) (by omega) (by omega) _ (by omega)
    unfold gap
    rw [show (2*v-u)^2-2*(u-v)^2 = -(u^2-2*v^2) by ring,abs_neg]
    exact e

def aa (u v : ℤ) := u^2+2*v^2-4*u*v
def bb (u v : ℤ) := u^2+2*v^2-2*u*v

theorem starter (k : ℕ) (hk : 0 < k) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ gap u v = 7^k ∧
      0 < bb u v ∧ bb u v < 7^k ∧ ¬ (7:ℤ) ∣ (aa u v - 3*bb u v) := by
  obtain ⟨x,y,hx,hy,h,d⟩ := raw k
  have dv : (7:ℤ) ∣ 7^k := by simpa using pow_dvd_pow (7:ℤ) (show 1 ≤ k by omega)
  obtain ⟨u,v,hu,hv,e,r,w⟩ := normal (by positivity) dv x y hx hy
    (by unfold gap; rw [h,abs_of_pos (by positivity)]) d
  refine ⟨u,v,hu,hv,e,?_,?_,?_⟩
  · unfold bb
    nlinarith only [sq_nonneg (u-v),sq_pos_of_pos hv]
  · rw [← e]
    unfold bb gap
    rcases w with l|l
    · exact lt_of_lt_of_le (by nlinarith only [mul_pos hv (sub_pos.mpr l)])
        (le_abs_self (u^2-2*v^2))
    · exact lt_of_lt_of_le (by nlinarith only [mul_pos hu (sub_pos.mpr l)])
        (neg_le_abs (u^2-2*v^2))
  · have z := unit_prod (show ¬ (7:ℤ) ∣ (-2) by decide) (unit_prod r r)
    rw [show aa u v - 3*bb u v = -2*((u+3*v)*(u+3*v)) + 7*(2*u*v+2*v^2) by
        unfold aa bb; ring]
    omega

def xy (u v : ℤ) : ℕ → ℤ × ℤ
  | 0 => (u,v)
  | n+1 => ((xy u v n).1+2*(xy u v n).2, (xy u v n).1+(xy u v n).2)

def F (n : ℕ) (a b : ℤ) := (pell n).1*a+2*(pell n).2*b
def J (n : ℕ) (a b : ℤ) := (pell n).1*b+(pell n).2*a

theorem orbit (u v : ℤ) (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    0 < (xy u v n).1 ∧ 0 < (xy u v n).2 ∧
    gap (xy u v n).1 (xy u v n).2 = gap u v ∧
    (xy u v n).1^2 + 2*(xy u v n).2^2 =
      2*(pell n).2*bb u v - (pell n).1*aa u v ∧
    2*(xy u v n).1*(xy u v n).2 = (pell n).1*bb u v - (pell n).2*aa u v := by
  induction n with
  | zero => simp only [pell,xy]; exact ⟨hu,hv,trivial,by unfold aa bb; ring,by unfold aa bb; ring⟩
  | succ n ih =>
    obtain ⟨hx,hy,eg,et,eu⟩ := ih
    rw [xy,pell]
    dsimp only
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · unfold gap
      rw [show ((xy u v n).1+2*(xy u v n).2)^2-2*((xy u v n).1+(xy u v n).2)^2 =
        -((xy u v n).1^2-2*(xy u v n).2^2) by ring,abs_neg]
      exact eg
    · linear_combination 3*et+4*eu
    · linear_combination 2*et+3*eu


theorem invariant (u v : ℤ) :
    (aa u v)^2 + (gap u v)^2 = 2*(bb u v)^2 := by
  unfold gap aa bb
  rw [sq_abs]
  ring

theorem junit (n : ℕ) (a b g : ℤ) (eq : a^2+g^2=2*b^2) (dg : 7 ∣ g)
    (e : ¬ (7:ℤ) ∣ (a-3*b)) : ¬ (7:ℤ) ∣ J n a b := by
  let X := (pell n).1
  let Y := (pell n).2
  have p : X^2+1 = 2*Y^2 := (pell_facts n).2.2.2
  have t : F n a b ^ 2 - 2*J n a b ^ 2 = g^2 := by
    unfold F J
    linear_combination (a^2-2*b^2)*p - eq
  intro j
  have d := dvd_mul_of_dvd_left j (J n a b)
  have h := dvd_mul_of_dvd_left dg g
  rw [pow_two,pow_two,pow_two] at t
  have f : 7 ∣ F n a b := by
    by_contra w
    have := unit_prod w w
    omega
  have k : a-3*b = (-X-3*Y)*F n a b + (2*Y+3*X)*J n a b := by
    unfold F J
    linear_combination (a-3*b)*p
  apply e
  rw [k]
  exact dvd_add (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_right j _)

theorem linear_progression {D : ℕ} {g c h : ℤ}
    (hc : C D = 2*g*c) (ha : A D = 1+2*g^2*h)
    (n : ℕ) (a b : ℤ) (t : ℕ) :
    F (n+D*t) a b ≡ F n a b + 2*g*(2*c*J n a b)*(t:ℤ) [ZMOD 2*g^2] ∧
    g ∣ J (n+D*t) a b - J n a b := by
  induction t with
  | zero => simp [Int.ModEq.refl]
  | succ t ih =>
    let i := n + D*t
    rw [show n+D*(t+1) = i+D by unfold i; ring]
    have ef : F (i+D) a b = (1+2*g^2*h)*F i a b+4*g*c*J i a b := by
      unfold F J
      rw [(shift i D).1,(shift i D).2,hc,ha]
      ring
    have ej : J (i+D) a b = (1+2*g^2*h)*J i a b+2*g*c*F i a b := by
      unfold F J
      rw [(shift i D).1,(shift i D).2,hc,ha]
      ring
    obtain ⟨z,hz⟩ := ih.2
    change J i a b - J n a b = g*z at hz
    obtain ⟨w,hw⟩ := ih.1.dvd
    change F n a b + 2*g*(2*c*J n a b)*(t:ℤ) - F i a b = _ at hw
    constructor
    · rw [Int.modEq_iff_dvd,ef]
      push_cast
      exact ⟨w-h*F i a b-2*c*z, by linear_combination hw - 4*g*c*hz⟩
    · rw [ej]
      exact ⟨z+2*g*h*J i a b+2*c*F i a b, by linear_combination hz⟩

/-- Reduce the error into the centered interval by choosing a subprogression. -/
theorem center (f z : ℤ) (e : ℕ) (hu : ¬ (7:ℤ) ∣ z) :
    let g := (7:ℤ)^e
    ∃ (t : ℕ) (B : ℤ), -g ≤ B ∧ B ≤ g ∧
      ∀ l : ℕ, 2*g^2 ∣ f+2*g*z*((t+7^e*l:ℕ):ℤ)+B := by
  let g := (7:ℤ)^e
  have gp : 0 < g := by unfold g; positivity
  let w := (f+g)/(2*g)
  let B := 2*g*w-f
  have bound : -g ≤ B ∧ B ≤ g := by
    have eq := Int.emod_add_mul_ediv (f+g) (2*g)
    have d := Int.emod_nonneg (f+g) (by omega : 2*g ≠ 0)
    have r := Int.emod_lt_of_pos (f+g) (by omega : 0 < 2*g)
    unfold B w
    omega
  obtain ⟨a,b,k⟩ := seven_inverse hu e
  change a*z+b*g=1 at k
  let t := (-a*w % g).toNat
  let q := -a*w/g
  have he : (t:ℤ) + g*q = -a*w := by
    unfold t q
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ gp.ne')]
    exact Int.emod_add_mul_ediv _ _
  refine ⟨t,B,bound.1,bound.2,?_⟩
  intro l
  push_cast
  change 2*g^2 ∣ f+2*g*z*((t:ℤ)+g*l)+B
  refine ⟨b*w-z*q+z*l,?_⟩
  unfold B
  linear_combination 2*g*z*he - 2*g*w*k

theorem choose_class {D e : ℕ} {c h a b : ℤ}
    (hc : C D = 2*7^e*c) (ha : A D = 1+2*(7^e)^2*h)
    (hu : ¬ (7:ℤ) ∣ c) (n : ℕ) (hj : ¬ (7:ℤ) ∣ J n a b) :
    ∃ (t : ℕ) (B : ℤ), -(7:ℤ)^e ≤ B ∧ B ≤ 7^e ∧ ∀ l : ℕ,
      2*((7:ℤ)^e)^2 ∣ F (n+D*(t+7^e*l)) a b+B := by
  obtain ⟨t,B,lo,hi,k⟩ := center (F n a b) (2*c*J n a b) e
    (unit_prod (unit_prod (by decide) hu) hj)
  refine ⟨t,B,lo,hi,fun l => ?_⟩
  exact ((linear_progression hc ha n a b (t+7^e*l)).1.add_right B).dvd_iff.mpr (k l)


theorem endpoints {Y g b T f m B : ℤ} (hg : 0 < g) (hy : g < Y)
    (hb : 0 < b) (bd : b < g) (ht : 0 < T)
    (sum : T+f=4*Y*b) (prod : T*f=(2*Y^2-1)*g^2+2*b^2)
    (bl : -g ≤ B) (br : B ≤ g) (err : f+B=2*g^2*m) :
    (Y-1)^2 < m*(T-g) ∧ m*(T+g) < (Y+1)^2 := by
  have sr : g*(T+f) + 4*g^2 < 4*Y*g^2 := by
    rw [sum]
    have d := mul_le_mul_of_nonneg_right (show b+1 ≤ g by omega)
      (mul_nonneg (by omega : 0 ≤ Y) hg.le)
    linarith only [d,mul_lt_mul_of_pos_right hy hg]
  have b2 := mul_pos (sub_pos.mpr bd) (show 0 < g+b by omega)
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*g^2 by positivity)
    linarith only [prod,sr,congrArg (· * (T-g)) err,
      mul_le_mul_of_nonneg_right bl ht.le, mul_le_mul_of_nonneg_right br hg.le, sq_nonneg b]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*g^2 by positivity)
    linarith only [prod,sr,congrArg (· * (T+g)) err, b2, sq_nonneg g,
      mul_le_mul_of_nonneg_right br ht.le, mul_le_mul_of_nonneg_right br hg.le]

theorem realize {n : ℕ} {u v B g : ℤ} (hu : 0 < u) (hv : 0 < v)
    (eg : gap u v = g) (hb : 0 < bb u v) (bd : bb u v < g)
    (hy : g < (pell n).2) (bl : -g ≤ B) (br : B ≤ g)
    (dv : 2*g^2 ∣ F n (aa u v) (bb u v) + B) :
    ∃ m x y : ℤ, Witness (s n) m x y ∧ gap x y = g := by
  let x := (xy u v n).1
  let y := (xy u v n).2
  let T := x^2+2*y^2
  let a := aa u v
  let b := bb u v
  let f := F n a b
  obtain ⟨m,em⟩ := dv
  obtain ⟨hx,hy',gapxy,eq,_⟩ := orbit u v hu hv n
  have hp := (pell_facts n).2.2.2
  have hg : 0 < g := lt_trans hb bd
  have ht : 0 < T := by unfold T x y; positivity
  have ts : T+f = 4*(pell n).2*b := by
    change T = 2*(pell n).2*b - (pell n).1*a at eq
    unfold f F
    rw [eq]
    ring
  have tp : T*f = (2*(pell n).2^2-1)*g^2+2*b^2 := by
    have e := invariant u v
    rw [eg] at e
    change a^2+g^2=2*b^2 at e
    change T = 2*(pell n).2*b - (pell n).1*a at eq
    unfold f F
    rw [eq]
    linear_combination -((pell n).1^2)*e + (g^2-2*b^2)*hp
  obtain ⟨l,r⟩ := endpoints hg hy hb bd ht ts tp bl br em
  have e : g = |x^2-2*y^2| := (gapxy.trans eg).symm
  rw [critical_parameter n,e] at l r
  unfold T at l r
  have px : 0 < x := hx
  have py : 0 < y := hy'
  have lo : 2*(s n)^2 < m*x^2 ∧ (s n)^2 < m*y^2 := by
    have ht' : 0 < (x^2+2*y^2)-|x^2-2*y^2| := by
      rcases le_total 0 (x^2-2*y^2) with p|p
      · rw [abs_of_nonneg p]; nlinarith only [sq_pos_of_pos py]
      · rw [abs_of_nonpos p]; nlinarith only [sq_pos_of_pos px]
    have hm := pos_of_mul_pos_left (lt_of_le_of_lt (sq_nonneg _) l) ht'.le
    constructor
    · linarith only [l, mul_le_mul_of_nonneg_left (neg_le_abs (x^2-2*y^2)) hm.le]
    · linarith only [l, mul_le_mul_of_nonneg_left (le_abs_self (x^2-2*y^2)) hm.le]
  have hm : 0 < m := pos_of_mul_pos_left
    (lt_of_le_of_lt (sq_nonneg _) lo.2) (sq_nonneg y)
  exact ⟨m,x,y,⟨hm,px,py,lo.1,by
    linarith only [r, mul_le_mul_of_nonneg_left (le_abs_self (x^2-2*y^2)) hm.le],
    lo.2,by linarith only [r, mul_le_mul_of_nonneg_left (neg_le_abs (x^2-2*y^2)) hm.le]⟩,
    gapxy.trans eg⟩

/-- In any given progression, a subprogression admits a fixed gap above any bound. -/
theorem prescribe_large_gap (L P K : ℕ) (hp : 0 < P) :
    ∃ (r d : ℕ) (g : ℤ), 0 < d ∧ (K:ℤ) < g ∧
      ∀ t : ℕ, ∃ m x y : ℤ, Witness (s (L+P*(r+d*t))) m x y ∧ gap x y = g := by
  obtain ⟨d,e,c,h,hd,he,large,hc,ec,ea⟩ := stride P K hp
  let g := (7:ℤ)^e
  obtain ⟨u,v,hu,hv,eg,hb,bd,unit⟩ := starter e he
  have inv := invariant u v
  rw [eg] at inv
  have div : (7:ℤ) ∣ 7^e := by simpa using pow_dvd_pow (7:ℤ) (show 1 ≤ e by omega)
  obtain ⟨t,B,bl,br,all⟩ := choose_class ec ea hc L (junit L _ _ _ inv div unit)
  refine ⟨d*(t+7^e),d*7^e,g,by positivity,large,?_⟩
  intro i
  rw [show L + P * (d * (t + 7^e) + d * 7^e * i) =
    L+P*d*(t+7^e*(i+1)) by ring]
  refine realize hu hv eg hb bd ?_ bl br (all (i+1))
  have e1 : 7^e ≤ t+7^e*(i+1) := by nlinarith
  have e2 : 7^e ≤ L+P*d*(t+7^e*(i+1)) := by
    have : 0 < P*d := by positivity
    nlinarith
  have k := (pell_facts (L+P*d*(t+7^e*(i+1)))).2.1
  exact lt_of_le_of_lt (by unfold g; exact_mod_cast e2) k


theorem square_step {n m q x y : ℤ} (hn : 0 ≤ n) (hq : 0 < q) (hm : q ≤ m)
    (hx : 0 < x) (lo : q*n^2 < m*x^2) (hi : m*y^2 < q*(n+1)^2) : y ≤ x := by
  have mp : 0 < m := by omega
  have w : q*n < m*x := by
    by_contra! e
    have j := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ q*n+m*x by positivity)
    linarith only [j,mul_lt_mul_of_pos_left lo mp, mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ q*n^2 by positivity)]
  by_contra! e
  have z := mul_nonneg (by omega : 0 ≤ y-x-1) (by omega : 0 ≤ y+x+1)
  linarith only [lo,hi,hm,w,mul_nonneg mp.le z]

theorem unique {n m x y u v : ℤ} (hn : 0 ≤ n)
    (w : Witness n m x y) (z : Witness n m u v) : x=u ∧ y=v := by
  obtain ⟨mp,hx,hy,l,r,p,q⟩ := w
  obtain ⟨_,hu,hv,j,k,t,s⟩ := z
  have mm : 2 ≤ m := by
    by_contra! e
    have h : m=1 := by omega
    rw [h] at p q
    by_cases c : y ≤ n
    · nlinarith only [p,mul_nonneg (by omega : 0 ≤ n-y) (by omega : 0 ≤ n+y)]
    · nlinarith only [q,mul_nonneg (by omega : 0 ≤ y-n-1) (by omega : 0 ≤ y+n+1)]
  refine ⟨le_antisymm (square_step hn (by decide : (0:ℤ)<2) mm hu j r)
    (square_step hn (by decide : (0:ℤ)<2) mm hx l k),?_⟩
  exact le_antisymm (square_step hn (by decide : (0:ℤ)<1) (by omega : 1 ≤ m) hv
    (by simpa using t) (by simpa using q))
    (square_step hn (by decide : (0:ℤ)<1) (by omega : 1 ≤ m) hy
    (by simpa using p) (by simpa using s))

/-- A finite set of r distinct multipliers, each witnessed at gap at most K. -/
def BoundedMany (i r K : ℕ) : Prop :=
  ∃ S : Finset ℤ, S.card = r ∧ ∀ m ∈ S, ∃ u v : ℤ,
    Witness (s i) m u v ∧ gap u v ≤ (K:ℤ)

theorem extend {i r K : ℕ} {m x y g : ℤ} (h : BoundedMany i r K)
    (w : Witness (s i) m x y) (hg : (K:ℤ) < g) (e : gap x y = g) :
    BoundedMany i (r+1) g.toNat := by
  obtain ⟨S,sz,ok⟩ := h
  have hn : 0 ≤ s i := by
    have l := (pell_facts i).2.1
    have t := critical_parameter i
    omega
  have fresh : m ∉ S := by
    intro f
    obtain ⟨u,v,wu,le⟩ := ok m f
    obtain ⟨a,b⟩ := unique hn w wu
    rw [← a,← b,e] at le
    omega
  refine ⟨insert m S, by rw [Finset.card_insert_of_notMem fresh,sz],?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with q|q
  · subst j
    exact ⟨x,y,w,by omega⟩
  · obtain ⟨u,v,f,l⟩ := ok j q
    exact ⟨u,v,f,by omega⟩

theorem bounded_progression (r L P : ℕ) (hp : 0 < P) :
    ∃ a b K : ℕ, 0 < b ∧ ∀ t : ℕ, BoundedMany (L+P*(a+b*t)) r K := by
  induction r with
  | zero =>
    exact ⟨0,1,0,by decide,fun _ => ⟨∅,rfl,by simp⟩⟩
  | succ r ih =>
    obtain ⟨a,b,K,hb,ok⟩ := ih
    obtain ⟨z,d,g,hd,hg,f⟩ := prescribe_large_gap (L+P*a) (P*b) K (by positivity)
    refine ⟨a+b*z,b*d,g.toNat,by positivity,?_⟩
    intro t
    obtain ⟨m,x,y,w,e⟩ := f t
    rw [show L+P*a+P*b*(z+d*t)=L+P*(a+b*(z+d*t)) by ring] at w
    rw [show L+P*(a+b*z+b*d*t)=L+P*(a+b*(z+d*t)) by ring]
    exact extend (ok (z+d*t)) w hg e



/-- Every progression contains an entire subprogression with at least r multipliers. -/
theorem many_on_progressions (L P r : ℕ) (hp : 0 < P) :
    ∃ a b : ℕ, 0 < b ∧ ∀ t : ℕ, Many (L+P*(a+b*t)) r := by
  obtain ⟨a,b,K,hb,h⟩ := bounded_progression r L P hp
  refine ⟨a,b,hb,fun t => ?_⟩
  obtain ⟨S,k,ok⟩ := h t
  refine ⟨S,k,?_⟩
  intro m hm
  obtain ⟨u,v,w,_⟩ := ok m hm
  exact ⟨u,v,w⟩


/-! ## Simultaneous lower bound on every gap
This section includes the obstruction proof from CriticalGaps.lean. -/

/-- Integer constraints used in the central estimate. Here F = X*a + 2*Y*b,
T = u^2 + 2*v^2, B = 2*m*g^2 - F and a+b√2 = (X+Y√2)(u-v√2)^2. -/
private structure Bounds (X Y m g T a b F B : ℤ) : Prop where
  large : 200 ≤ Y
  xpos : 0 < X
  pellEq : X^2 + 1 = 2*Y^2
  gp : 0 < g
  mp : 3 ≤ m
  tp : g < T
  bp : 0 < b
  normEq : a^2 + g^2 = 2*b^2
  traceT : T = 2*Y*b - X*a
  traceF : F = X*a + 2*Y*b
  prod : T*F = X^2*g^2 + 2*b^2
  aux : T*a ≤ X*g^2
  err : B = 2*m*g^2 - F
  nz : B ≠ 0
  lo : (Y-1)^2 < m*(T-g)
  hi : m*(T+g) < (Y+1)^2

namespace Bounds
variable {X Y m g T a b F B : ℤ} (h : Bounds X Y m g T a b F B)
include h

private theorem scales :
    7*Y ≤ 5*X ∧ 2*X < 3*Y ∧ Y*g < 2*T ∧ 2*T < Y^2 := by
  have hy := h.large
  have hx := h.xpos
  have hg := h.gp
  have ht := h.tp
  have h1 : 7*Y ≤ 5*X := by
    by_contra! e
    nlinarith only [h.pellEq, mul_pos (show 0 < 7*Y + 5*X by omega)
      (sub_pos.mpr e), mul_nonneg (show 0 ≤ Y-200 by omega) (show 0 ≤ Y+200 by omega)]
  have h2 : 2*X < 3*Y := by
    by_contra! e
    nlinarith only [h.pellEq, mul_nonneg (show 0 ≤ 2*X + 3*Y by omega)
      (sub_nonneg.mpr e), sq_nonneg Y]
  have h3 : Y*g < 2*T := by
    have k := mul_lt_mul_of_pos_right h.lo (show 0 < T+g by omega)
    have l := mul_lt_mul_of_pos_right h.hi (show 0 < T-g by omega)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ Y by omega)
    linarith only [k,l,hg]
  refine ⟨h1, h2, h3, ?_⟩
  nlinarith only [h.hi, mul_nonneg (sub_nonneg.mpr h.mp) (show 0 ≤ T+g by omega),
    mul_nonneg (show 0 ≤ Y-200 by omega) (show 0 ≤ Y+196 by omega), hg]

private theorem b_bound : 8*b^2 ≤ T + 40*g^2 := by
  have ⟨_, hx, ht, hty⟩ := h.scales
  have hg := h.gp
  have hT := h.tp
  have hb := h.bp
  have hy := h.large
  by_cases ha : 0 ≤ a
  · have hsmall : a < 3*g := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ T by omega)
      linarith only [h.aux, mul_lt_mul_of_pos_right hx (sq_pos_of_pos hg),
        mul_lt_mul_of_pos_right ht hg]
    nlinarith only [h.normEq, mul_nonneg (show 0 ≤ 3*g+a by omega)
      (show 0 ≤ 3*g-a by omega), hT, hg]
  · have hem : 2*Y*b ≤ T := by
      linarith only [h.traceT, mul_nonpos_of_nonneg_of_nonpos h.xpos.le (by omega : a ≤ 0)]
    have k := mul_le_mul_of_nonneg_right hem (show 0 ≤ 2*Y*b by positivity)
    have l := mul_le_mul_of_nonneg_right hem (show 0 ≤ T by omega)
    have w : 8*b^2 ≤ T := by
      apply le_of_mul_le_mul_left _ (show 0 < Y^2 by positivity)
      linarith only [k,l, mul_lt_mul_of_pos_right hty (show 0 < T by omega)]
    linarith only [w, sq_nonneg g]

/-- An integer version of the two endpoint estimates. -/
private theorem endpoints :
    (4*|B|-1)*T + 8*m*g^3 < (16*Y+52)*g^2 := by
  have eq : B*T = (2*m*T-2*Y^2+1)*g^2 - 2*b^2 := by
    rw [h.err]
    linear_combination -h.prod - g^2 * h.pellEq
  have gl := mul_lt_mul_of_pos_right h.lo (sq_pos_of_pos h.gp)
  have gu := mul_lt_mul_of_pos_right h.hi (sq_pos_of_pos h.gp)
  rcases le_total 0 B with e | e
  · rw [abs_of_nonneg e]
    linarith only [eq, gu, sq_nonneg b, sq_nonneg g, h.tp, h.gp]
  · rw [abs_of_nonpos e]
    linarith only [eq, gl, h.b_bound, sq_nonneg g]

private theorem sizes :
    |B| < 3*g ∧ |B| * T < 6*Y*g^2 ∧ T < 6*Y*g^2 := by
  have hg := h.gp
  have hy := h.large
  have hm := h.mp
  have ht : 0 < T := lt_trans hg h.tp
  have hn : 1 ≤ |B| := by have := abs_pos.mpr h.nz; omega
  have k : (4*|B|-1)*T + 8*m*g^3 < 17*Y*g^2 := by
    linarith only [h.endpoints, mul_nonneg (show 0 ≤ Y-52 by omega) (sq_nonneg g)]
  have e := mul_le_mul_of_nonneg_right hn ht.le
  have q : 0 ≤ m*g^3 := by positivity
  refine ⟨?_, by linarith only [k,e,q,show 0 ≤ Y*g^2 by positivity], by linarith only [k,e,q,show 0 ≤ Y*g^2 by positivity]⟩
  by_contra! he
  have u : 7*Y^2 < 8*m*T := by
    nlinarith only [h.lo, mul_nonneg (show 0 ≤ Y-16 by omega) (show 0 ≤ Y by omega),
      (show 0 ≤ m*g by positivity)]
  have w : 11*g*T + 8*m*g^3 < 17*Y*g^2 := by
    linarith only [k, mul_nonneg (show 0 ≤ 4*|B|-1-11*g by omega) ht.le]
  have v : 0 ≤ g*((22*T-17*Y*g)^2 + 19*(Y*g)^2) := by positivity
  linarith only [v, mul_lt_mul_of_pos_right u (show 0 < g^3 by positivity),
    mul_lt_mul_of_pos_right w ht]

/-- The equality case b = g hits an endpoint. -/
private theorem unequal : b ≠ g := by
  intro e
  have hg := h.gp
  have ht := h.tp
  have ha : a = g ∨ a = -g := by
    have : (a-g)*(a+g) = 0 := by nlinarith only [h.normEq, congrArg (· ^ 2) e]
    rcases mul_eq_zero.mp this with w|w <;> omega
  have dvd : g ∣ B := by
    rw [h.err,h.traceF,e]
    rcases ha with w|w
    · exact ⟨2*m*g-X-2*Y, by rw [w]; ring⟩
    · exact ⟨2*m*g+X-2*Y, by rw [w]; ring⟩
  have he : T*F = (2*Y^2+1)*g^2 := by
    rw [h.prod,e]
    linear_combination g^2 * h.pellEq
  have hf : T+F = 4*Y*g := by rw [h.traceF,h.traceT,e]; ring
  have eq : B*T = (2*m*T-2*Y^2-1)*g^2 := by
    rw [h.err]
    linear_combination -he
  rcases lt_or_gt_of_ne h.nz with hn|hp
  · have k := Int.le_of_dvd (neg_pos.mpr hn) (dvd_neg.mpr dvd)
    linarith only [eq, mul_lt_mul_of_pos_right h.lo (sq_pos_of_pos hg),
      mul_le_mul_of_nonneg_right k (show 0 ≤ T-g by omega),
      congrArg (· * g) hf, congrArg (· * g) h.err]
  · have k := Int.le_of_dvd hp dvd
    linarith only [eq, mul_lt_mul_of_pos_right h.hi (sq_pos_of_pos hg),
      mul_le_mul_of_nonneg_right k (show 0 ≤ T+g by omega),
      congrArg (· * g) hf, congrArg (· * g) h.err]

private theorem positive_side (ha : 0 ≤ a) :
    3*g < 7*a + 10*b ∧ 7*a + 10*b < 21*g := by
  have hg := h.gp
  have hy := h.large
  have hb := h.bp
  have ht : 0 < T := lt_trans hg h.tp
  have ⟨hx,_,hs,_⟩ := h.scales
  have e : g < 2*b := by
    by_contra! k
    nlinarith only [h.normEq, sq_nonneg a, sq_pos_of_pos hb,
      mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ g+2*b by omega)]
  refine ⟨by omega, ?_⟩
  have upper : 2*b^2 < 10*g^2 := by
    have ka : a < 3*g := by
      apply lt_of_mul_lt_mul_left _ ht.le
      linarith only [h.aux,mul_lt_mul_of_pos_right h.scales.2.1 (sq_pos_of_pos hg),
        mul_lt_mul_of_pos_right hs hg]
    nlinarith only [h.normEq, mul_pos (show 0 < 3*g+a by omega)
      (show 0 < 3*g-a by omega), sq_pos_of_pos hg]
  have c : Y*(7*a+10*b) ≤ 5*F := by
    linarith only [h.traceF, mul_le_mul_of_nonneg_right hx ha]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ T*Y by positivity)
  have d : 100 ≤ Y^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right c ht.le, h.prod, upper,
    show X^2*g^2 + g^2 = 2*Y^2*g^2 by linear_combination g^2 * h.pellEq,
    mul_lt_mul_of_pos_right hs (show 0 < Y*g by positivity),
    mul_le_mul_of_nonneg_right d (sq_nonneg g), sq_nonneg g]

private theorem negative_side (ha : a < 0) (hg : 7 ≤ g) :
    0 < 7*a+10*b+B ∧ 7*a+10*b+B < 2*g^2 := by
  have hy := h.large
  have hb := h.bp
  have ht : 0 < T := lt_trans h.gp h.tp
  have ⟨k, l, r⟩ := h.sizes
  have hB := le_abs_self B
  have he : (10*b-7*a)*(7*a+10*b) = 2*b^2+49*g^2 := by
    linear_combination -49*h.normEq
  have hp : 0 < 7*a+10*b := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 10*b-7*a by omega)
    rw [he]
    positivity
  have q : Y*(10*b-7*a) ≤ 5*T := by
    linarith only [h.traceT, mul_le_mul_of_nonpos_right h.scales.1 ha.le]
  constructor
  · apply pos_of_mul_pos_left _ ht.le
    linarith only [mul_le_mul_of_nonneg_right q hp.le,
      congrArg (Y * ·) he, mul_le_mul_of_nonneg_right (neg_le_abs B) ht.le,
      l, show 0 ≤ Y*b^2 by positivity, show 0 ≤ Y*g^2 by positivity]
  by_cases w : b ≤ g
  · nlinarith only [ha,w,show B < 3*g by omega,
      mul_nonneg (show 0 ≤ g-7 by omega) (show 0 ≤ g by omega),hg]
  have d : b < 3*g^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*Y by omega)
    linarith only [r,h.traceT,mul_neg_of_pos_of_neg h.xpos ha]
  have z : 5*(7*a+10*b) ≤ b+25*g := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*b by omega)
    linarith only [he, mul_nonpos_of_nonpos_of_nonneg ha.le hp.le,
      mul_nonneg (show 0 ≤ b-g by omega) (show 0 ≤ g by omega), sq_nonneg g]
  nlinarith only [z,d,show B < 3*g by omega,
    mul_nonneg (show 0 ≤ g-7 by omega) (show 0 ≤ g by omega),hg]
omit h in
private theorem no_sq (x k : ℤ) (hk : 0 ≤ k) (l : k^2 < x^2) (r : x^2 < (k+1)^2) : False := by
  by_cases e : -k ≤ x ∧ x ≤ k
  · nlinarith only [l,mul_nonneg (by omega : 0 ≤ k+x) (by omega : 0 ≤ k-x)]
  have : x ≤ -k-1 ∨ k+1 ≤ x := by omega
  rcases this with p|p
  · nlinarith only [r,mul_nonneg (by omega : 0 ≤ -x-k-1) (by omega : 0 ≤ -x+k+1)]
  · nlinarith only [r,mul_nonneg (by omega : 0 ≤ x-k-1) (by omega : 0 ≤ x+k+1)]


omit h in
private theorem between (x k : ℤ) : 0 ≤ (x-k)*(x-k-1) := by
  by_cases e : x ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem small_positive (ha : 0 ≤ a) (hc : g = 1 ∨ g = 7 ∨ g = 9) :
    g = 7 ∧ a = 1 ∧ b = 5 := by
  have hg := h.gp
  have hb := h.bp
  have hd := h.unequal
  have lim := (h.positive_side ha).2
  have en := h.normEq
  have l : 7*g < 10*b := by
    by_contra! w
    nlinarith only [mul_nonneg (show 0 ≤ 7*g-10*b by omega) (show 0 ≤ 7*g+10*b by omega),
      sq_pos_of_pos hg, sq_nonneg a, en]
  have r : 4*b < 5*g := by
    by_contra! w
    have c : 5*a < 7*g := by omega
    nlinarith only [en, sq_pos_of_pos hg,
      mul_nonneg (show 0 ≤ 4*b-5*g by omega) (show 0 ≤ 4*b+5*g by omega),
      mul_nonneg (show 0 ≤ 7*g-5*a by omega) (show 0 ≤ 7*g+5*a by omega)]
  rcases hc with e|e|e
  · omega
  · have : b = 5 ∨ b = 6 ∨ b = 8 := by omega
    subst g
    rcases this with e|e|e <;> subst b
    · have : a = 1 := by nlinarith only [en,ha,between a 1, show 0 ≤ a*a by positivity]
      exact ⟨rfl,this,rfl⟩
    · exfalso; apply no_sq a 4 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 8 <;> norm_num <;> linarith only [en]
  · have : b = 7 ∨ b = 8 ∨ b = 10 ∨ b = 11 := by omega
    subst g
    rcases this with e|e|e|e <;> subst b
    · exfalso; apply no_sq a 4 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 6 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 10 <;> norm_num <;> linarith only [en]
    · exfalso; apply no_sq a 12 <;> norm_num <;> linarith only [en]

private theorem obstruction (hc : g = 1 ∨ g = 7 ∨ g = 9 ∨ 12 ≤ g) :
    0 < 7*a+10*b+B ∧ 7*a+10*b+B < 2*g^2 := by
  have k := h.sizes.1; have hB := le_abs_self B; have hN := neg_le_abs B
  rcases le_or_gt 0 a with ha|ha
  · have ⟨p,q⟩ := h.positive_side ha
    by_cases w : 12 ≤ g
    · exact ⟨by omega, by nlinarith only [q, show B < 3*g by omega, mul_nonneg (by omega : 0 ≤ g-12) h.gp.le]⟩
    have ⟨e,u,v⟩ := h.small_positive ha (by omega)
    subst g a b
    constructor <;> norm_num <;> omega
  · by_cases w : 7 ≤ g
    · exact h.negative_side ha w
    have e : g = 1 := by omega
    have t := h.sizes.2.2
    have hy := h.large
    have l : 2*Y*b < T := by
      linarith only [h.traceT, mul_neg_of_pos_of_neg h.xpos ha]
    have c : b < 3 := by
      apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ 2*Y)
      rw [e] at t
      linarith only [t,l]
    have hb := h.bp
    have hd := h.unequal
    have f : b = 2 := by omega
    have en := h.normEq
    rw [e,f] at en
    exfalso; apply no_sq a 2 <;> norm_num <;> linarith only [en]

end Bounds

private theorem odd_gap {u : ℤ} (v : ℤ) (ho : u % 2 = 1) :
    u^2 % 8 = 1 ∧ (gap u v = 1 ∨ gap u v = 7 ∨ gap u v = 9 ∨ 12 ≤ gap u v) := by
  have e : u^2 % 8 = 1 := by
    rw [pow_two,Int.mul_emod]
    have : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  have f : v^2 % 4 = 0 ∨ v^2 % 4 = 1 := by
    rw [pow_two, Int.mul_emod]
    have : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  refine ⟨e,?_⟩
  unfold gap
  rcases le_total 0 (u^2-2*v^2) with l|l
  · rw [abs_of_nonneg l]; omega
  · rw [abs_of_nonpos l]; omega

private theorem multiplier {n m u v : ℤ} (hn : 0 ≤ n) (w : Witness n m u v) : 3 ≤ m := by
  obtain ⟨mp, up, vp, l, r, p, q⟩ := w
  have h (z : ℤ) (hz : 0 < z) (a : n^2 < z^2) (b : z^2 < (n+1)^2) : False := by
    by_cases h : z ≤ n
    · nlinarith only [a,mul_nonneg (show 0 ≤ n-z by omega) (show 0 ≤ n+z by omega)]
    · nlinarith only [b,mul_nonneg (show 0 ≤ z-n-1 by omega) (show 0 ≤ z+n+1 by omega)]
  by_contra! he
  have : m = 1 ∨ m = 2 := by omega
  rcases this with e|e <;> subst m
  · exact h v vp (by linarith) (by linarith)
  · exact h u up (by linarith) (by linarith)

private theorem make_bounds {X Y n m u v : ℤ}
    (hn : Y = 2*n+1) (hy : 200 ≤ Y) (hx : 0 < X) (pellEq : X^2 + 1 = 2*Y^2)
    (ho : u % 2 = 1) (w : Witness n m u v) :
    ∃ T a b F B, Bounds X Y m (gap u v) T a b F B := by
  let T := u^2+2*v^2
  let g := gap u v
  let a := X*T-4*Y*u*v
  let b := Y*T-2*X*u*v
  let F := X*a+2*Y*b
  have hmult := multiplier (by omega) w
  obtain ⟨hm,hu,hv,l,r,p,q⟩ := w
  have ⟨eu,hg⟩ := odd_gap v ho
  have gp : 0 < g := by unfold g; omega
  have g2 : g^2 = T^2 - 8*u^2*v^2 := by
    unfold g gap T
    rw [sq_abs]
    ring
  have tu : 0 < T := by unfold T; positivity
  have t : g < T ∧ (Y-1)^2 < m*(T-g) ∧ m*(T+g) < (Y+1)^2 := by
    unfold g gap T
    rw [hn]
    rcases le_total 0 (u^2-2*v^2) with e|e
    · rw [abs_of_nonneg e]
      exact ⟨by nlinarith only [sq_pos_of_pos hv],by linarith only [p],by linarith only [r]⟩
    · rw [abs_of_nonpos e]
      exact ⟨by nlinarith only [sq_pos_of_pos hu],by linarith only [l],by linarith only [q]⟩
  have bp : 0 < b := by
    apply pos_of_mul_pos_left _ (show 0 ≤ Y*T+2*X*u*v by positivity)
    have eq : b*(Y*T+2*X*u*v) = Y^2*g^2 + 4*u^2*v^2 := by
      unfold b
      linear_combination -Y^2 * g2 - 4*u^2*v^2 * pellEq
    rw [eq]
    positivity
  have ne : a^2+g^2 = 2*b^2 := by
    unfold a b
    linear_combination g2 + (T^2-8*u^2*v^2) * pellEq
  refine ⟨T,a,b,F,2*m*g^2-F, hy,hx,pellEq,gp,hmult,t.1,bp,ne,?_,rfl,?_,?_,rfl,?_,t.2.1,t.2.2⟩
  · unfold a b
    linear_combination T * pellEq
  · unfold F a b
    linear_combination -X^2 * g2
  · have eq : T*a = X*g^2 - 4*u*v*b := by
      unfold a b
      linear_combination -X * g2
    linarith only [eq, show 0 ≤ 4*u*v*b by positivity]
  · have e : F = 2*(Y^2*T - 2*X*Y*u*v + Y*b) - T := by
      unfold F a
      linear_combination T * pellEq
    rw [e,show 2*m*g^2 = 2*(m*g^2) by ring]
    unfold T
    omega

/-- The congruence criterion excluding odd first coordinates. -/
private theorem exclude_odd {X Y n m u v : ℤ}
    (hn : Y = 2*n+1) (hy : 200 ≤ Y) (hx : 0 < X) (pellEq : X^2 + 1 = 2*Y^2)
    (ho : u % 2 = 1) (w : Witness n m u v)
    (cx : X ≡ 7 [ZMOD 2*(gap u v)^2]) (cy : Y ≡ 5 [ZMOD 2*(gap u v)^2]) : False := by
  obtain ⟨T,a,b,F,B,h⟩ := make_bounds hn hy hx pellEq ho w
  have ⟨p,q⟩ := h.obstruction (odd_gap v ho).2
  have d : 2*(gap u v)^2 ∣ 7*a+10*b+B := by
    have z := ((cx.mul_right a).add (cy.mul_right (2*b))).dvd
    obtain ⟨k,hk⟩ := z
    refine ⟨k+m,?_⟩
    rw [h.err,h.traceF]
    linear_combination hk
  exact (not_lt_of_ge (Int.le_of_dvd p d)) q

/-- Removing a factor of two interchanges the roles of the two squares. -/
private theorem exclude_all {X Y n : ℤ}
    (hn : Y = 2*n+1) (hy : 200 ≤ Y) (hx : 0 < X) (pellEq : X^2 + 1 = 2*Y^2)
    (G : ℤ) (cong : ∀ g : ℤ, 0 < g → g ≤ G →
      X ≡ 7 [ZMOD 2*g^2] ∧ Y ≡ 5 [ZMOD 2*g^2])
    (m u v : ℤ) (w : Witness n m u v) (lim : gap u v ≤ G) : False := by
  suffices f : ∀ k : ℕ, ∀ M U V : ℤ, U+V ≤ k → Witness n M U V → gap U V ≤ G → False by
    exact f (u+v).toNat m u v (by omega) w lim
  intro k
  induction k with
  | zero =>
    intro M U V h hw _
    have := hw.2.1
    have := hw.2.2.1
    omega
  | succ k ih =>
    intro M U V h hw bound
    by_cases ho : U % 2 = 1
    · have hg := (odd_gap V ho).2
      have e := cong (gap U V) (by omega) bound
      exact exclude_odd hn hy hx pellEq ho hw e.1 e.2
    have he : U = 2*(U/2) := by omega
    obtain ⟨hm,hu,hv,l,r,p,q⟩ := hw
    let z := U/2
    have hz : U = 2*z := he
    apply ih (2*M) V z (by omega)
    · rw [hz] at l r
      exact ⟨by omega,hv,by omega,by linarith only [p],by linarith only [q],
        by linarith only [l],by linarith only [r]⟩
    · have eq : gap U V = 2*gap V z := by
        unfold gap
        rw [hz,show (2*z)^2-2*V^2 = -(2*(V^2-2*z^2)) by ring, abs_neg, abs_mul,
          abs_of_pos (show (0 : ℤ) < 2 by decide)]
      have g0 : 0 ≤ gap V z := abs_nonneg _
      omega

/-- For each bound there is an infinite arithmetic progression of critical
indices, all past the exceptional cases, on which every witness exceeds it. -/
theorem unbounded_gaps (G : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ t : ℕ,
      let N := 1 + P * (200+t)
      14 < s N ∧ ∀ m u v : ℤ, Witness (s N) m u v → (G : ℤ) < gap u v := by
  let D := 2 * G.factorial^2
  have pos : 0 < D := by unfold D; have := G.factorial_pos; positivity
  obtain ⟨P,hp,pr⟩ := returns D pos
  refine ⟨P,hp,?_⟩
  intro t
  let N := 1 + P * (200+t)
  change 14 < s N ∧ ∀ m u v : ℤ, Witness (s N) m u v → (G : ℤ) < gap u v
  obtain ⟨hx,hy,_,he⟩ := pell_facts N
  have hn : 200 ≤ N := by unfold N; nlinarith
  have large : 200 ≤ (pell N).2 := by omega
  have hn' := critical_parameter N
  refine ⟨by omega,?_⟩
  intro m u v hw
  by_contra! l
  refine exclude_all hn' large hx he G ?_ m u v hw l
  intro g hg gl
  have gd : g ∣ (G.factorial : ℤ) := by
    have d := Nat.dvd_factorial (show 0 < g.toNat by omega) (show g.toNat ≤ G by omega)
    have e := Int.natCast_dvd_natCast.mpr d
    rwa [Int.toNat_of_nonneg hg.le] at e
  have d : 2*g^2 ∣ (D : ℤ) := by
    unfold D
    push_cast
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd gd 2)
  have cs : Same (D : ℤ) N 1 := by
    have pw := step_same (pr (200+t))
    rw [show 0 + P*(200+t)+1 = N by unfold N; omega] at pw
    exact pw
  exact ⟨cs.1.of_dvd d, cs.2.of_dvd d⟩


/-- Simultaneous multiplicity and large minimum gap, including existence. -/
theorem many_and_large (G r : ℕ) :
    ∃ L P : ℕ, 0 < P ∧ ∀ t : ℕ,
      14 < s (L+P*t) ∧ Many (L+P*t) (r+1) ∧
        ∀ m u v : ℤ, Witness (s (L+P*t)) m u v → (G:ℤ) < gap u v := by
  obtain ⟨D,hd,obs⟩ := unbounded_gaps G
  obtain ⟨a,b,hb,k⟩ := many_on_progressions (1+D*200) D (r+1) hd
  refine ⟨1+D*(200+a),D*b,by positivity,fun t => ?_⟩
  have w := k t
  rw [show 1+D*200+D*(a+b*t) = 1+D*(200+(a+b*t)) by ring] at w
  rw [show 1+D*(200+a)+D*b*t = 1+D*(200+(a+b*t)) by ring]
  exact ⟨(obs (a+b*t)).1,w,(obs (a+b*t)).2⟩


end PellMultiplicity

open PellMultiplicity

theorem solution (G r : ℕ) :
    ∃ L P : ℕ, 0 < P ∧ ∀ t : ℕ,
      14 < s (L+P*t) ∧ Many (L+P*t) (r+1) ∧
        ∀ m u v : ℤ, Witness (s (L+P*t)) m u v → (G:ℤ) < gap u v := PellMultiplicity.many_and_large G r
