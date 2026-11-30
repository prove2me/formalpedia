-- Prove2me | solution 1 for SharpFiniteTailSelectionTV
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:41:55.654257+00:00
-- url     : https://prove2.me/submissions/22e9b20c-9e1c-4fd9-a535-f10fd391a5c4

import Definitions.hex_9a.hex_cd.Def_B66S0305

open scoped BigOperators
noncomputable section

namespace IntegerTail

variable {t L : ℕ} (tp : 0<t) (Lp : 0<L)

private theorem display {u : ℤ} : u∈allowed t L ↔ -(t:ℤ)≤u ∧ u≤(L:ℤ) := Finset.mem_Icc

include tp Lp in
private theorem endpoints_valid (c : Cell t L) :
    let u := (endpoints c).1
    let v := (endpoints c).2
    u∈allowed t L ∧ v∈allowed t L ∧ u≠0 ∧ v≠0 ∧ u<v := by
  cases c with
  | middle => simp only [endpoints,display]; omega
  | left j => simp only [endpoints,display]; have h := j.isLt; omega
  | right j => simp only [endpoints,display]; have h := j.isLt; omega

private theorem zeroOK : (0:ℤ)∈allowed t L := display.mpr (by omega)

private theorem sum_on_three {u v : ℤ} (hu : u∈allowed t L) (hv : v∈allowed t L)
    (u0 : u≠0) (v0 : v≠0) (uv : u≠v) (f : Weights)
    (hz : ∀ j,j≠u → j≠v → j≠0 → f j=0) :
    (∑ j∈allowed t L,f j)=f u+f v+f 0 := by
  let s : Finset ℤ := {0,v,u}
  have hs : s⊆allowed t L := by
    intro j hj
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with h | h | h <;> subst j
    · exact zeroOK
    · exact hv
    · exact hu
  rw [← Finset.sum_subset hs (fun j _ hj => ?_)]
  · simp [s,u0,v0,uv,Ne.symm,add_comm]
  · apply hz j <;> intro e <;> subst j <;> exact hj (by simp [s])

private theorem triple_sum {u v : ℤ} (hu : u∈allowed t L) (hv : v∈allowed t L)
    (u0 : u≠0) (v0 : v≠0) (uv : u≠v) (a b : ℝ) (f : Weights) :
    (∑ j∈allowed t L,mass3 u v a b j*f j)=a*f u+b*f v+(1-a-b)*f 0 := by
  calc
    _ = mass3 u v a b u*f u+mass3 u v a b v*f v+mass3 u v a b 0*f 0 :=
      sum_on_three hu hv u0 v0 uv _ (by intro j ju jv j0; simp [mass3,ju,jv,j0])
    _ = _ := by simp [mass3,uv.symm,u0.symm,v0.symm]

private theorem coeffs_moments {u v : ℤ} (u0 : u≠0) (v0 : v≠0) (uv : u≠v) (z : Moment) :
    first u v z*(u:ℝ)+second u v z*(v:ℝ)=z.1 ∧
    first u v z*(u:ℝ)^2+second u v z*(v:ℝ)^2=z.2 := by
  have A : (u:ℝ)≠0 := by exact_mod_cast u0
  have B : (v:ℝ)≠0 := by exact_mod_cast v0
  have C : (v:ℝ)-(u:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast uv.symm)
  constructor <;> unfold first second <;> field_simp [A,B,C] <;> ring

include tp Lp in
private def toLaw (c : Cell t L) (z : Moment) (h : inCell c z) : Law t L where
  mass := result c z
  nonneg j := by
    let u := (endpoints c).1
    let v := (endpoints c).2
    change 0≤mass3 u v (first u v z) (second u v z) j
    by_cases hu : j=u
    · rw [mass3,if_pos hu]
      exact h.1
    by_cases hv : j=v
    · rw [mass3,if_neg hu,if_pos hv]
      exact h.2.1
    by_cases h0 : j=0
    · have rest : 0≤1-first u v z-second u v z := by linarith [h.2.2]
      rw [mass3,if_neg hu,if_neg hv,if_pos h0]
      exact rest
    simp [mass3,hu,hv,h0]
  outside j hj := by
    obtain ⟨hu,hv,_,_,_⟩ := endpoints_valid tp Lp c
    have u : j≠(endpoints c).1 := fun h => hj (h.symm ▸ hu)
    have v : j≠(endpoints c).2 := fun h => hj (h.symm ▸ hv)
    have z0 : j≠0 := fun h => hj (h.symm ▸ zeroOK)
    simp [result,mass3,u,v,z0]
  total := by
    obtain ⟨hu,hv,u0,v0,uv⟩ := endpoints_valid tp Lp c
    have H := triple_sum hu hv u0 v0 uv.ne (first (endpoints c).1 (endpoints c).2 z)
      (second (endpoints c).1 (endpoints c).2 z) (fun _ => 1)
    simp only [mul_one] at H
    exact H.trans (by ring)

private theorem toLaw_moment (c : Cell t L) (z : Moment) (h : inCell c z) :
    moment t L (toLaw tp Lp c z h).mass=z := by
  let u := (endpoints c).1
  let v := (endpoints c).2
  obtain ⟨hu,hv,u0,v0,uv⟩ := endpoints_valid tp Lp c
  have Q := coeffs_moments u0 v0 uv.ne z
  apply Prod.ext
  · change (∑ j∈allowed t L,mass3 u v (first u v z) (second u v z) j*(j:ℝ))=z.1
    rw [triple_sum hu hv u0 v0 uv.ne]
    simpa using Q.1
  · change (∑ j∈allowed t L,mass3 u v (first u v z) (second u v z) j*(j:ℝ)^2)=z.2
    rw [triple_sum hu hv u0 v0 uv.ne]
    simpa using Q.2

private def quadratic (a b c : ℝ) (j : ℤ) := a+b*(j:ℝ)+c*(j:ℝ)^2

private theorem average (p : Law t L) {z : Moment} (hz : moment t L p.mass=z) (a b c : ℝ) :
    (∑ j∈allowed t L,p.mass j*quadratic a b c j)=a+b*z.1+c*z.2 := by
  rw [← hz]
  calc
    _ = ∑ j∈allowed t L,(a*p.mass j+b*(p.mass j*(j:ℝ))+c*(p.mass j*(j:ℝ)^2)) :=
      Finset.sum_congr rfl (fun _ _ => by unfold quadratic; ring)
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,p.total,mul_one,moment]

private theorem average_nonneg {z : Moment} (H : feasible t L z) (a b c : ℝ)
    (P : ∀ j∈allowed t L,0≤quadratic a b c j) : 0≤a+b*z.1+c*z.2 := by
  obtain ⟨p,hp⟩ := H
  rw [← average p hp]
  exact Finset.sum_nonneg fun j hj => mul_nonneg (p.nonneg j) (P j hj)

private theorem integer_adjacent (i : ℤ) : 0≤(i:ℝ)*((i:ℝ)-1) := by
  rcases le_or_gt i 0 with h | h
  · have H : (i:ℝ)≤0 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos H (by linarith)
  · have V : 1≤i := by omega
    exact mul_nonneg (by exact_mod_cast h.le) (sub_nonneg.mpr (by exact_mod_cast V))

private theorem second_lower {z : Moment} (H : feasible t L z) : -z.1≤z.2 ∧ z.1≤z.2 := by
  constructor
  · have Q := average_nonneg H 0 1 1 (fun j _ => by
      have K := integer_adjacent (-j)
      push_cast at K
      unfold quadratic
      nlinarith)
    linarith
  · have Q := average_nonneg H 0 (-1) 1 (fun j _ => by
      have K := integer_adjacent j
      unfold quadratic
      nlinarith)
    linarith

private theorem second_upper {z : Moment} (H : feasible t L z) :
    z.2 ≤ (t:ℝ)*L+((L:ℝ)-t)*z.1 := by
  have Q := average_nonneg H ((t:ℝ)*L) ((L:ℝ)-t) (-1) (fun j hj => by
    have h₁ : -(t:ℝ)≤(j:ℝ) := by exact_mod_cast (display.mp hj).1
    have h₂ : (j:ℝ)≤(L:ℝ) := by exact_mod_cast (display.mp hj).2
    have J := mul_nonneg (show 0≤(j:ℝ)+t by linarith) (sub_nonneg.mpr h₂)
    unfold quadratic
    nlinarith)
  linarith

private theorem right_weights (j : ℕ) (j0 : 0<j) (z : Moment) :
    first (j:ℤ) ((j:ℤ)+1) z=(((j:ℝ)+1)*z.1-z.2)/j ∧
    second (j:ℤ) ((j:ℤ)+1) z=(z.2-(j:ℝ)*z.1)/((j:ℝ)+1) ∧
    1-first (j:ℤ) ((j:ℤ)+1) z-second (j:ℤ) ((j:ℤ)+1) z=
      ((j:ℝ)*((j:ℝ)+1)-((2:ℝ)*j+1)*z.1+z.2)/((j:ℝ)*((j:ℝ)+1)) := by
  have A : 0<(j:ℝ) := by exact_mod_cast j0
  have B : 0<(j:ℝ)+1 := by positivity
  simp only [first,second,Int.cast_add,Int.cast_natCast,Int.cast_one,add_sub_cancel_left,mul_one]
  refine ⟨trivial,trivial,?_⟩
  field_simp [A.ne',B.ne']
  ring

private theorem left_weights (j : ℕ) (j0 : 0<j) (z : Moment) :
    first (-((j:ℤ)+1)) (-(j:ℤ)) z=(z.2+(j:ℝ)*z.1)/((j:ℝ)+1) ∧
    second (-((j:ℤ)+1)) (-(j:ℤ)) z=(-((j:ℝ)+1)*z.1-z.2)/j ∧
    1-first (-((j:ℤ)+1)) (-(j:ℤ)) z-second (-((j:ℤ)+1)) (-(j:ℤ)) z=
      ((j:ℝ)*((j:ℝ)+1)+((2:ℝ)*j+1)*z.1+z.2)/((j:ℝ)*((j:ℝ)+1)) := by
  have A : 0<(j:ℝ) := by exact_mod_cast j0
  have B : 0<(j:ℝ)+1 := by positivity
  have C : -(j:ℝ) - -((j:ℝ)+1)=1 := by ring
  simp only [first,second,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,C,mul_one]
  refine ⟨?_,?_,?_⟩ <;> field_simp [A.ne',B.ne'] <;> ring

include tp Lp in
private theorem middle_weights (z : Moment) :
    first (-(t:ℤ)) (L:ℤ) z=(z.2-(L:ℝ)*z.1)/((t:ℝ)*((t:ℝ)+L)) ∧
    second (-(t:ℤ)) (L:ℤ) z=(z.2+(t:ℝ)*z.1)/((L:ℝ)*((t:ℝ)+L)) ∧
    1-first (-(t:ℤ)) (L:ℤ) z-second (-(t:ℤ)) (L:ℤ) z=
      ((t:ℝ)*L+((L:ℝ)-t)*z.1-z.2)/((t:ℝ)*L) := by
  have A : 0<(t:ℝ) := by exact_mod_cast tp
  have B : 0<(L:ℝ) := by exact_mod_cast Lp
  have C : 0<(t:ℝ)+L := by positivity
  simp only [first,second,Int.cast_neg,Int.cast_natCast,sub_neg_eq_add]
  rw [add_comm (L:ℝ) (t:ℝ)]
  refine ⟨?_,?_,?_⟩ <;> field_simp [A.ne',B.ne',C.ne'] <;> ring

private theorem choose_index {A B : ℝ} {N : ℕ} (A0 : 0<A) (low : A≤B) (high : B<(N:ℝ)*A) :
    ∃ i : Fin (N-1), (((i.val+1:ℕ):ℝ)*A≤B) ∧ B≤(((i.val+1:ℕ):ℝ)+1)*A := by
  let j := ⌊B/A⌋₊
  have Q : 0≤B/A := div_nonneg (A0.le.trans low) A0.le
  have jl : 1≤j := Nat.le_floor (by norm_num; exact (le_div_iff₀ A0).mpr (by simpa using low))
  have jr : j<N := (Nat.floor_lt Q).mpr ((div_lt_iff₀ A0).mpr high)
  let i : Fin (N-1) := ⟨j-1,by omega⟩
  have E : i.val+1=j := by dsimp [i]; omega
  refine ⟨i,?_,?_⟩ <;> rw [E]
  · exact (le_div_iff₀ A0).mp (Nat.floor_le Q)
  · exact ((div_lt_iff₀ A0).mp (Nat.lt_floor_add_one _)).le

include tp Lp in
private theorem cover {z : Moment} (H : feasible t L z) : ∃ c : Cell t L, inCell c z := by
  have bl := second_lower H
  have up := second_upper H
  have T : 0<(t:ℝ) := by exact_mod_cast tp
  have K : 0<(L:ℝ) := by exact_mod_cast Lp
  by_cases hR : z.2<(L:ℝ)*z.1
  · have positive : 0<z.1 := by
      by_contra! hh
      linarith [bl.1,mul_nonpos_of_nonneg_of_nonpos K.le hh]
    obtain ⟨i,low,hi⟩ := choose_index positive bl.2 hR
    let j := i.val+1
    have jR : 0<(j:ℝ) := by positivity
    have E : endpoints (.right i : Cell t L)=((j:ℤ),(j:ℤ)+1) := by simp [endpoints,j]; push_cast; ring
    refine ⟨.right i,?_⟩
    have R := right_weights j (by omega) z
    unfold inCell
    rw [E]
    refine ⟨?_,?_,?_⟩
    · rw [R.1]; exact div_nonneg (sub_nonneg.mpr hi) jR.le
    · rw [R.2.1]; exact div_nonneg (sub_nonneg.mpr low) (by positivity)
    · have Q := average_nonneg H ((j:ℝ)*((j:ℝ)+1)) (-((2:ℝ)*j+1)) 1 (fun a _ => by
        have nonneg := integer_adjacent (a-(j:ℤ))
        push_cast at nonneg
        unfold quadratic
        nlinarith only [nonneg])
      have P : 0≤1-first (j:ℤ) ((j:ℤ)+1) z-second (j:ℤ) ((j:ℤ)+1) z := by
        rw [R.2.2]; exact div_nonneg (by linarith only [Q]) (by positivity)
      linarith
  · by_cases hL : z.2<(t:ℝ)*(-z.1)
    · have positive : 0< -z.1 := by
        by_contra! hh
        linarith [bl.2,mul_nonpos_of_nonneg_of_nonpos T.le hh]
      obtain ⟨i,low,hi⟩ := choose_index positive bl.1 hL
      let j := i.val+1
      have jR : 0<(j:ℝ) := by positivity
      have E : endpoints (.left i : Cell t L)=(-((j:ℤ)+1),-(j:ℤ)) := by simp [endpoints,j]; push_cast; ring
      refine ⟨.left i,?_⟩
      have R := left_weights j (by omega) z
      unfold inCell
      rw [E]
      refine ⟨?_,?_,?_⟩
      · rw [R.1]; exact div_nonneg (by linarith only [low]) (by positivity)
      · rw [R.2.1]; exact div_nonneg (by linarith only [hi]) jR.le
      · have Q := average_nonneg H ((j:ℝ)*((j:ℝ)+1)) ((2:ℝ)*j+1) 1 (fun a _ => by
          have nonneg := integer_adjacent (-a-(j:ℤ))
          push_cast at nonneg
          unfold quadratic
          nlinarith only [nonneg])
        have P : 0≤1-first (-((j:ℤ)+1)) (-(j:ℤ)) z-second (-((j:ℤ)+1)) (-(j:ℤ)) z := by
          rw [R.2.2]; exact div_nonneg (by linarith only [Q]) (by positivity)
        linarith
    · refine ⟨.middle,?_⟩
      change 0≤first (-(t:ℤ)) (L:ℤ) z ∧ 0≤second (-(t:ℤ)) (L:ℤ) z ∧
        first (-(t:ℤ)) (L:ℤ) z+second (-(t:ℤ)) (L:ℤ) z≤1
      have R := middle_weights tp Lp z
      refine ⟨?_,?_,?_⟩
      · rw [R.1]; exact div_nonneg (sub_nonneg.mpr (le_of_not_gt hR)) (by positivity)
      · rw [R.2.1]; exact div_nonneg (by linarith only [le_of_not_gt hL]) (by positivity)
      · have P : 0≤1-first (-(t:ℤ)) (L:ℤ) z-second (-(t:ℤ)) (L:ℤ) z := by
          rw [R.2.2]; exact div_nonneg (by linarith only [up]) (by positivity)
        linarith

private def indicator (j : ℤ) : ℝ := if 0≤j then 1 else 0
private def zeroIndicator (j : ℤ) : ℝ := if j=0 then 1 else 0

private def score (t L : ℕ) (f : ℤ→ℝ) (p : Weights) : ℝ :=
  ∑ j∈allowed t L,p j*f j

private def confined (p : Weights) (u v : ℤ) : Prop :=
  ∀ j,j≠u → j≠v → j≠0 → p j=0

private theorem result_confined (c : Cell t L) (z : Moment) :
    confined (result c z) (endpoints c).1 (endpoints c).2 := by
  intro j hu hv h0
  change mass3 (endpoints c).1 (endpoints c).2 _ _ j=0
  simp [mass3,hu,hv,h0]

private theorem law_unique_three {u v : ℤ} (hu : u∈allowed t L) (hv : v∈allowed t L)
    (u0 : u≠0) (v0 : v≠0) (uv : u≠v) (p q : Law t L)
    (Hp : confined p.mass u v) (Hq : confined q.mass u v)
    (eq : moment t L p.mass=moment t L q.mass) : p.mass=q.mass := by
  have calcMoment (p : Law t L) (hp : confined p.mass u v) :
      moment t L p.mass=(p.mass u*(u:ℝ)+p.mass v*(v:ℝ),p.mass u*(u:ℝ)^2+p.mass v*(v:ℝ)^2) := by
    unfold moment
    apply Prod.ext
    · change (∑ j∈allowed t L,p.mass j*(j:ℝ))=_
      rw [sum_on_three hu hv u0 v0 uv _ (by intro i a b c; rw [hp i a b c,zero_mul])]
      simp
    · change (∑ j∈allowed t L,p.mass j*(j:ℝ)^2)=_
      rw [sum_on_three hu hv u0 v0 uv _ (by intro i a b c; rw [hp i a b c,zero_mul])]
      simp
  rw [calcMoment p Hp,calcMoment q Hq,Prod.mk.injEq] at eq
  have A : (u:ℝ)≠0 := by exact_mod_cast u0
  have B : (v:ℝ)≠0 := by exact_mod_cast v0
  have C : (v:ℝ)-(u:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast uv.symm)
  have E₁ : (p.mass u-q.mass u)*((u:ℝ)*((v:ℝ)-(u:ℝ)))=0 := by
    linear_combination (v:ℝ)*eq.1-eq.2
  have E₂ : (p.mass v-q.mass v)*((v:ℝ)*((v:ℝ)-(u:ℝ)))=0 := by
    linear_combination eq.2-(u:ℝ)*eq.1
  have pu := sub_eq_zero.mp ((mul_eq_zero.mp E₁).resolve_right (mul_ne_zero A C))
  have pv := sub_eq_zero.mp ((mul_eq_zero.mp E₂).resolve_right (mul_ne_zero B C))
  have P := (sum_on_three hu hv u0 v0 uv p.mass Hp).symm.trans p.total
  have Q := (sum_on_three hu hv u0 v0 uv q.mass Hq).symm.trans q.total
  have U : p.mass 0=q.mass 0 := by linarith
  funext j
  by_cases e : j=u
  · simpa [e] using pu
  by_cases f : j=v
  · simpa [f] using pv
  by_cases g : j=0
  · simpa [g] using U
  rw [Hp j e f g,Hq j e f g]

private theorem score_certificate (p q : Law t L) {z : Moment}
    (hp : moment t L p.mass=z) (hq : moment t L q.mass=z) (f : ℤ→ℝ) (a b c : ℝ)
    (tight : ∀ j∈allowed t L,0<p.mass j → f j=quadratic a b c j)
    (major : ∀ j∈allowed t L,0<q.mass j → f j≤quadratic a b c j) :
    score t L f q.mass≤score t L f p.mass ∧
      (score t L f q.mass=score t L f p.mass → ∀ j∈allowed t L,0<q.mass j → f j=quadratic a b c j) := by
  have E : score t L f p.mass=a+b*z.1+c*z.2 := by
    rw [← average p hp]
    exact Finset.sum_congr rfl (fun j hj => by
      by_cases m : 0<p.mass j
      · rw [tight j hj m]
      · have eq := le_antisymm (le_of_not_gt m) (p.nonneg j)
        simp [eq])
  let gap (j : ℤ) := q.mass j*(quadratic a b c j-f j)
  have G : ∀ j∈allowed t L,0≤gap j := by
    intro j hj
    by_cases m : 0<q.mass j
    · exact mul_nonneg m.le (sub_nonneg.mpr (major j hj m))
    · have eq := le_antisymm (le_of_not_gt m) (q.nonneg j)
      simp [gap,eq]
  have sumG : (∑ j∈allowed t L,gap j)=score t L f p.mass-score t L f q.mass := by
    simp only [gap,mul_sub,Finset.sum_sub_distrib,average q hq,← E,score]
  constructor
  · have H := Finset.sum_nonneg G
    rw [sumG] at H
    exact sub_nonneg.mp H
  · intro ee j hj m
    apply le_antisymm (major j hj m)
    by_contra H
    have gap_pos : 0<gap j := mul_pos m (sub_pos.mpr (lt_of_not_ge H))
    have le := Finset.single_le_sum (f:=gap) G hj
    rw [sumG,ee,sub_self] at le
    linarith

private theorem integral_factor (j : ℤ) :
    0≤(j:ℝ)*((j:ℝ)-1) ∧ ((j:ℝ)*((j:ℝ)-1)=0 ↔ j=0 ∨ j=1) := by
  refine ⟨integer_adjacent j,?_⟩
  rw [mul_eq_zero,sub_eq_zero]
  norm_cast

private theorem left_certificate (j : ℕ) (jp : 0<j) (i : ℤ) :
    let B : ℝ := (j:ℝ)*((j:ℝ)+1)
    let Q := quadratic 1 (((2:ℝ)*j+1)/B) (1/B) i
    indicator i≤Q ∧ (indicator i=Q ↔ i= -((j:ℤ)+1) ∨ i= -(j:ℤ) ∨ i=0) := by
  let B : ℝ := (j:ℝ)*((j:ℝ)+1)
  have J : 0<(j:ℝ) := by exact_mod_cast jp
  have Bp : 0<B := by unfold B; positivity
  change indicator i≤quadratic 1 _ _ i ∧ (indicator i=quadratic 1 _ _ i ↔ _)
  rcases le_or_gt (0:ℤ) i with hi | hi
  · rw [indicator,if_pos hi]
    have H : 0≤(i:ℝ) := by exact_mod_cast hi
    have R : 0<(i:ℝ)+((2:ℝ)*j+1) := by positivity
    have E : quadratic 1 (((2:ℝ)*j+1)/B) (1/B) i =
        1+(i:ℝ)*((i:ℝ)+((2:ℝ)*j+1))/B := by unfold quadratic; ring
    rw [E]
    refine ⟨by linarith [div_nonneg (mul_nonneg H R.le) Bp.le],?_⟩
    constructor
    · intro eq
      right; right
      have Y : (i:ℝ)*((i:ℝ)+((2:ℝ)*j+1))/B=0 := by linarith
      have Z := (mul_eq_zero.mp ((div_eq_zero_iff.mp Y).resolve_right Bp.ne')).resolve_right R.ne'
      exact_mod_cast Z
    · rintro (h | h | h)
      · omega
      · omega
      · subst i; simp
  · rw [indicator,if_neg (not_le.mpr hi)]
    have fact : quadratic 1 (((2:ℝ)*j+1)/B) (1/B) i=
        ((i:ℝ)+j+1)*((i:ℝ)+j)/B := by
      unfold quadratic; field_simp [Bp.ne']; dsimp [B]; ring
    rw [fact]
    have G := integral_factor (i+(j:ℤ)+1)
    push_cast at G
    have e : (i:ℝ)+(j:ℝ)+1-1=(i:ℝ)+(j:ℝ) := by ring
    simp only [e] at G
    refine ⟨div_nonneg G.1 Bp.le,?_⟩
    rw [eq_comm (a:=0),div_eq_zero_iff]
    simp only [Bp.ne',or_false,G.2]
    omega

include tp Lp in
private theorem middle_certificate (i : ℤ) (hi : i∈allowed t L) :
    let B : ℝ := (t:ℝ)*((t:ℝ)+L)
    let Q := quadratic 1 ((L:ℝ)/B) (-1/B) i
    indicator i≤Q ∧ (indicator i=Q ↔ i= -(t:ℤ) ∨ i=(L:ℤ) ∨ i=0) := by
  let B : ℝ := (t:ℝ)*((t:ℝ)+L)
  have T : 0<(t:ℝ) := by exact_mod_cast tp
  have Z : 0<(L:ℝ) := by exact_mod_cast Lp
  have Bp : 0<B := by unfold B; positivity
  have hl : -(t:ℝ)≤(i:ℝ) := by exact_mod_cast (display.mp hi).1
  have hu : (i:ℝ)≤(L:ℝ) := by exact_mod_cast (display.mp hi).2
  change indicator i≤quadratic 1 _ _ i ∧ (indicator i=quadratic 1 _ _ i ↔ _)
  rcases le_or_gt (0:ℤ) i with g | g
  · rw [indicator,if_pos g]
    have fact : quadratic 1 ((L:ℝ)/B) (-1/B) i =
        1+(i:ℝ)*((L:ℝ)-(i:ℝ))/B := by unfold quadratic; ring
    rw [fact]
    have gg : 0≤(i:ℝ) := by exact_mod_cast g
    have hh := div_nonneg (mul_nonneg gg (sub_nonneg.mpr hu)) Bp.le
    refine ⟨by linarith,?_⟩
    constructor
    · intro eq
      have e : (i:ℝ)*((L:ℝ)-(i:ℝ))/B=0 := by linarith
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right Bp.ne') with e | e
      · exact Or.inr (Or.inr (by exact_mod_cast e))
      · exact Or.inr (Or.inl (by exact_mod_cast (sub_eq_zero.mp e).symm))
    · rintro (e | e | e)
      · omega
      · subst i; simp
      · subst i; simp
  · rw [indicator,if_neg (not_le.mpr g)]
    have fact : quadratic 1 ((L:ℝ)/B) (-1/B) i =
        ((i:ℝ)+t)*((t:ℝ)+L-(i:ℝ))/B := by
      unfold quadratic; field_simp [Bp.ne']; dsimp [B]; ring
    rw [fact]
    have G : (i:ℝ)<0 := by exact_mod_cast g
    have H : 0<(t:ℝ)+(L:ℝ)-(i:ℝ) := by linarith
    refine ⟨div_nonneg (mul_nonneg (by linarith) H.le) Bp.le,?_⟩
    constructor
    · intro eq
      have e := (mul_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right Bp.ne')).resolve_right H.ne'
      exact Or.inl (by exact_mod_cast (eq_neg_of_add_eq_zero_left e))
    · rintro (e | e | e)
      · subst i; simp
      · omega
      · omega

private theorem right_certificate (j : ℕ) (jp : 0<j) (i : ℤ) :
    let B : ℝ := (j:ℝ)*((j:ℝ)+1)
    let Q := quadratic 1 (-((2:ℝ)*j+1)/B) (1/B) i
    zeroIndicator i≤Q ∧ (zeroIndicator i=Q ↔ i=(j:ℤ) ∨ i=(j:ℤ)+1 ∨ i=0) := by
  let B : ℝ := (j:ℝ)*((j:ℝ)+1)
  have J : 0<(j:ℝ) := by exact_mod_cast jp
  have Bp : 0<B := by unfold B; positivity
  change zeroIndicator i≤quadratic 1 _ _ i ∧ (zeroIndicator i=quadratic 1 _ _ i ↔ _)
  by_cases e : i=0
  · subst i; simp [zeroIndicator,quadratic]
  rw [zeroIndicator,if_neg e]
  have fact : quadratic 1 (-((2:ℝ)*j+1)/B) (1/B) i=
      ((i:ℝ)-j)*((i:ℝ)-j-1)/B := by
    unfold quadratic; field_simp [Bp.ne']; dsimp [B]; ring
  rw [fact]
  have G := integral_factor (i-(j:ℤ))
  push_cast at G
  refine ⟨div_nonneg G.1 Bp.le,?_⟩
  rw [eq_comm (a:=0),div_eq_zero_iff]
  simp only [Bp.ne',or_false,G.2,e]
  omega

include tp Lp in
private theorem chart_strict (c : Cell t L) (z : Moment) (hc : inCell c z) (f : ℤ→ℝ) (a b d : ℝ)
    (cert : ∀ j∈allowed t L, f j≤quadratic a b d j ∧
      (f j=quadratic a b d j ↔ j=(endpoints c).1 ∨ j=(endpoints c).2 ∨ j=0))
    (q : Law t L) (hq : moment t L q.mass=z) :
    score t L f q.mass≤score t L f (result c z) ∧
      (score t L f q.mass=score t L f (result c z) → q.mass=result c z) := by
  let p := toLaw tp Lp c z hc
  have pz := toLaw_moment tp Lp c z hc
  have ps : confined p.mass (endpoints c).1 (endpoints c).2 := result_confined c z
  have bound := score_certificate p q pz hq f a b d (by
    intro j hj H
    apply (cert j hj).2.mpr
    by_contra! h
    rw [ps j h.1 h.2.1 h.2.2] at H
    linarith) (fun j hj _ => (cert j hj).1)
  refine ⟨bound.1,fun eq => ?_⟩
  obtain ⟨hu,hv,u0,v0,uv⟩ := endpoints_valid tp Lp c
  apply law_unique_three hu hv u0 v0 uv.ne q p _ ps (hq.trans pz.symm)
  intro j u v f0
  by_cases hj : j∈allowed t L
  · by_contra! non
    have positive : 0<q.mass j := lt_of_le_of_ne (q.nonneg j) non.symm
    exact ((cert j hj).2.mp (bound.2 eq j hj positive)).elim u (fun H => H.elim v f0)
  · exact q.outside j hj

include tp Lp in
private theorem left_strict (j : Fin (t-1)) (z : Moment) (h : inCell (.left j : Cell t L) z)
    (q : Law t L) (hq : moment t L q.mass=z) :
    tail t L q.mass≤tail t L (result (.left j : Cell t L) z) ∧
      (tail t L q.mass=tail t L (result (.left j : Cell t L) z) → q.mass=result (.left j : Cell t L) z) := by
  let J := j.val+1
  let B : ℝ := (J:ℝ)*((J:ℝ)+1)
  have E : endpoints (.left j : Cell t L)=(-((J:ℤ)+1),-(J:ℤ)) := by simp [endpoints,J]; push_cast; ring
  exact chart_strict tp Lp (.left j) z h indicator 1 (((2:ℝ)*J+1)/B) (1/B)
    (fun i _ => by rw [E]; exact left_certificate J (by omega) i) q hq

include tp Lp in
private theorem middle_strict (z : Moment) (h : inCell (.middle : Cell t L) z)
    (q : Law t L) (hq : moment t L q.mass=z) :
    tail t L q.mass≤tail t L (result (.middle : Cell t L) z) ∧
      (tail t L q.mass=tail t L (result (.middle : Cell t L) z) → q.mass=result (.middle : Cell t L) z) := by
  let B : ℝ := (t:ℝ)*((t:ℝ)+L)
  exact chart_strict tp Lp .middle z h indicator 1 ((L:ℝ)/B) (-1/B)
    (fun i hi => middle_certificate tp Lp i hi) q hq

include tp Lp in
private theorem right_strict (j : Fin (L-1)) (z : Moment) (h : inCell (.right j : Cell t L) z)
    (q : Law t L) (hq : moment t L q.mass=z) :
    score t L zeroIndicator q.mass≤score t L zeroIndicator (result (.right j : Cell t L) z) ∧
      (score t L zeroIndicator q.mass=score t L zeroIndicator (result (.right j : Cell t L) z) →
        q.mass=result (.right j : Cell t L) z) := by
  let J := j.val+1
  let B : ℝ := (J:ℝ)*((J:ℝ)+1)
  have E : endpoints (.right j : Cell t L)=((J:ℤ),(J:ℤ)+1) := by simp [endpoints,J]; push_cast; ring
  exact chart_strict tp Lp (.right j) z h zeroIndicator 1 (-((2:ℝ)*J+1)/B) (1/B)
    (fun i _ => by rw [E]; exact right_certificate J (by omega) i) q hq

private theorem tail_upper (q : Law t L) : tail t L q.mass≤1 := by
  rw [← q.total]
  exact Finset.sum_le_sum (fun j _ => by
    rcases le_or_gt (0:ℤ) j with h | h
    · simp [h]
    · simp [h.not_ge,q.nonneg])

include tp Lp in
private theorem cell_opt (c : Cell t L) (z : Moment) (h : inCell c z) : optimal z (toLaw tp Lp c z h) := by
  refine ⟨toLaw_moment tp Lp c z h,?_⟩
  intro q qz
  cases c with
  | left j => exact (left_strict tp Lp j z h q qz).1
  | middle => exact (middle_strict tp Lp z h q qz).1
  | right j =>
    have H : tail t L (result (.right j : Cell t L) z)=1 := by
      let p := toLaw tp Lp (.right j) z h
      have E : tail t L (result (.right j : Cell t L) z)=(∑ i∈allowed t L,p.mass i) := by
        apply Finset.sum_congr rfl
        intro i _
        change result (.right j : Cell t L) z i*(if 0≤i then 1 else 0)=result (.right j : Cell t L) z i
        rcases le_or_gt (0:ℤ) i with I | I
        · simp [I]
        · have H := result_confined (.right j : Cell t L) z i (by simp [endpoints]; omega)
            (by simp [endpoints]; omega) I.ne
          simp [H]
      exact E.trans p.total
    change tail t L q.mass≤tail t L (result (.right j : Cell t L) z)
    rw [H]
    exact tail_upper q

include tp Lp in
private theorem cells_agree (c d : Cell t L) (z : Moment) (hc : inCell c z) (hd : inCell d z) :
    result c z=result d z := by
  let p := toLaw tp Lp c z hc
  let q := toLaw tp Lp d z hd
  have P := cell_opt tp Lp c z hc
  have Q := cell_opt tp Lp d z hd
  have eq := le_antisymm (P.2 q Q.1) (Q.2 p P.1)
  cases c with
  | left j => exact ((left_strict tp Lp j z hc q Q.1).2 eq).symm
  | middle => exact ((middle_strict tp Lp z hc q Q.1).2 eq).symm
  | right j =>
    cases d with
    | left k => exact (left_strict tp Lp k z hd p P.1).2 eq.symm
    | middle => exact (middle_strict tp Lp z hd p P.1).2 eq.symm
    | right k =>
      have D := right_strict tp Lp j z hc q Q.1
      have E := right_strict tp Lp k z hd p P.1
      exact (D.2 (le_antisymm D.1 E.1)).symm

private theorem tv_three {u v : ℤ} (hu : u∈allowed t L) (hv : v∈allowed t L)
    (u0 : u≠0) (v0 : v≠0) (uv : u≠v) (a b c d : ℝ) :
    tv t L (mass3 u v a b) (mass3 u v c d)=
      (|c-a|+|d-b|+|(1-c-d)-(1-a-b)|)/2 := by
  unfold tv
  rw [sum_on_three hu hv u0 v0 uv _ (by intro i x y z; simp [mass3,x,y,z])]
  simp [mass3,uv.symm,u0.symm,v0.symm]
  rw [abs_sub_comm a c,abs_sub_comm b d,abs_sub_comm (1-a-b) (1-c-d)]

private theorem abs_three {A B C D : ℝ} (sum : A+B+C=0)
    (a : |A|≤D) (b : |B|≤D) (c : |C|≤D) :
    (|A|+|B|+|C|)/2≤D := by
  rcases le_total 0 A with H | H <;> rcases le_total 0 B with I | I <;> rcases le_total 0 C with J | J <;>
    simp only [abs_of_nonneg,abs_of_nonpos, *] at a b c ⊢ <;> linarith

private theorem aff_diff_bound (a b c d : ℝ) (z w : Moment)
    (D : 0<d) (B : |b|≤2*d) (C : |c|≤d) :
    |(a+b*w.1+c*w.2)/d-(a+b*z.1+c*z.2)/d|≤loss z w := by
  rw [← sub_div,abs_div,abs_of_pos D]
  apply (div_le_iff₀ D).mpr
  have E : a+b*w.1+c*w.2-(a+b*z.1+c*z.2)=b*(w.1-z.1)+c*(w.2-z.2) := by ring
  rw [E]
  calc
    _ ≤ |b*(w.1-z.1)|+|c*(w.2-z.2)| := abs_add_le _ _
    _ ≤ (2*d)*|w.1-z.1|+d*|w.2-z.2| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right B (abs_nonneg _)) (mul_le_mul_of_nonneg_right C (abs_nonneg _))
    _ = _ := by unfold loss; ring

private theorem chart_difference_aux (u v : ℤ) (z w : Moment)
    (A B C a b c D E F G H I : ℝ)
    (f : ∀ x, first u v x=(A+a*x.1+D*x.2)/G)
    (s : ∀ x, second u v x=(B+b*x.1+E*x.2)/H)
    (r : ∀ x, 1-first u v x-second u v x=(C+c*x.1+F*x.2)/I)
    (gp : 0<G) (hp : 0<H) (ip : 0<I)
    (ga : |a|≤2*G) (hb : |b|≤2*H) (ic : |c|≤2*I)
    (gd : |D|≤G) (he : |E|≤H) (if' : |F|≤I) :
    |first u v w-first u v z|≤loss z w ∧
      |second u v w-second u v z|≤loss z w ∧
      |(1-first u v w-second u v w)-(1-first u v z-second u v z)|≤loss z w := by
  refine ⟨?_,?_,?_⟩
  · simp only [f]; exact aff_diff_bound A a D G z w gp ga gd
  · simp only [s]; exact aff_diff_bound B b E H z w hp hb he
  · simp only [r]; exact aff_diff_bound C c F I z w ip ic if'

include tp Lp in
private theorem chart_difference (c : Cell t L) (z w : Moment) :
    let u := (endpoints c).1
    let v := (endpoints c).2
    |first u v w-first u v z|≤loss z w ∧
      |second u v w-second u v z|≤loss z w ∧
      |(1-first u v w-second u v w)-(1-first u v z-second u v z)|≤loss z w := by
  cases c with
  | middle =>
    have T : 1≤(t:ℝ) := by exact_mod_cast tp
    have K : 1≤(L:ℝ) := by exact_mod_cast Lp
    have I : (t:ℝ)≤(t:ℝ)*L := by nlinarith [mul_nonneg (show 0≤(L:ℝ)-1 by linarith) (show 0≤(t:ℝ) by linarith)]
    have J : (L:ℝ)≤(t:ℝ)*L := by nlinarith [mul_nonneg (show 0≤(t:ℝ)-1 by linarith) (show 0≤(L:ℝ) by linarith)]
    have H : (t:ℝ)*L≤(t:ℝ)*((t:ℝ)+L) := by nlinarith [sq_nonneg (t:ℝ)]
    have G : (t:ℝ)*L≤(L:ℝ)*((t:ℝ)+L) := by nlinarith [sq_nonneg (L:ℝ)]
    dsimp only [endpoints]
    refine chart_difference_aux _ _ z w 0 0 ((t:ℝ)*L) (-(L:ℝ)) (t:ℝ) ((L:ℝ)-t) 1 1 (-1)
      ((t:ℝ)*((t:ℝ)+L)) ((L:ℝ)*((t:ℝ)+L)) ((t:ℝ)*L) ?_ ?_ ?_
      (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x
      rw [(middle_weights tp Lp x).1]
      ring
    · intro x
      rw [(middle_weights tp Lp x).2.1]
      ring
    · intro x
      rw [(middle_weights tp Lp x).2.2]
      ring
    · rw [abs_neg,abs_of_nonneg (by positivity : 0≤(L:ℝ))]; linarith
    · rw [abs_of_nonneg (by positivity : 0≤(t:ℝ))]; linarith
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · norm_num; linarith
    · norm_num; linarith
    · norm_num; linarith
  | left idx =>
    let j := idx.val+1
    let a : ℝ := j
    have ap : 1≤a := by
      have B : (0:ℝ)≤idx.val := by positivity
      dsimp [a,j]
      push_cast
      linarith
    have b : 2*a+1≤2*(a*(a+1)) := by nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤a+1 by linarith)]
    have D : 1≤a*(a+1) := by nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤a+1 by linarith)]
    have E : endpoints (.left idx : Cell t L)=(-((j:ℤ)+1),-(j:ℤ)) := by simp [endpoints,j]; ring
    rw [E]
    refine chart_difference_aux _ _ z w 0 0 (a*(a+1)) a (-(a+1)) (2*a+1) 1 (-1) 1 (a+1) a (a*(a+1))
      ?_ ?_ ?_ (by positivity) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x; rw [(left_weights j (by omega) x).1]; dsimp [a]; ring
    · intro x; rw [(left_weights j (by omega) x).2.1]; dsimp [a]; ring
    · intro x; rw [(left_weights j (by omega) x).2.2]; dsimp [a]; ring
    · rw [abs_of_nonneg (by linarith : 0≤a)]; linarith
    · rw [abs_neg,abs_of_nonneg (by linarith : 0≤a+1)]; linarith
    · rwa [abs_of_nonneg (by linarith : 0≤2*a+1)]
    · norm_num; linarith
    · norm_num; linarith
    · simpa using D
  | right idx =>
    let j := idx.val+1
    let a : ℝ := j
    have ap : 1≤a := by
      have B : (0:ℝ)≤idx.val := by positivity
      dsimp [a,j]
      push_cast
      linarith
    have b : 2*a+1≤2*(a*(a+1)) := by nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤a+1 by linarith)]
    have D : 1≤a*(a+1) := by nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤a+1 by linarith)]
    have E : endpoints (.right idx : Cell t L)=((j:ℤ),(j:ℤ)+1) := by simp [endpoints,j]; ring
    rw [E]
    refine chart_difference_aux _ _ z w 0 0 (a*(a+1)) (a+1) (-a) (-(2*a+1)) (-1) 1 1 a (a+1) (a*(a+1))
      ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x; rw [(right_weights j (by omega) x).1]; dsimp [a]; ring
    · intro x; rw [(right_weights j (by omega) x).2.1]; dsimp [a]; ring
    · intro x; rw [(right_weights j (by omega) x).2.2]; dsimp [a]; ring
    · rw [abs_of_nonneg (by linarith : 0≤a+1)]; linarith
    · rw [abs_neg,abs_of_nonneg (by linarith : 0≤a)]; linarith
    · rwa [abs_neg,abs_of_nonneg (by linarith : 0≤2*a+1)]
    · simpa using ap
    · norm_num; linarith
    · simpa using D

include tp Lp in
private theorem cell_lip (c : Cell t L) (z w : Moment) :
    tv t L (result c z) (result c w)≤loss z w := by
  let u := (endpoints c).1
  let v := (endpoints c).2
  obtain ⟨hu,hv,u0,v0,uv⟩ := endpoints_valid tp Lp c
  change tv t L (mass3 u v (first u v z) (second u v z)) (mass3 u v (first u v w) (second u v w))≤_
  rw [tv_three hu hv u0 v0 uv.ne]
  obtain ⟨ha,hb,hc⟩ := chart_difference tp Lp c z w
  exact abs_three (by ring) ha hb hc

private theorem tv_tri (a b c : Weights) : tv t L a c≤tv t L a b+tv t L b c := by
  have H (i : ℤ) : |a i-c i|≤|a i-b i|+|b i-c i| := by
    rw [show a i-c i=(a i-b i)+(b i-c i) by ring]
    exact abs_add_le _ _
  unfold tv
  rw [← add_div,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => H i)) (by norm_num)

private def line (z w : Moment) (s : ℝ) : Moment :=
  (z.1+s*(w.1-z.1),z.2+s*(w.2-z.2))

private theorem line_feasible {z w : Moment} (hz : feasible t L z) (hw : feasible t L w)
    {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 1) : feasible t L (line z w s) := by
  obtain ⟨p,pz⟩ := hz
  obtain ⟨q,qw⟩ := hw
  have S : 0≤s := hs.1
  have T : 0≤1-s := sub_nonneg.mpr hs.2
  let f (i : ℤ) := (1-s)*p.mass i+s*q.mass i
  have F (g : ℤ→ℝ) : (∑ i∈allowed t L,f i*g i)=
      (1-s)*(∑ i∈allowed t L,p.mass i*g i)+s*(∑ i∈allowed t L,q.mass i*g i) := by
    simp only [f,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  let r : Law t L :=
    ⟨f,fun i => add_nonneg (mul_nonneg T (p.nonneg i)) (mul_nonneg S (q.nonneg i)),
      fun i h => by simp [f,p.outside i h,q.outside i h],
      by simpa [p.total,q.total] using F (fun _ => 1)⟩
  refine ⟨r,?_⟩
  have X := congrArg Prod.fst pz
  have Y := congrArg Prod.fst qw
  have Z := congrArg Prod.snd pz
  have W := congrArg Prod.snd qw
  apply Prod.ext
  · change (∑ i∈allowed t L,f i*(i:ℝ))=z.1+s*(w.1-z.1)
    rw [F]
    change (∑ i∈allowed t L,p.mass i*(i:ℝ))=z.1 at X
    change (∑ i∈allowed t L,q.mass i*(i:ℝ))=w.1 at Y
    rw [X,Y]
    ring
  · change (∑ i∈allowed t L,f i*(i:ℝ)^2)=z.2+s*(w.2-z.2)
    rw [F]
    change (∑ i∈allowed t L,p.mass i*(i:ℝ)^2)=z.2 at Z
    change (∑ i∈allowed t L,q.mass i*(i:ℝ)^2)=w.2 at W
    rw [Z,W]
    ring

private theorem line_loss (z w : Moment) {a b : ℝ} (ab : a≤b) :
    loss (line z w a) (line z w b)=(b-a)*loss z w := by
  simp only [loss,line]
  rw [show z.1+b*(w.1-z.1)-(z.1+a*(w.1-z.1))=(b-a)*(w.1-z.1) by ring,
    show z.2+b*(w.2-z.2)-(z.2+a*(w.2-z.2))=(b-a)*(w.2-z.2) by ring,
    abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ab)]
  ring

private def margin (c : Cell t L) (z : Moment) (i : Fin 3) : ℝ :=
  let u := (endpoints c).1
  let v := (endpoints c).2
  if i=0 then first u v z else if i=1 then second u v z else 1-first u v z-second u v z

private theorem inCell_margin (c : Cell t L) (z : Moment) :
    inCell c z ↔ ∀ i,0≤margin c z i := by
  let x := first (endpoints c).1 (endpoints c).2 z
  let y := second (endpoints c).1 (endpoints c).2 z
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · change 0≤1-x-y
      have H : x+y≤1 := h.2.2
      linarith
  · intro h
    have H : 0≤1-x-y := h 2
    exact ⟨h 0,h 1,by change x+y≤1; linarith⟩

private theorem line_margin (c : Cell t L) (z w : Moment) (i : Fin 3) (a : ℝ) :
    margin c (line z w a) i=margin c z i+a*(margin c w i-margin c z i) := by
  unfold margin
  by_cases e : i=0
  · simp only [if_pos e,first,line]; ring
  by_cases j : i=1
  · simp only [if_neg e,if_pos j,second,line]; ring
  simp only [if_neg e,if_neg j,first,second,line]
  ring

private theorem margin_sign {u v a b : ℝ} (ab : a<b)
    (mid : 0≤u+((a+b)/2)*v) (H : ¬(a< -u/v ∧ -u/v<b)) :
    0≤u+a*v ∧ 0≤u+b*v := by
  by_cases v0 : v=0
  · simpa [v0] using mid
  have E (s : ℝ) : u+s*v=(s-(-u/v))*v := by field_simp [v0]; ring
  rw [E ((a+b)/2)] at mid
  rw [E a,E b]
  rcases lt_or_gt_of_ne v0 with neg | pos
  · have lo : (a+b)/2≤-u/v :=
      sub_nonpos.mp (nonpos_of_mul_nonneg_left mid neg)
    have hi : b≤-u/v := by
      by_contra! K
      exact H ⟨by linarith,K⟩
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ab.le.trans hi)) neg.le,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) neg.le⟩
  · have hi : -u/v≤(a+b)/2 :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_left mid pos)
    have lo : -u/v≤a := by by_contra! K; exact H ⟨K,by linarith⟩
    exact ⟨mul_nonneg (sub_nonneg.mpr lo) pos.le,mul_nonneg (sub_nonneg.mpr (lo.trans ab.le)) pos.le⟩

private abbrev Domain (t L : ℕ) := {z : Moment // feasible t L z}

private def selected (z : Domain t L) : Law t L :=
  toLaw tp Lp (Classical.choose (cover tp Lp z.2)) z.1 (Classical.choose_spec (cover tp Lp z.2))

private theorem selected_opt (z : Domain t L) : optimal z.1 (selected tp Lp z) :=
  cell_opt tp Lp _ z.1 (Classical.choose_spec (cover tp Lp z.2))

private theorem selected_on (z : Domain t L) (c : Cell t L) (H : inCell c z.1) :
    (selected tp Lp z).mass=result c z.1 :=
  cells_agree tp Lp (Classical.choose (cover tp Lp z.2)) c z.1
    (Classical.choose_spec (cover tp Lp z.2)) H

private theorem selected_lip (z w : Domain t L) :
    tv t L (selected tp Lp z).mass (selected tp Lp w).mass≤loss z.1 w.1 := by
  let roots : Finset ℝ := (Finset.univ : Finset (Cell t L × Fin 3)).image (fun (c,i) =>
    -(margin c z.1 i)/(margin c w.1 i-margin c z.1 i))
  let bends (a b : ℝ) := roots.filter (fun r => a<r ∧ r<b)
  let point (a : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) : Domain t L :=
    ⟨line z.1 w.1 a,line_feasible z.2 w.2 ha⟩
  let path (a : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) := (selected tp Lp (point a ha)).mass
  have step : ∀ n (a b : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) (hb : b∈Set.Icc (0:ℝ) 1), a≤b →
      (bends a b).card=n → tv t L (path a ha) (path b hb)≤(b-a)*loss z.1 w.1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      intro a b ha hb le size
      rcases eq_or_lt_of_le le with eq | lt
      · subst b
        simp [tv]
      by_cases empty : bends a b=∅
      · let s := (a+b)/2
        have hs : s∈Set.Icc (0:ℝ) 1 := by
          have A := ha.1
          have B := hb.2
          exact ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
        obtain ⟨c,hc⟩ := cover tp Lp (point s hs).2
        have H (i : Fin 3) : 0≤margin c (line z.1 w.1 a) i ∧ 0≤margin c (line z.1 w.1 b) i := by
          have mid : 0≤margin c (line z.1 w.1 s) i := (inCell_margin _ _).mp hc i
          rw [line_margin] at mid
          have nonzero : ¬(a < -(margin c z.1 i)/(margin c w.1 i-margin c z.1 i) ∧
            -(margin c z.1 i)/(margin c w.1 i-margin c z.1 i)<b) := by
            intro h
            let R := -(margin c z.1 i)/(margin c w.1 i-margin c z.1 i)
            have mem : R∈roots := Finset.mem_image_of_mem _ (Finset.mem_univ (c,i))
            have v : R∈bends a b := Finset.mem_filter.mpr ⟨mem,h⟩
            rw [empty] at v
            exact Finset.notMem_empty _ v
          rw [line_margin,line_margin]
          exact margin_sign lt mid nonzero
        have A : inCell c (point a ha).1 := (inCell_margin _ _).mpr (fun i => (H i).1)
        have B : inCell c (point b hb).1 := (inCell_margin _ _).mpr (fun i => (H i).2)
        unfold path
        rw [selected_on tp Lp _ c A,selected_on tp Lp _ c B,← line_loss z.1 w.1 le]
        exact cell_lip tp Lp c _ _
      · obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        obtain ⟨_,as,sb⟩ := Finset.mem_filter.mp hs
        have hs' : s∈Set.Icc (0:ℝ) 1 := ⟨ha.1.trans as.le,sb.le.trans hb.2⟩
        have ls : bends a s ⊂ bends a b := by
          refine ⟨?_,?_⟩
          · intro i hi
            obtain ⟨R,A,B⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨R,A,B.trans sb⟩
          · intro H
            exact (lt_irrefl s) (Finset.mem_filter.mp (H hs)).2.2
        have rs : bends s b ⊂ bends a b := by
          refine ⟨?_,?_⟩
          · intro i hi
            obtain ⟨R,A,B⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨R,as.trans A,B⟩
          · intro H
            exact (lt_irrefl s) (Finset.mem_filter.mp (H hs)).2.1
        have A := IH _ ((Finset.card_lt_card ls).trans_eq size) a s ha hs' as.le rfl
        have B := IH _ ((Finset.card_lt_card rs).trans_eq size) s b hs' hb sb.le rfl
        calc
          _ ≤ tv t L (path a ha) (path s hs')+tv t L (path s hs') (path b hb) := tv_tri _ _ _
          _ ≤ (s-a)*loss z.1 w.1+(b-s)*loss z.1 w.1 := add_le_add A B
          _ = _ := by ring
  let h0 : (0:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  let h1 : (1:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have H := step _ 0 1 h0 h1 zero_le_one rfl
  have E : point 0 h0=z := Subtype.ext (by simp [point,line])
  have F : point 1 h1=w := Subtype.ext (by simp [point,line])
  dsimp only [path] at H
  rw [E,F] at H
  simpa using H

include tp Lp in
private theorem sharp_bounds (T : 2≤t) (chooseLaw : Domain t L→Law t L)
    (isOptimal : ∀ z,optimal z.1 (chooseLaw z)) {A B : ℝ}
    (bound : ∀ z w, tv t L (chooseLaw z).mass (chooseLaw w).mass≤A*|w.1.1-z.1.1|+B*|w.1.2-z.1.2|) :
    2≤A ∧ 1≤B := by
  let i : Fin (t-1) := ⟨0,by omega⟩
  let cell : Cell t L := .left i
  let a : Moment := (-1,5/3)
  let b : Moment := (-11/12,5/3)
  let c : Moment := (-1,7/4)
  have ha : inCell cell a := by norm_num [cell,i,a,inCell,endpoints,first,second]
  have hb : inCell cell b := by norm_num [cell,i,b,inCell,endpoints,first,second]
  have hc : inCell cell c := by norm_num [cell,i,c,inCell,endpoints,first,second]
  let pt (z : Moment) (h : inCell cell z) : Domain t L :=
    ⟨z,toLaw tp Lp cell z h,toLaw_moment tp Lp cell z h⟩
  have force (z : Moment) (h : inCell cell z) : (chooseLaw (pt z h)).mass=result cell z := by
    have op := isOptimal (pt z h)
    have B := left_strict tp Lp i z h (chooseLaw (pt z h)) op.1
    exact B.2 (le_antisymm B.1 (op.2 (toLaw tp Lp cell z h) (toLaw_moment tp Lp cell z h)))
  have dis {z w : Moment} :
      tv t L (result cell z) (result cell w)=
        (|first (-2) (-1) w-first (-2) (-1) z|+|second (-2) (-1) w-second (-2) (-1) z|+
          |(1-first (-2) (-1) w-second (-2) (-1) w)-(1-first (-2) (-1) z-second (-2) (-1) z)|)/2 := by
    have u : (-2:ℤ)∈allowed t L := display.mpr (by omega)
    have v : (-1:ℤ)∈allowed t L := display.mpr (by omega)
    change tv t L (mass3 (-2) (-1) (first (-2) (-1) z) (second (-2) (-1) z))
      (mass3 (-2) (-1) (first (-2) (-1) w) (second (-2) (-1) w))=_
    exact tv_three u v (by norm_num) (by norm_num) (by norm_num) _ _ _ _
  have A' := bound (pt a ha) (pt b hb)
  have B' := bound (pt a ha) (pt c hc)
  rw [force a ha,force b hb,dis] at A'
  rw [force a ha,force c hc,dis] at B'
  norm_num [first,second,pt,a,b,c] at A' B'
  constructor <;> linarith

end IntegerTail

open IntegerTail

theorem solution (t L : ℕ) (ht : 0<t) (hL : 0<L) :
    (∃ select : {z : Moment // feasible t L z} → Law t L,
      (∀ z, optimal z.1 (select z)) ∧
      (∀ z w, tv t L (select z).mass (select w).mass≤loss z.1 w.1)) ∧
    (2≤t → ∀ (select : {z : Moment // feasible t L z} → Law t L) (A B : ℝ),
      (∀ z, optimal z.1 (select z)) →
      (∀ z w, tv t L (select z).mass (select w).mass≤A*|w.1.1-z.1.1|+B*|w.1.2-z.1.2|) →
      2≤A ∧ 1≤B) := by
  exact ⟨⟨selected ht hL,selected_opt ht hL,selected_lip ht hL⟩,
    fun h s _ _ so bd => sharp_bounds ht hL h s so bd⟩
