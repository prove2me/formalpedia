-- Prove2me | solution 1 for Loeffen2008.Full.erlang_barrier_locations
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-01T05:28:49.033945+00:00
-- url     : https://prove2.me/submissions/49756b29-65b1-4576-8f2b-a4d621b58454

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false


section -- ErlangRoots


open Set Polynomial
open scoped BigOperators
noncomputable section
namespace ErlangCertificates

/-- The roots needed for the two Section 6 examples are all simple and real. -/
def quartic {F : Type*} [Field F] (k u : F) : F :=
  ((107 / 5) * u - 10 - 1 / 10 + k * u^2) * (1 + u)^2 + 10

theorem quartic_factor_of_roots {F : Type*} [Field F] (k : F) (hk : k ≠ 0)
    (r : Fin 4 → F) (hr : Function.Injective r) (hz : ∀ i, quartic k (r i) = 0) :
    ∀ u, quartic k u = k * ∏ i, (u - r i) := by
  classical
  let p : F[X] := C k * X^4 + C (2*k+107/5)*X^3 +
    C (k+2*(107/5)-(10+1/10))*X^2 + C (107/5-2*((10+1/10)))*X - C (1/10)
  let g : F[X] := C k * ∏ i : Fin 4, (X - C (r i))
  have he (u : F) : p.eval u = quartic k u := by
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub, quartic]
    ring
  have hg (u : F) : g.eval u = k * ∏ i, (u - r i) := by
    simp [g, eval_prod]
  have hp : p.degree = 4 := by
    simp only [p]
    compute_degree!
  have hp' : p.leadingCoeff = k := by
    rw [leadingCoeff, natDegree_eq_of_degree_eq_some hp]
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
  have hm : (∏ i : Fin 4, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))
  have hd : (∏ i : Fin 4, (X - C (r i))).degree = 4 := by
    rw [Polynomial.degree_prod]
    simp
  have hgdeg : g.degree = 4 := by
    dsimp only [g]
    rw [degree_mul, degree_C hk, hd, zero_add]
  have hglc : g.leadingCoeff = k := by
    dsimp only [g]
    rw [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]
  have hpg : p = g := by
    apply Polynomial.eq_of_degree_le_of_eval_index_eq (s := Finset.univ) (v := r) hr.injOn
    · rw [hp]; simp
    · exact hp.trans hgdeg.symm
    · exact hp'.trans hglc.symm
    · intro i _
      rw [he, hg, hz, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  intro u
  rw [← he, hpg, hg]

theorem zero_between {f : ℝ → ℝ} (hc : Continuous f) {a b : ℝ} (hab : a < b)
    (h : f a < 0 ∧ 0 < f b ∨ f b < 0 ∧ 0 < f a) : ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x,hx,hz⟩ : (0 : ℝ) ∈ f '' Icc a b := by
    rcases h with h | h
    · exact intermediate_value_Icc hab.le hc.continuousOn ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' hab.le hc.continuousOn ⟨h.1.le,h.2.le⟩
  have ha : a ≠ x := by
    intro e; subst x
    rcases h with h | h <;> linarith [h.1,h.2]
  have hb : x ≠ b := by
    intro e; subst x
    rcases h with h | h <;> linarith [h.1,h.2]
  exact ⟨x,⟨lt_of_le_of_ne hx.1 ha,lt_of_le_of_ne hx.2 hb⟩,hz⟩

structure RootBox where
  lo0 : ℝ
  hi0 : ℝ
  lo1 : ℝ
  hi1 : ℝ
  lo2 : ℝ
  hi2 : ℝ
  lo3 : ℝ
  hi3 : ℝ

def RootBox.Inside (box : RootBox) (r : Fin 4 → ℝ) : Prop :=
  r 0 ∈ Ioo box.lo0 box.hi0 ∧ r 1 ∈ Ioo box.lo1 box.hi1 ∧
  r 2 ∈ Ioo box.lo2 box.hi2 ∧ r 3 ∈ Ioo box.lo3 box.hi3

def box14 : RootBox :=
  ⟨-22297926754/10^9, -22297926753/10^9, -1500028020/10^9, -1500028019/10^9,
   -77928365/10^9, -77928364/10^9, 39148443/10^9, 39148444/10^9⟩

def box2 : RootBox :=
  ⟨-11148616532/10^9, -11148616531/10^9, -1513603663/10^9, -1513603662/10^9,
   -76508164/10^9, -76508163/10^9, 38728357/10^9, 38728358/10^9⟩

theorem quartic_roots_in_box (k : ℝ) (b : RootBox)
    (o0 : b.lo0 < b.hi0) (o1 : b.lo1 < b.hi1) (o2 : b.lo2 < b.hi2) (o3 : b.lo3 < b.hi3)
    (u0 : b.hi0 ≤ b.lo1) (u1 : b.hi1 ≤ b.lo2) (u2 : b.hi2 ≤ b.lo3)
    (h0 : quartic k b.lo0 < 0 ∧ 0 < quartic k b.hi0 ∨ quartic k b.hi0 < 0 ∧ 0 < quartic k b.lo0)
    (h1 : quartic k b.lo1 < 0 ∧ 0 < quartic k b.hi1 ∨ quartic k b.hi1 < 0 ∧ 0 < quartic k b.lo1)
    (h2 : quartic k b.lo2 < 0 ∧ 0 < quartic k b.hi2 ∨ quartic k b.hi2 < 0 ∧ 0 < quartic k b.lo2)
    (h3 : quartic k b.lo3 < 0 ∧ 0 < quartic k b.hi3 ∨ quartic k b.hi3 < 0 ∧ 0 < quartic k b.lo3) :
    ∃ r : Fin 4 → ℝ, StrictMono r ∧ b.Inside r ∧ ∀ i, quartic k (r i) = 0 := by
  have hc : Continuous (quartic k) := by unfold quartic; fun_prop
  obtain ⟨a,ha,hza⟩ := zero_between hc o0 h0
  obtain ⟨c,hc',hzc⟩ := zero_between hc o1 h1
  obtain ⟨d,hd,hzd⟩ := zero_between hc o2 h2
  obtain ⟨e,he,hze⟩ := zero_between hc o3 h3
  let r : Fin 4 → ℝ := ![a,c,d,e]
  have ha' : a < c := ha.2.trans_le u0 |>.trans hc'.1
  have hc'' : c < d := hc'.2.trans_le u1 |>.trans hd.1
  have hd' : d < e := hd.2.trans_le u2 |>.trans he.1
  refine ⟨r, Fin.strictMono_iff_lt_succ.mpr ?_, ⟨ha,hc',hd,he⟩, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption

theorem roots14 : ∃ r : Fin 4 → ℝ, StrictMono r ∧ box14.Inside r ∧ ∀ i, quartic (49/50) (r i) = 0 := by
  apply quartic_roots_in_box
  all_goals norm_num [box14, quartic]

theorem roots2 : ∃ r : Fin 4 → ℝ, StrictMono r ∧ box2.Inside r ∧ ∀ i, quartic 2 (r i) = 0 := by
  apply quartic_roots_in_box
  all_goals norm_num [box2, quartic]

#print axioms quartic_factor_of_roots
#print axioms roots14
#print axioms roots2

end ErlangCertificates

end

section -- ExpShape


open Set
open scoped BigOperators
noncomputable section
namespace ErlangCertificates

def expSum {n : ℕ} (a r : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * Real.exp (r i * x)

theorem expSum_continuous {n : ℕ} (a r : Fin n → ℝ) : Continuous (expSum a r) := by
  unfold expSum
  fun_prop

theorem expSum_hasDerivAt {n : ℕ} (a r : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (expSum a r) (expSum (fun i => a i * r i) r x) x := by
  unfold expSum
  apply HasDerivAt.fun_sum
  intro i _
  have h : HasDerivAt (fun y : ℝ => r i * y) (r i) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (r i)
  rw [show a i * r i * Real.exp (r i*x) = a i * (Real.exp (r i*x) * r i) by ring]
  exact h.exp.const_mul (a i)

def reducedCoeff {n : ℕ} (a r : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  a i.succ * (r i.succ - r 0)

def reducedRate {n : ℕ} (r : Fin (n+1) → ℝ) (i : Fin n) : ℝ := r i.succ - r 0

theorem reducedRate_strictMono {n : ℕ} {r : Fin (n+1) → ℝ} (hr : StrictMono r) :
    StrictMono (reducedRate r) := by
  intro i j h
  exact sub_lt_sub_right (hr (Fin.succ_lt_succ_iff.mpr h)) _

theorem exists_reducedZero {n : ℕ} {a r : Fin (n+1) → ℝ} {x y : ℝ} (hxy : x < y)
    (hx : expSum a r x = 0) (hy : expSum a r y = 0) :
    ∃ z ∈ Ioo x y, expSum (reducedCoeff a r) (reducedRate r) z = 0 := by
  let s : Fin (n+1) → ℝ := fun i => r i - r 0
  have he (t : ℝ) : expSum a s t = expSum a r t * Real.exp (-r 0 * t) := by
    simp only [expSum, Finset.sum_mul, s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (r i - r 0)*t = r i*t + (-r 0)*t by ring, Real.exp_add, mul_assoc]
  have hd (t : ℝ) : HasDerivAt (expSum a s) (expSum (reducedCoeff a r) (reducedRate r) t) t := by
    convert expSum_hasDerivAt a s t using 1
    unfold expSum
    rw [Fin.sum_univ_succ]
    simp [s, reducedCoeff, reducedRate]
  apply exists_hasDerivAt_eq_zero hxy (expSum_continuous a s).continuousOn
  · rw [he x, he y, hx, hy, zero_mul, zero_mul]
  · intro t _; exact hd t

theorem expSum_no_four_zeros (a r : Fin 4 → ℝ) (hr : StrictMono r) (ha : a 3 ≠ 0)
    {x₀ x₁ x₂ x₃ : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hz₀ : expSum a r x₀ = 0) (hz₁ : expSum a r x₁ = 0)
    (hz₂ : expSum a r x₂ = 0) (hz₃ : expSum a r x₃ = 0) : False := by
  obtain ⟨y₀,hy₀,h₀⟩ := exists_reducedZero h01 hz₀ hz₁
  obtain ⟨y₁,hy₁,h₁⟩ := exists_reducedZero h12 hz₁ hz₂
  obtain ⟨y₂,hy₂,h₂⟩ := exists_reducedZero h23 hz₂ hz₃
  obtain ⟨z₀,hz₀',k₀⟩ := exists_reducedZero (hy₀.2.trans hy₁.1) h₀ h₁
  obtain ⟨z₁,hz₁',k₁⟩ := exists_reducedZero (hy₁.2.trans hy₂.1) h₁ h₂
  obtain ⟨w,_,hw⟩ := exists_reducedZero (hz₀'.2.trans hz₁'.1) k₀ k₁
  let a₁ := reducedCoeff a r
  let r₁ := reducedRate r
  let a₂ := reducedCoeff a₁ r₁
  let r₂ := reducedRate r₁
  have hc₁ : a₁ 2 ≠ 0 := by
    change a 3 * (r 3-r 0) ≠ 0
    exact mul_ne_zero ha (sub_ne_zero.mpr (hr (by decide : (0 : Fin 4) < 3)).ne')
  have hc₂ : a₂ 1 ≠ 0 := by
    change a₁ 2 * (r₁ 2-r₁ 0) ≠ 0
    exact mul_ne_zero hc₁ (sub_ne_zero.mpr ((reducedRate_strictMono hr) (by decide : (0 : Fin 3) < 2)).ne')
  have hc₃ : reducedCoeff a₂ r₂ 0 ≠ 0 := by
    change a₂ 1 * (r₂ 1-r₂ 0) ≠ 0
    exact mul_ne_zero hc₂ (sub_ne_zero.mpr ((reducedRate_strictMono (reducedRate_strictMono hr))
      (by decide : (0 : Fin 2) < 1)).ne')
  change expSum (reducedCoeff a₂ r₂) (reducedRate r₂) w = 0 at hw
  have hne : expSum (reducedCoeff a₂ r₂) (reducedRate r₂) w ≠ 0 := by
    simpa only [expSum, Fin.sum_univ_one] using mul_ne_zero hc₃ (Real.exp_ne_zero _)
  exact hne hw

#print axioms expSum_no_four_zeros

end ErlangCertificates

end

section -- Extrema


open Set
noncomputable section
namespace ErlangCertificates

theorem negative_across {g : ℝ → ℝ} (hc : Continuous g) {x y : ℝ} (hy : g y < 0)
    (h : ∀ z, min x y ≤ z → z ≤ max x y → g z ≠ 0) : g x < 0 := by
  by_contra! hn
  have hne := h x (min_le_left _ _) (le_max_left _ _)
  have hp : 0 < g x := lt_of_le_of_ne hn (Ne.symm hne)
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · obtain ⟨z,hz,he⟩ := zero_between hc hxy (Or.inr ⟨hy,hp⟩)
    exact h z ((min_le_left _ _).trans hz.1.le) (hz.2.le.trans (le_max_right _ _)) he
  · subst y; linarith
  · obtain ⟨z,hz,he⟩ := zero_between hc hxy (Or.inl ⟨hy,hp⟩)
    exact h z ((min_le_right _ _).trans hz.1.le) (hz.2.le.trans (le_max_left _ _)) he

theorem positive_across {g : ℝ → ℝ} (hc : Continuous g) {x y : ℝ} (hy : 0 < g y)
    (h : ∀ z, min x y ≤ z → z ≤ max x y → g z ≠ 0) : 0 < g x := by
  exact neg_lt_zero.mp (negative_across hc.neg (neg_lt_zero.mpr hy)
    (fun z hz h'z => neg_ne_zero.mpr (h z hz h'z)))

structure Windows where
  earlyLo : ℝ
  earlyHi : ℝ
  middleLo : ℝ
  middleHi : ℝ
  lateLo : ℝ
  lateHi : ℝ

def Windows.Ordered (w : Windows) : Prop :=
  0 ≤ w.earlyLo ∧ w.earlyLo < w.earlyHi ∧ w.earlyHi ≤ w.middleLo ∧
  w.middleLo < w.middleHi ∧ w.middleHi ≤ w.lateLo ∧ w.lateLo < w.lateHi

def Windows.Signs (w : Windows) (g : ℝ → ℝ) : Prop :=
  g w.earlyLo < 0 ∧ 0 < g w.earlyHi ∧ 0 < g w.middleLo ∧
  g w.middleHi < 0 ∧ g w.lateLo < 0 ∧ 0 < g w.lateHi

structure ExtremumShape (f : ℝ → ℝ) (w : Windows) where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : a ∈ Ioo w.earlyLo w.earlyHi
  hb : b ∈ Ioo w.middleLo w.middleHi
  hc : c ∈ Ioo w.lateLo w.lateHi
  a_nonneg : 0 ≤ a
  ab : a < b
  bc : b < c
  before_a : StrictAntiOn f (Iic a)
  a_to_b : StrictMonoOn f (Icc a b)
  b_to_c : StrictAntiOn f (Icc b c)
  after_c : StrictMonoOn f (Ici c)

theorem extremaShape (a r : Fin 4 → ℝ) (hr : StrictMono r) (ha : a 3 ≠ 0)
    (w : Windows) (ho : w.Ordered) (sg : w.Signs (expSum a r))
    (f : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (expSum a r x) x) : Nonempty (ExtremumShape f w) := by
  obtain ⟨n0,o0,o01,o1,o12,o2⟩ := ho
  obtain ⟨s0,s1,s2,s3,s4,s5⟩ := sg
  let g := expSum a r
  have hg : Continuous g := expSum_continuous a r
  obtain ⟨u,hu,hzu⟩ := zero_between hg o0 (Or.inl ⟨s0,s1⟩)
  obtain ⟨v,hv,hzv⟩ := zero_between hg o1 (Or.inr ⟨s3,s2⟩)
  obtain ⟨z,hz,hzz⟩ := zero_between hg o2 (Or.inl ⟨s4,s5⟩)
  have huv : u < v := (hu.2.trans_le o01).trans hv.1
  have hvz : v < z := (hv.2.trans_le o12).trans hz.1
  have onlyZeros (t : ℝ) (ht : g t = 0) : t = u ∨ t = v ∨ t = z := by
    rcases lt_trichotomy t u with h | h | h
    · exact (expSum_no_four_zeros a r hr ha h huv hvz ht hzu hzv hzz).elim
    · exact Or.inl h
    rcases lt_trichotomy t v with j | j | j
    · exact (expSum_no_four_zeros a r hr ha h j hvz hzu ht hzv hzz).elim
    · exact Or.inr (Or.inl j)
    rcases lt_trichotomy t z with k | k | k
    · exact (expSum_no_four_zeros a r hr ha huv j k hzu hzv ht hzz).elim
    · exact Or.inr (Or.inr k)
    · exact (expSum_no_four_zeros a r hr ha huv hvz k hzu hzv hzz ht).elim
  have neg₀ (x : ℝ) (hx : x < u) : g x < 0 := by
    apply negative_across hg s0
    intro t _ ht he
    have htu := ht.trans_lt (max_lt hx hu.1)
    rcases onlyZeros t he with e | e | e <;> subst t <;> linarith
  have pos₁ (x : ℝ) (hx : u < x) (hx' : x < v) : 0 < g x := by
    apply positive_across hg s1
    intro t ht h't he
    have h₁ := (lt_min hx hu.2).trans_le ht
    have h₂ := h't.trans_lt (max_lt hx' (o01.trans_lt hv.1))
    rcases onlyZeros t he with e | e | e <;> subst t <;> linarith
  have neg₂ (x : ℝ) (hx : v < x) (hx' : x < z) : g x < 0 := by
    apply negative_across hg s3
    intro t ht h't he
    have h₁ := (lt_min hx hv.2).trans_le ht
    have h₂ := h't.trans_lt (max_lt hx' (o12.trans_lt hz.1))
    rcases onlyZeros t he with e | e | e <;> subst t <;> linarith
  have pos₃ (x : ℝ) (hx : z < x) : 0 < g x := by
    apply positive_across hg s5
    intro t ht _ he
    have h₁ := (lt_min hx hz.2).trans_le ht
    rcases onlyZeros t he with e | e | e <;> subst t <;> linarith
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine ⟨⟨u,v,z,hu,hv,hz,n0.trans hu.1.le,huv,hvz,?_,?_,?_,?_⟩⟩
  · apply strictAntiOn_of_deriv_neg (convex_Iic u) hf.continuousOn
    intro x hx
    rw [(hd x).deriv]
    exact neg₀ x (by simpa only [interior_Iic, mem_Iio] using hx)
  · apply strictMonoOn_of_deriv_pos (convex_Icc u v) hf.continuousOn
    intro x hx
    rw [(hd x).deriv]
    have hh : x ∈ Ioo u v := by simpa only [interior_Icc] using hx
    exact pos₁ x hh.1 hh.2
  · apply strictAntiOn_of_deriv_neg (convex_Icc v z) hf.continuousOn
    intro x hx
    rw [(hd x).deriv]
    have hh : x ∈ Ioo v z := by simpa only [interior_Icc] using hx
    exact neg₂ x hh.1 hh.2
  · apply strictMonoOn_of_deriv_pos (convex_Ici z) hf.continuousOn
    intro x hx
    rw [(hd x).deriv]
    exact pos₃ x (by simpa only [interior_Ici, mem_Ioi] using hx)

theorem extrema_compete {f : ℝ → ℝ} {w : Windows} (h : ExtremumShape f w) (x : ℝ) :
    x = h.a ∨ x = h.c ∨ f h.a < f x ∨ f h.c < f x := by
  rcases lt_trichotomy x h.a with hx | hx | hx
  · exact Or.inr (Or.inr (Or.inl (h.before_a hx.le (mem_Iic.mpr le_rfl) hx)))
  · exact Or.inl hx
  by_cases hb : x ≤ h.b
  · exact Or.inr (Or.inr (Or.inl (h.a_to_b ⟨le_rfl,h.ab.le⟩ ⟨hx.le,hb⟩ hx)))
  rcases lt_trichotomy x h.c with hc | hc | hc
  · exact Or.inr (Or.inr (Or.inr (h.b_to_c ⟨(lt_of_not_ge hb).le,hc.le⟩ ⟨h.bc.le,le_rfl⟩ hc)))
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inr (h.after_c (mem_Ici.mpr le_rfl) hc.le hc)))

theorem early_minimum {f : ℝ → ℝ} {w : Windows} (h : ExtremumShape f w) (hle : f h.a < f h.c) :
    (∀ x, x ≠ h.a → f h.a < f x) ∧ ¬ MonotoneOn f (Ici h.a) := by
  refine ⟨?_,?_⟩
  · intro x hn
    rcases extrema_compete h x with e | e | e | e
    · contradiction
    · simpa only [e] using hle
    · exact e
    · exact hle.trans e
  · intro hm
    have hi := hm h.ab.le (h.ab.trans h.bc).le h.bc.le
    exact (not_lt_of_ge hi) (h.b_to_c ⟨le_rfl,h.bc.le⟩ ⟨h.bc.le,le_rfl⟩ h.bc)

theorem late_minimum {f : ℝ → ℝ} {w : Windows} (h : ExtremumShape f w) (hle : f h.c < f h.a) :
    (∀ x, x ≠ h.c → f h.c < f x) ∧ MonotoneOn f (Ici h.c) := by
  refine ⟨?_,h.after_c.monotoneOn⟩
  intro x hn
  rcases extrema_compete h x with e | e | e | e
  · simpa only [e] using hle
  · contradiction
  · exact hle.trans e
  · exact e

#print axioms extremaShape
#print axioms early_minimum
#print axioms late_minimum

end ErlangCertificates

end

section -- Residues


noncomputable section
open scoped BigOperators
namespace ErlangCertificates

def residue (k : ℝ) (r : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (1 + r i)^2 / (k * ∏ j, if j = i then 1 else r i - r j)

theorem residue_erase (k : ℝ) (r : Fin 4 → ℝ) (i : Fin 4) :
    residue k r i = (1 + r i)^2 / (k * ∏ j ∈ Finset.univ.erase i, (r i - r j)) := by
  unfold residue
  rw [← Finset.filter_ne', Finset.prod_filter]
  simp only [ite_not]

def jet (n : ℕ) (k : ℝ) (r : Fin 4 → ℝ) : ℝ → ℝ :=
  expSum (fun i => residue k r i * r i ^ n) r

theorem jet_hasDerivAt (n : ℕ) (k : ℝ) (r : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (jet n k r) (jet (n+1) k r x) x := by
  simpa only [jet, pow_succ, mul_assoc] using expSum_hasDerivAt (fun i => residue k r i * r i ^ n) r x

end ErlangCertificates

end

section -- IntervalCert


open scoped BigOperators
noncomputable section
namespace ErlangCertificates

def Bound (x l u : ℝ) : Prop := l ≤ x ∧ x ≤ u

theorem bound_point (x : ℝ) : Bound x x x := ⟨le_rfl,le_rfl⟩

theorem bound_add {x y a b c d lo hi : ℝ} (hx : Bound x a b) (hy : Bound y c d)
    (hl : lo ≤ a+c) (hu : b+d ≤ hi) : Bound (x+y) lo hi :=
  ⟨hl.trans (add_le_add hx.1 hy.1),(add_le_add hx.2 hy.2).trans hu⟩

theorem bound_sub {x y a b c d lo hi : ℝ} (hx : Bound x a b) (hy : Bound y c d)
    (hl : lo ≤ a-d) (hu : b-c ≤ hi) : Bound (x-y) lo hi :=
  ⟨hl.trans (sub_le_sub hx.1 hy.2),(sub_le_sub hx.2 hy.1).trans hu⟩

private theorem mul_range_left {x a b : ℝ} (hx : Bound x a b) (y : ℝ) :
    Bound (x*y) (min (a*y) (b*y)) (max (a*y) (b*y)) := by
  rcases le_total 0 y with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 h),
       (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 h),
       (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_left _ _)⟩

theorem bound_mul {x y a b c d lo hi : ℝ} (hx : Bound x a b) (hy : Bound y c d)
    (hl : lo ≤ min (min (c*a) (d*a)) (min (c*b) (d*b)))
    (hu : max (max (c*a) (d*a)) (max (c*b) (d*b)) ≤ hi) : Bound (x*y) lo hi := by
  have h := mul_range_left hx y
  have h₁ := mul_range_left hy a
  have h₂ := mul_range_left hy b
  rw [mul_comm y a] at h₁
  rw [mul_comm y b] at h₂
  exact ⟨hl.trans ((le_min ((min_le_left _ _).trans h₁.1) ((min_le_right _ _).trans h₂.1)).trans h.1),
    h.2.trans ((max_le ((h₁.2).trans (le_max_left _ _)) ((h₂.2).trans (le_max_right _ _))).trans hu)⟩

theorem bound_inv {x a b lo hi : ℝ} (hx : Bound x a b) (hs : 0 < a ∨ b < 0)
    (hl : lo ≤ b⁻¹) (hu : a⁻¹ ≤ hi) : Bound x⁻¹ lo hi := by
  rcases hs with ha | hb
  · have hpos := ha.trans_le hx.1
    have hb := hpos.trans_le hx.2
    exact ⟨hl.trans ((inv_le_inv₀ hb hpos).mpr hx.2), ((inv_le_inv₀ hpos ha).mpr hx.1).trans hu⟩
  · have hneg := hx.2.trans_lt hb
    have ha := hx.1.trans_lt hneg
    exact ⟨hl.trans ((inv_le_inv_of_neg hb hneg).mpr hx.2), ((inv_le_inv_of_neg hneg ha).mpr hx.1).trans hu⟩

theorem bound_exp_of_ends {x a b lo hi l₂ u₁ : ℝ} (hx : Bound x a b)
    (hl : Bound (Real.exp a) lo u₁) (hu : Bound (Real.exp b) l₂ hi) :
    Bound (Real.exp x) lo hi :=
  ⟨hl.1.trans (Real.exp_le_exp.mpr hx.1),(Real.exp_le_exp.mpr hx.2).trans hu.2⟩

theorem bound_exp_small {t lo hi : ℝ} (ht : |t| ≤ 1)
    (hl : lo ≤ (∑ m ∈ Finset.range 10, t ^ m / (m.factorial : ℝ)) -
        |t| ^ 10 * ((11 : ℝ) / ((10 : ℕ).factorial * 10)))
    (hu : (∑ m ∈ Finset.range 10, t ^ m / (m.factorial : ℝ)) +
        |t| ^ 10 * ((11 : ℝ) / ((10 : ℕ).factorial * 10)) ≤ hi) :
    Bound (Real.exp t) lo hi := by
  have hh := Real.exp_bound ht (n := 10) (by decide)
  have he := abs_le.mp hh
  exact ⟨hl.trans (by linarith only [he.1]), (by linarith only [he.2] : Real.exp t ≤ _).trans hu⟩

theorem bound_exp_step {v t a b lo hi : ℝ} (hv : v = t+t) (h : Bound (Real.exp t) a b)
    (hl : lo ≤ min (min (a*a) (b*a)) (min (a*b) (b*b)))
    (hu : max (max (a*a) (b*a)) (max (a*b) (b*b)) ≤ hi) : Bound (Real.exp v) lo hi := by
  rw [hv,Real.exp_add]
  exact bound_mul h h hl hu

end ErlangCertificates

end

section -- ErlangAux


open Set MeasureTheory Polynomial
open scoped BigOperators
noncomputable section

namespace ErlangScale

theorem partialFractions (a K : ℂ) (θ : Fin 4 → ℂ)
    (hinj : Function.Injective θ) (z : ℂ) (hz : ∀ j, z ≠ θ j) :
    (a + z)^2 / (K * ∏ j, (z - θ j)) =
      ∑ j, ((a + θ j)^2 / (K * ∏ k ∈ Finset.univ.erase j, (θ j - θ k))) / (z - θ j) := by
  let p : ℂ[X] := (C a + X)^2
  have hp : p.degree < (Finset.univ : Finset (Fin 4)).card := by
    dsimp [p]
    rw [Polynomial.degree_pow, Polynomial.degree_add_eq_right_of_degree_lt]
    · norm_num
    · exact lt_of_le_of_lt (degree_C_le) (by simp)
  have hi : p = Lagrange.interpolate Finset.univ θ (fun j => p.eval (θ j)) :=
    Lagrange.eq_interpolate hinj.injOn hp
  have he := Lagrange.eval_interpolate_not_at_node (s := Finset.univ) (v := θ)
    (x := z) (fun j => p.eval (θ j)) (fun j _ => hz j)
  rw [← hi, Lagrange.eval_nodal] at he
  simp only [p, eval_pow, eval_add, eval_C, eval_X] at he
  rw [he, mul_comm K, mul_div_mul_left _ _]
  · rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Lagrange.nodalWeight, ← Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv_rev]
    ring
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hz j)

theorem termLaplace (c z : ℂ) (s : ℝ) (hs : z.re < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-(s*x)) * (c * Complex.exp (z*(x:ℂ))).re) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, Real.exp (-(s*x)) * (c * Complex.exp (z*(x:ℂ))).re) =
      (c / ((s:ℂ) - z)).re := by
  have h : (z - (s:ℂ)).re < 0 := by simp [Complex.sub_re, sub_neg.mpr hs]
  have hcz := (integrableOn_exp_mul_complex_Ioi h 0).const_mul c
  have hre : (fun x : ℝ => Real.exp (-(s*x)) * (c * Complex.exp (z*(x:ℂ))).re) =
      fun x : ℝ => (c * Complex.exp ((z - (s:ℂ))*(x:ℂ))).re := by
    funext x
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]
    conv_rhs => arg 1; rw [mul_comm (Complex.exp (z * (x:ℂ))), mul_left_comm c]
    rw [Complex.re_ofReal_mul]
  rw [hre]
  refine ⟨hcz.re, ?_⟩
  have hInt := integral_re hcz
  change (∫ x : ℝ in Ioi 0, (c * Complex.exp ((z - (s:ℂ))*(x:ℂ))).re) =
    (∫ x : ℝ in Ioi 0, c * Complex.exp ((z - (s:ℂ))*(x:ℂ))).re at hInt
  rw [hInt, integral_const_mul, integral_exp_mul_complex_Ioi h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv, neg_one_mul]
  rw [← inv_neg, neg_sub]

theorem sumLaplace (d θ : Fin 4 → ℂ) (s : ℝ) (hs : ∀ j, (θ j).re < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-(s*x)) *
      (∑ j, d j * Complex.exp (θ j*(x:ℂ))).re) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, Real.exp (-(s*x)) *
      (∑ j, d j * Complex.exp (θ j*(x:ℂ))).re) =
      (∑ j, d j / ((s:ℂ) - θ j)).re := by
  simp only [Complex.re_sum, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun j _ => (termLaplace (d j) (θ j) s (hs j)).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (termLaplace (d j) (θ j) s (hs j)).1)]
  exact Finset.sum_congr rfl fun j _ => (termLaplace (d j) (θ j) s (hs j)).2

end ErlangScale

end

section -- ErlangUnique


open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section

namespace ErlangScale

theorem ext_of_local_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s : ℝ, s < 1 → Integrable (fun x : ℝ => Real.exp (s*x)) μ)
    (hν : ∀ s : ℝ, s < 1 → Integrable (fun x : ℝ => Real.exp (s*x)) ν)
    (hm : ∀ s : ℝ, s < 1 → mgf id μ s = mgf id ν s) : μ = ν := by
  let H : Set ℂ := Complex.reLm ⁻¹' Iio 1
  have ha (ρ : Measure ℝ)
      (hρ : ∀ s : ℝ, s < 1 → Integrable (fun x : ℝ => Real.exp (s*x)) ρ) :
      AnalyticOnNhd ℂ (complexMGF id ρ) H := by
    apply analyticOnNhd_complexMGF.mono
    intro z hz
    have hsub : Iio 1 ⊆ integrableExpSet id ρ := fun s hs => hρ s hs
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Iio_mem_nhds hz) hsub)
  have hf : ∃ᶠ s : ℝ in 𝓝[≠] 0, complexMGF id μ s = complexMGF id ν s := by
    have hsmall : ∀ᶠ s : ℝ in 𝓝[≠] 0, s < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    exact (hsmall.mono fun s hs => by simp only [complexMGF_ofReal, hm s hs]).frequently
  rw [frequently_iff_seq_forall] at hf
  obtain ⟨xs, hxs, hval⟩ := hf
  have hc : Set.EqOn (complexMGF id μ) (complexMGF id ν) H := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (ha μ hμ) (ha ν hν)
      ((convex_Iio (1:ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := (0:ℂ)) (show (0:ℂ).re < 1 by simp) ?_
    rw [frequently_iff_seq_forall]
    refine ⟨fun n => (xs n : ℂ), ?_, hval⟩
    rw [tendsto_nhdsWithin_iff] at hxs ⊢
    constructor
    · simpa only [Complex.ofReal_zero] using (tendsto_ofReal_iff (x := 0)).2 hxs.1
    · simpa using hxs.2
  apply Measure.ext_of_charFun
  funext s
  have hz : (s:ℂ) * Complex.I ∈ H := show ((s:ℂ) * Complex.I).re < 1 by simp
  have h := hc hz
  rw [charFun_apply_real, charFun_apply_real]
  simpa only [complexMGF, id_eq, mul_assoc, mul_left_comm Complex.I, mul_comm Complex.I] using h

theorem unique_of_laplace (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) (R : ℝ)
    (h : ∀ t : ℝ, R < t →
      IntegrableOn (fun x => Real.exp (-(t*x)) * f x) (Ioi 0) ∧
      (∫ x in Ioi 0, Real.exp (-(t*x)) * f x) = 0) :
    EqOn f 0 (Ici 0) := by
  let m := (volume : Measure ℝ).restrict (Ioi 0)
  let b := R+1
  let d : ℝ → ℝ := fun x => Real.exp (-(b*x))*f x
  let p : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (d x)
  let n : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (-d x)
  let μ := m.withDensity p
  let ν := m.withDensity n
  have hd : Integrable d m := (h b (by dsimp [b]; linarith)).1
  have hp : AEMeasurable p m := hd.aemeasurable.ennreal_ofReal
  have hn : AEMeasurable n m := hd.aemeasurable.neg.ennreal_ofReal
  have hpf : ∀ᵐ x ∂m, p x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hnf : ∀ᵐ x ∂m, n x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hp_expr (s x : ℝ) :
      (p x).toReal • Real.exp (s*x) = max (Real.exp (-((b-s)*x))*f x) 0 := by
    rw [smul_eq_mul, mul_comm, show (p x).toReal = max (d x) 0 from ENNReal.toReal_ofReal',
      mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
    simp only [d, ← mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hn_expr (s x : ℝ) :
      (n x).toReal • Real.exp (s*x) = max (-(Real.exp (-((b-s)*x))*f x)) 0 := by
    rw [smul_eq_mul, mul_comm, show (n x).toReal = max (-d x) 0 from ENNReal.toReal_ofReal',
      mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero, mul_neg]
    simp only [d, ← mul_assoc, ← Real.exp_add]
    congr 4
    ring
  have hpi (s : ℝ) (hs : s < 1) : Integrable (fun x : ℝ => Real.exp (s*x)) μ := by
    rw [show μ = m.withDensity p from rfl, integrable_withDensity_iff_integrable_smul₀' hp hpf]
    simp_rw [hp_expr]
    exact (h (b-s) (by dsimp [b]; linarith)).1.pos_part
  have hni (s : ℝ) (hs : s < 1) : Integrable (fun x : ℝ => Real.exp (s*x)) ν := by
    rw [show ν = m.withDensity n from rfl, integrable_withDensity_iff_integrable_smul₀' hn hnf]
    simp_rw [hn_expr]
    exact (h (b-s) (by dsimp [b]; linarith)).1.neg_part
  have mfin : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (by simpa using hpi 0 zero_lt_one : Integrable (fun _ : ℝ => (1:ℝ)) μ)
  have nfin : IsFiniteMeasure ν := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (by simpa using hni 0 zero_lt_one : Integrable (fun _ : ℝ => (1:ℝ)) ν)
  have heq : μ = ν := by
    apply ext_of_local_mgf hpi hni
    intro s hs
    unfold mgf μ ν
    simp only [id_eq]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp hpf,
      integral_withDensity_eq_integral_toReal_smul₀ hn hnf]
    simp_rw [hp_expr, hn_expr]
    have hz := h (b-s) (by dsimp [b]; linarith)
    have hsplit (y : ℝ) : max y 0 - max (-y) 0 = y := by
      by_cases hy : 0 ≤ y <;> simp [max_eq_left, max_eq_right, hy] <;> linarith
    apply sub_eq_zero.mp
    rw [← integral_sub hz.1.pos_part hz.1.neg_part]
    simpa only [hsplit] using hz.2
  have hae : p =ᵐ[m] n := (withDensity_eq_iff_of_sigmaFinite hp hn).mp heq
  have hzero : f =ᵐ[m] 0 := by
    filter_upwards [hae] with x hx
    have hmax := congrArg ENNReal.toReal hx
    change max (d x) 0 = max (-d x) 0 at hmax
    have hd0 : d x = 0 := by
      by_cases hy : 0 ≤ d x
      · rwa [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)] at hmax
      · rw [max_eq_right (le_of_not_ge hy), max_eq_left (by linarith)] at hmax
        linarith
    exact (mul_eq_zero.mp hd0).resolve_left (Real.exp_ne_zero _)
  apply Measure.eqOn_of_ae_eq (μ := volume) (s := Ici (0:ℝ)) _ hf continuousOn_const
  · simpa only [interior_Ici, closure_Ioi] using (subset_rfl : Ici (0:ℝ) ⊆ Ici (0:ℝ))
  · rwa [← restrict_Ioi_eq_restrict_Ici] 
end ErlangScale

end

section -- ErlangMain

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace ErlangScale

theorem erlang_formula_checked
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (c l α σ : ℝ) (hl : 0 < l) (hα : 0 < α) (hσ : 0 < σ)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = c*u-l+l*α^2/(α+u)^2+σ^2*u^2/2)
    (θ : Fin 4 → ℂ) (hdist : Function.Injective θ)
    (hfactor : ∀ u : ℂ,
      ((c:ℂ)*u-(l:ℂ)-(q:ℂ)+(σ:ℂ)^2*u^2/2)*((α:ℂ)+u)^2 +
        (l:ℂ)*(α:ℂ)^2 =
      (σ:ℂ)^2/2 * ∏ j, (u-θ j)) :
    ∀ x : ℝ, 0 ≤ x →
      W x = (∑ j : Fin 4,
        ((α:ℂ)+θ j)^2 /
          ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k)) *
          Complex.exp (θ j*(x:ℂ))).re := by
  let K : ℝ := σ^2/2
  let A : ℝ := q+l+|c|+1
  let R : ℝ := max (max 1 (A/K)) (∑ j, |(θ j).re|)
  let D : Fin 4 → ℂ := fun j =>
    ((α:ℂ)+θ j)^2 / ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k))
  let F : ℝ → ℝ := fun x => (∑ j, D j * Complex.exp (θ j*(x:ℂ))).re
  have hK : 0 < K := by dsimp [K]; positivity
  have hF : Continuous F := by unfold F; fun_prop
  have hz : EqOn (fun x => W x - F x) 0 (Ici 0) := by
    apply unique_of_laplace _ (hW.2.2.1.sub hF.continuousOn) R
    intro t ht
    have h₁ : 1 < t := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ht)
    have ht0 : 0 ≤ t := by linarith
    have hₐ : A/K < t := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt ht)
    have hAt : A < K*t := by simpa only [mul_comm] using (div_lt_iff₀ hK).mp hₐ
    have hθ (j : Fin 4) : (θ j).re < t := by
      calc
        (θ j).re ≤ |(θ j).re| := le_abs_self _
        _ ≤ ∑ i, |(θ i).re| := Finset.single_le_sum (f := fun i : Fin 4 => |(θ i).re|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ R := le_max_right _ _
        _ < t := ht
    have hpos : q < X.ψ t := by
      have hnonneg : 0 ≤ l*α^2/(α+t)^2 := by positivity
      have hAt2 : A*t < K*t*t := mul_lt_mul_of_pos_right hAt (by linarith)
      have hc : 0 ≤ (c+|c|)*t := mul_nonneg (by linarith [neg_abs_le c]) ht0
      have hqlt : q+l+1 ≤ (q+l+1)*t := le_mul_of_one_le_right (by positivity) h₁.le
      rw [hψ t ht0]
      change q < c*t-l + l*α^2/(α+t)^2 + σ^2*t^2/2
      dsimp [A, K] at hAt2
      nlinarith only [hAt2, hc, hqlt, hnonneg]
    have hw := hW.2.2.2.2 t ht0 hpos
    have hFint := sumLaplace D θ t hθ
    have habs : (α:ℂ)+(t:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add, Complex.ofReal_ne_zero]
      exact (add_pos_of_pos_of_nonneg hα ht0).ne'
    have hnc (j : Fin 4) : (t:ℂ) ≠ θ j := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re] at hre
      exact (hθ j).ne hre.symm
    have hfrac := partialFractions (α:ℂ) ((σ:ℂ)^2/2) θ hdist (t:ℂ) hnc
    have hp := hfactor (t:ℂ)
    have hcψ : ((X.ψ t-q:ℝ):ℂ) =
        (c:ℂ)*(t:ℂ)-(l:ℂ)+(l:ℂ)*(α:ℂ)^2/((α:ℂ)+(t:ℂ))^2 +
          (σ:ℂ)^2*(t:ℂ)^2/2-(q:ℂ) := by
      rw [hψ t ht0]
      push_cast
      ring
    have hp' : ((X.ψ t-q:ℝ):ℂ) * ((α:ℂ)+(t:ℂ))^2 =
        (σ:ℂ)^2/2 * ∏ j, ((t:ℂ)-θ j) := by
      rw [hcψ, ← hp]
      field_simp
      <;> ring
    have hfrac' : (∑ j, D j / ((t:ℂ)-θ j)).re = (X.ψ t-q)⁻¹ := by
      change (∑ j, (((α:ℂ)+θ j)^2 /
        ((σ:ℂ)^2/2 * ∏ k ∈ Finset.univ.erase j, (θ j-θ k))) / ((t:ℂ)-θ j)).re = _
      rw [← hfrac, ← hp', mul_comm ((X.ψ t-q:ℝ):ℂ)]
      nth_rw 1 [← mul_one (((α:ℂ)+(t:ℂ))^2)]
      rw [mul_div_mul_left _ _ (pow_ne_zero 2 habs)]
      norm_cast <;> simp only [one_div]
    have hF' : ∫ x in Ioi 0, Real.exp (-(t*x)) * F x = (X.ψ t-q)⁻¹ :=
      hFint.2.trans hfrac'
    have hfsub : (fun x => Real.exp (-(t*x)) * (W x - F x)) =
        fun x => Real.exp (-(t*x)) * W x - Real.exp (-(t*x)) * F x :=
      funext fun _ => mul_sub _ _ _
    simp only [Pi.sub_apply]
    rw [hfsub]
    refine ⟨hw.1.sub hFint.1, ?_⟩
    rw [integral_sub hw.1 hFint.1, hw.2, hF', sub_self]
  intro x hx
  exact sub_eq_zero.mp (hz hx)

end ErlangScale

end

section -- ScaleBridge


open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ErlangCertificates

theorem scaleDeriv_eq_jet_of_formula (W : ℝ → ℝ) (k : ℝ) (r : Fin 4 → ℝ)
    (hW : EqOn W (jet 0 k r) (Ici 0)) : ∀ x ≥ 0, scaleDeriv W x = (jet 1 k r x : EReal) := by
  have hp (x : ℝ) (hx : 0 < x) : deriv W x = jet 1 k r x := by
    have ev : W =ᶠ[𝓝 x] jet 0 k r := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hW (mem_Ici.mpr (mem_Ioi.mp hy).le)
    exact ((jet_hasDerivAt 0 k r x).congr_of_eventuallyEq ev).deriv
  intro x hx
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [scaleDeriv, if_pos rfl, derivZeroPlus]
    have hEq : (fun y => ((deriv W y : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun y => (jet 1 k r y : EReal)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact congrArg (fun t : ℝ => (t : EReal)) (hp y hy)
    have hc : Continuous (fun y => (jet 1 k r y : EReal)) := by
      apply EReal.continuous_coe_iff.mpr
      exact expSum_continuous _ _
    have ht : Tendsto (fun y => (jet 1 k r y : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (jet 1 k r 0 : EReal)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (ht.congr' hEq.symm).liminf_eq
  · simp only [scaleDeriv, if_neg h.ne']
    rw [hp x h]

theorem scaleDeriv_eq_jet
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous] (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (W : ℝ → ℝ) (hW : IsScaleFunction X (1/10) W)
    (s k : ℝ) (hs : 0 < s) (hk : s^2/2 = k)
    (hψ : ∀ u : ℝ, 0 ≤ u → X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2)
    (r : Fin 4 → ℝ) (hr : StrictMono r) (hroot : ∀ i, quartic k (r i) = 0) :
    ∀ x ≥ 0, scaleDeriv W x = (jet 1 k r x : EReal) := by
  let θ : Fin 4 → ℂ := fun i => (r i : ℂ)
  have hθ : Function.Injective θ := fun _ _ h => hr.injective (Complex.ofReal_injective h)
  have hkC : (s:ℂ)^2/2 = (k:ℂ) := by exact_mod_cast hk
  have hnon : (k:ℂ) ≠ 0 := by
    have : k ≠ 0 := by rw [← hk]; positivity
    exact_mod_cast this
  have hrootsC (i : Fin 4) : quartic (k:ℂ) (θ i) = 0 := by
    dsimp only [θ]
    have h := congrArg (fun t : ℝ => (t : ℂ)) (hroot i)
    unfold quartic at h ⊢
    push_cast at h
    exact h
  have fac (u : ℂ) :
      (((107/5 : ℝ):ℂ)*u-(10:ℂ)-((1/10:ℝ):ℂ)+(s:ℂ)^2*u^2/2)*(1+u)^2 + 10 =
        (s:ℂ)^2/2 * ∏ j, (u-θ j) := by
    rw [show (s:ℂ)^2*u^2/2 = ((s:ℂ)^2/2)*u^2 by ring, hkC]
    push_cast
    exact quartic_factor_of_roots _ hnon θ hθ hrootsC u
  have hformula := ErlangScale.erlang_formula_checked X hX hcomplete (1/10) (by norm_num) W hW
    (107/5) 10 1 s (by norm_num) (by norm_num) hs (by intro u hu; simpa using hψ u hu)
    θ hθ (by intro u; norm_num at *; simpa using fac u)
  apply scaleDeriv_eq_jet_of_formula
  intro x hx
  rw [hformula x hx]
  simp only [Complex.re_sum, jet, expSum, pow_zero, mul_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [residue_erase]
  have he :
      ((↑(1 : ℝ) + θ i)^2 /
          ((s:ℂ)^2/2 * ∏ j ∈ Finset.univ.erase i, (θ i - θ j)) *
            Complex.exp (θ i * (x:ℂ))) =
        (((1+r i)^2 / (k * ∏ j ∈ Finset.univ.erase i, (r i - r j)) * Real.exp (r i*x) : ℝ) : ℂ) := by
    rw [hkC]
    simp only [θ, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_exp]
  rw [he, Complex.ofReal_re]

#print axioms scaleDeriv_eq_jet

end ErlangCertificates

end

section -- Bounds14


open Set
noncomputable section
namespace ErlangCertificates

set_option maxHeartbeats 1800000

def windows14 : Windows := ⟨(183 / 500 : ℝ), (367 / 1000 : ℝ), (37 / 20 : ℝ), (93 / 50 : ℝ), (1043 / 100 : ℝ), (209 / 20 : ℝ)⟩
theorem ordered14 : windows14.Ordered := by norm_num [windows14, Windows.Ordered]

private theorem cert_14_coeff_1_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) (999823352937 / 1000000000000 : ℝ) (499911681609 / 500000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 0)) (-10648963377 / 500000000 : ℝ) (-21297926753 / 1000000000 : ℝ) := bound_add hc4 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) (453601683976153 / 1000000000000 : ℝ) (453601684018749 / 1000000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 0) - (r 1)) (-4159579747 / 200000000 : ℝ) (-20797898733 / 1000000000 : ℝ) := bound_sub hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 0) - (r 2)) (-2221999839 / 100000000 : ℝ) (-5554999597 / 250000000 : ℝ) := bound_sub hc0 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 0) - (r 3)) (-11168537599 / 500000000 : ℝ) (-5584268799 / 250000000 : ℝ) := bound_sub hc0 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound ((1 : ℝ) * ((r 0) - (r 1))) (-4159579747 / 200000000 : ℝ) (-20797898733 / 1000000000 : ℝ) := bound_mul hc4 hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) (462129276321047 / 1000000000000 : ℝ) (115532319101771 / 250000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))) (-10322616398302363 / 1000000000000 : ℝ) (-10322616395456289 / 1000000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3)))) (-2529041017584079 / 250000000000 : ℝ) (-10116164067547163 / 1000000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹ (-98851699 / 1000000000000 : ℝ) (-49425849 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) (-8967859427 / 200000000000 : ℝ) (-11209824169 / 250000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) * (r 0)) (999823352937 / 1000000000000 : ℝ) (499911681609 / 500000000000 : ℝ) := bound_mul hc16 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_14_coeff_1_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) (-8406671471 / 1000000000000 : ℝ) (-4203335703 / 500000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 1)) (-25001401 / 50000000 : ℝ) (-500028019 / 1000000000 : ℝ) := bound_add hc4 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) (50005603957 / 200000000000 : ℝ) (125014010393 / 500000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 1) - (r 0)) (20797898733 / 1000000000 : ℝ) (4159579747 / 200000000 : ℝ) := bound_sub hc1 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 1) - (r 2)) (-177762457 / 125000000 : ℝ) (-711049827 / 500000000 : ℝ) := bound_sub hc1 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 1) - (r 3)) (-96198529 / 62500000 : ℝ) (-769588231 / 500000000 : ℝ) := bound_sub hc1 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 1) - (r 0)) * (1 : ℝ)) (20797898733 / 1000000000 : ℝ) (4159579747 / 200000000 : ℝ) := bound_mul hc7 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) (-29576684636567 / 1000000000000 : ℝ) (-14788342296063 / 500000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))) (22761868374099 / 500000000000 : ℝ) (9104747375151 / 200000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3)))) (22306631006617 / 500000000000 : ℝ) (69708222091 / 1562500000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹ (280185743 / 12500000000 : ℝ) (1400928719 / 62500000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) (5604342919 / 1000000000000 : ℝ) (2802171479 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) * (r 1)) (-8406671471 / 1000000000000 : ℝ) (-4203335703 / 500000000000 : ℝ) := bound_mul hc16 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_14_coeff_1_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) (3654970467 / 200000000000 : ℝ) (365497059 / 20000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 2)) (184414327 / 200000000 : ℝ) (230517909 / 250000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) (850216100071 / 1000000000000 : ℝ) (212554025479 / 250000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 2) - (r 0)) (5554999597 / 250000000 : ℝ) (2221999839 / 100000000 : ℝ) := bound_sub hc2 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 2) - (r 1)) (711049827 / 500000000 : ℝ) (177762457 / 125000000 : ℝ) := bound_sub hc2 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 2) - (r 3)) (-117076809 / 1000000000 : ℝ) (-117076807 / 1000000000 : ℝ) := bound_sub hc2 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 2) - (r 0)) * ((r 2) - (r 1))) (6319810403891 / 200000000000 : ℝ) (1579952603337 / 50000000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) (6319810403891 / 200000000000 : ℝ) (1579952603337 / 50000000000 : ℝ) := bound_mul hc10 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))) (-3699516183399 / 1000000000000 : ℝ) (-462439514333 / 125000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3)))) (-906381464933 / 250000000000 : ℝ) (-362552579237 / 100000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹ (-17238878877 / 62500000000 : ℝ) (-137911028453 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) (-58627089601 / 250000000000 : ℝ) (-57253016 / 244140625 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) * (r 2)) (3654970467 / 200000000000 : ℝ) (365497059 / 20000000000 : ℝ) := bound_mul hc16 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_14_coeff_1_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) (2143324851 / 200000000000 : ℝ) (2679156187 / 250000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 3)) (1039148443 / 1000000000 : ℝ) (259787111 / 250000000 : ℝ) := bound_add hc4 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) (1079829486589 / 1000000000000 : ℝ) (269957372167 / 250000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 3) - (r 0)) (5584268799 / 250000000 : ℝ) (11168537599 / 500000000 : ℝ) := bound_sub hc3 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 3) - (r 1)) (769588231 / 500000000 : ℝ) (96198529 / 62500000 : ℝ) := bound_sub hc3 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 3) - (r 2)) (117076807 / 1000000000 : ℝ) (117076809 / 1000000000 : ℝ) := bound_sub hc3 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 3) - (r 0)) * ((r 3) - (r 1))) (34380700371607 / 1000000000000 : ℝ) (214879377621 / 6250000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) (4025182621931 / 1000000000000 : ℝ) (1006295674071 / 250000000000 : ℝ) := bound_mul hc10 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)) (4025182621931 / 1000000000000 : ℝ) (1006295674071 / 250000000000 : ℝ) := bound_mul hc11 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ))) (986169742373 / 250000000000 : ℝ) (3944679042359 / 1000000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹ (126753024677 / 500000000000 : ℝ) (126753027019 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) (273743307121 / 1000000000000 : ℝ) (273743312707 / 1000000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) * (r 3)) (2143324851 / 200000000000 : ℝ) (2679156187 / 250000000000 : ℝ) := bound_mul hc16 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_14_coeff_2_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 0)) (-10648963377 / 500000000 : ℝ) (-21297926753 / 1000000000 : ℝ) := bound_add hc4 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) (453601683976153 / 1000000000000 : ℝ) (453601684018749 / 1000000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 0) - (r 1)) (-4159579747 / 200000000 : ℝ) (-20797898733 / 1000000000 : ℝ) := bound_sub hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 0) - (r 2)) (-2221999839 / 100000000 : ℝ) (-5554999597 / 250000000 : ℝ) := bound_sub hc0 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 0) - (r 3)) (-11168537599 / 500000000 : ℝ) (-5584268799 / 250000000 : ℝ) := bound_sub hc0 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound ((1 : ℝ) * ((r 0) - (r 1))) (-4159579747 / 200000000 : ℝ) (-20797898733 / 1000000000 : ℝ) := bound_mul hc4 hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) (462129276321047 / 1000000000000 : ℝ) (115532319101771 / 250000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))) (-10322616398302363 / 1000000000000 : ℝ) (-10322616395456289 / 1000000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3)))) (-2529041017584079 / 250000000000 : ℝ) (-10116164067547163 / 1000000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹ (-98851699 / 1000000000000 : ℝ) (-49425849 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) (-8967859427 / 200000000000 : ℝ) (-11209824169 / 250000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 0) * (r 0)) (497197537482153 / 1000000000000 : ℝ) (497197537526749 / 1000000000000 : ℝ) := bound_mul hc0 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((49 / 50 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) * ((r 0) * (r 0))) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_14_coeff_2_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 1)) (-25001401 / 50000000 : ℝ) (-500028019 / 1000000000 : ℝ) := bound_add hc4 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) (50005603957 / 200000000000 : ℝ) (125014010393 / 500000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 1) - (r 0)) (20797898733 / 1000000000 : ℝ) (4159579747 / 200000000 : ℝ) := bound_sub hc1 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 1) - (r 2)) (-177762457 / 125000000 : ℝ) (-711049827 / 500000000 : ℝ) := bound_sub hc1 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 1) - (r 3)) (-96198529 / 62500000 : ℝ) (-769588231 / 500000000 : ℝ) := bound_sub hc1 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 1) - (r 0)) * (1 : ℝ)) (20797898733 / 1000000000 : ℝ) (4159579747 / 200000000 : ℝ) := bound_mul hc7 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) (-29576684636567 / 1000000000000 : ℝ) (-14788342296063 / 500000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))) (22761868374099 / 500000000000 : ℝ) (9104747375151 / 200000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3)))) (22306631006617 / 500000000000 : ℝ) (69708222091 / 1562500000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹ (280185743 / 12500000000 : ℝ) (1400928719 / 62500000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) (5604342919 / 1000000000000 : ℝ) (2802171479 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 1) * (r 1)) (450016811557 / 200000000000 : ℝ) (1125042030393 / 500000000000 : ℝ) := bound_mul hc1 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((49 / 50 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) * ((r 1) * (r 1))) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_14_coeff_2_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 2)) (184414327 / 200000000 : ℝ) (230517909 / 250000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) (850216100071 / 1000000000000 : ℝ) (212554025479 / 250000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 2) - (r 0)) (5554999597 / 250000000 : ℝ) (2221999839 / 100000000 : ℝ) := bound_sub hc2 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 2) - (r 1)) (711049827 / 500000000 : ℝ) (177762457 / 125000000 : ℝ) := bound_sub hc2 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 2) - (r 3)) (-117076809 / 1000000000 : ℝ) (-117076807 / 1000000000 : ℝ) := bound_sub hc2 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 2) - (r 0)) * ((r 2) - (r 1))) (6319810403891 / 200000000000 : ℝ) (1579952603337 / 50000000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) (6319810403891 / 200000000000 : ℝ) (1579952603337 / 50000000000 : ℝ) := bound_mul hc10 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))) (-3699516183399 / 1000000000000 : ℝ) (-462439514333 / 125000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3)))) (-906381464933 / 250000000000 : ℝ) (-362552579237 / 100000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹ (-17238878877 / 62500000000 : ℝ) (-137911028453 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) (-58627089601 / 250000000000 : ℝ) (-57253016 / 244140625 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 2) * (r 2)) (1214565983 / 200000000000 : ℝ) (759103759 / 125000000000 : ℝ) := bound_mul hc2 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((49 / 50 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) * ((r 2) * (r 2))) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_14_coeff_2_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box14] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 3)) (1039148443 / 1000000000 : ℝ) (259787111 / 250000000 : ℝ) := bound_add hc4 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) (1079829486589 / 1000000000000 : ℝ) (269957372167 / 250000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 3) - (r 0)) (5584268799 / 250000000 : ℝ) (11168537599 / 500000000 : ℝ) := bound_sub hc3 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 3) - (r 1)) (769588231 / 500000000 : ℝ) (96198529 / 62500000 : ℝ) := bound_sub hc3 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 3) - (r 2)) (117076807 / 1000000000 : ℝ) (117076809 / 1000000000 : ℝ) := bound_sub hc3 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 3) - (r 0)) * ((r 3) - (r 1))) (34380700371607 / 1000000000000 : ℝ) (214879377621 / 6250000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) (4025182621931 / 1000000000000 : ℝ) (1006295674071 / 250000000000 : ℝ) := bound_mul hc10 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)) (4025182621931 / 1000000000000 : ℝ) (1006295674071 / 250000000000 : ℝ) := bound_mul hc11 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (49 / 50 : ℝ) (49 / 50 : ℝ) (49 / 50 : ℝ) := bound_point _
  have hc14 : Bound ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ))) (986169742373 / 250000000000 : ℝ) (3944679042359 / 1000000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹ (126753024677 / 500000000000 : ℝ) (126753027019 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) (273743307121 / 1000000000000 : ℝ) (273743312707 / 1000000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 3) * (r 3)) (1532600589 / 1000000000000 : ℝ) (383150167 / 250000000000 : ℝ) := bound_mul hc3 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((49 / 50 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) * ((r 3) * (r 3))) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_14_sign0_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (183 / 500 : ℝ)))) (-3183190389 / 500000000000 : ℝ) (-6366380689 / 1000000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (183 / 500 : ℝ) (183 / 500 : ℝ) (183 / 500 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := cert_14_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (183 / 500 : ℝ)) (-2040260297991 / 250000000000 : ℝ) (-4080520595799 / 500000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-2040260297991 / 8000000000000 : ℝ)) (774891284719 / 1000000000000 : ℝ) (774891284721 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-2040260297991 / 4000000000000 : ℝ)) (600456503133 / 1000000000000 : ℝ) (600456503137 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2040260297991 / 4000000000000 : ℝ) = (-2040260297991 / 8000000000000 : ℝ) + (-2040260297991 / 8000000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-2040260297991 / 2000000000000 : ℝ)) (180274006077 / 500000000000 : ℝ) (563356269 / 1562500000 : ℝ) := bound_exp_step (by norm_num : (-2040260297991 / 2000000000000 : ℝ) = (-2040260297991 / 4000000000000 : ℝ) + (-2040260297991 / 4000000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-2040260297991 / 1000000000000 : ℝ)) (32498717267 / 250000000000 : ℝ) (129994869073 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2040260297991 / 1000000000000 : ℝ) = (-2040260297991 / 2000000000000 : ℝ) + (-2040260297991 / 2000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-2040260297991 / 500000000000 : ℝ)) (33005207 / 1953125000 : ℝ) (8449332993 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-2040260297991 / 500000000000 : ℝ) = (-2040260297991 / 1000000000000 : ℝ) + (-2040260297991 / 1000000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-2040260297991 / 250000000000 : ℝ)) (17847807 / 62500000000 : ℝ) (285564913 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2040260297991 / 250000000000 : ℝ) = (-2040260297991 / 500000000000 : ℝ) + (-2040260297991 / 500000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-4080520595799 / 16000000000000 : ℝ)) (96861410591 / 125000000000 : ℝ) (77489128473 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-4080520595799 / 8000000000000 : ℝ)) (600456503147 / 1000000000000 : ℝ) (600456503151 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 8000000000000 : ℝ) = (-4080520595799 / 16000000000000 : ℝ) + (-4080520595799 / 16000000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-4080520595799 / 4000000000000 : ℝ)) (360548012171 / 1000000000000 : ℝ) (360548012177 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 4000000000000 : ℝ) = (-4080520595799 / 8000000000000 : ℝ) + (-4080520595799 / 8000000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-4080520595799 / 2000000000000 : ℝ)) (3249871727 / 25000000000 : ℝ) (25998973817 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 2000000000000 : ℝ) = (-4080520595799 / 4000000000000 : ℝ) + (-4080520595799 / 4000000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-4080520595799 / 1000000000000 : ℝ)) (16898665987 / 1000000000000 : ℝ) (16898665989 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 1000000000000 : ℝ) = (-4080520595799 / 2000000000000 : ℝ) + (-4080520595799 / 2000000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-4080520595799 / 500000000000 : ℝ)) (17847807 / 62500000000 : ℝ) (285564913 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 500000000000 : ℝ) = (-4080520595799 / 1000000000000 : ℝ) + (-4080520595799 / 1000000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 0) * (183 / 500 : ℝ))) (17847807 / 62500000000 : ℝ) (285564913 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (183 / 500 : ℝ)))) (-3183190389 / 500000000000 : ℝ) (-6366380689 / 1000000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_14_sign0_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (183 / 500 : ℝ)))) (3641340769 / 500000000000 : ℝ) (3641340801 / 500000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (183 / 500 : ℝ) (183 / 500 : ℝ) (183 / 500 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := cert_14_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (183 / 500 : ℝ)) (-13725256383 / 25000000000 : ℝ) (-274505127477 / 500000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-13725256383 / 50000000000 : ℝ)) (379974053741 / 500000000000 : ℝ) (189987026871 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-13725256383 / 25000000000 : ℝ)) (115504225213 / 200000000000 : ℝ) (577521126069 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-13725256383 / 25000000000 : ℝ) = (-13725256383 / 50000000000 : ℝ) + (-13725256383 / 50000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-274505127477 / 1000000000000 : ℝ)) (759948107621 / 1000000000000 : ℝ) (759948107623 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-274505127477 / 500000000000 : ℝ)) (144380281569 / 250000000000 : ℝ) (14438028157 / 25000000000 : ℝ) := bound_exp_step (by norm_num : (-274505127477 / 500000000000 : ℝ) = (-274505127477 / 1000000000000 : ℝ) + (-274505127477 / 1000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 1) * (183 / 500 : ℝ))) (115504225213 / 200000000000 : ℝ) (14438028157 / 25000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (183 / 500 : ℝ)))) (3641340769 / 500000000000 : ℝ) (3641340801 / 500000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_14_sign0_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (183 / 500 : ℝ)))) (-86505281 / 62500000000 : ℝ) (-346021107 / 250000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (183 / 500 : ℝ) (183 / 500 : ℝ) (183 / 500 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := cert_14_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (183 / 500 : ℝ)) (-2852178159 / 100000000000 : ℝ) (-3565222653 / 125000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-2852178159 / 100000000000 : ℝ)) (971881124799 / 1000000000000 : ℝ) (607425703 / 625000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-3565222653 / 125000000000 : ℝ)) (194376225031 / 200000000000 : ℝ) (242970281289 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (183 / 500 : ℝ))) (971881124799 / 1000000000000 : ℝ) (242970281289 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (183 / 500 : ℝ)))) (-86505281 / 62500000000 : ℝ) (-346021107 / 250000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_14_sign0_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (183 / 500 : ℝ)))) (10639843 / 25000000000 : ℝ) (425593753 / 1000000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (183 / 500 : ℝ) (183 / 500 : ℝ) (183 / 500 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := cert_14_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (183 / 500 : ℝ)) (7164165069 / 500000000000 : ℝ) (1791041313 / 125000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (7164165069 / 500000000000 : ℝ)) (1014431472691 / 1000000000000 : ℝ) (253607868173 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (1791041313 / 125000000000 : ℝ)) (507215736531 / 500000000000 : ℝ) (1014431473063 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (183 / 500 : ℝ))) (1014431472691 / 1000000000000 : ℝ) (1014431473063 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (183 / 500 : ℝ)))) (10639843 / 25000000000 : ℝ) (425593753 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_sign0 (r : Fin 4 → ℝ) (inside : box14.Inside r) : jet 2 (49 / 50 : ℝ) r (183 / 500 : ℝ) < (0 : ℝ) := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (183 / 500 : ℝ)))) (-3183190389 / 500000000000 : ℝ) (-6366380689 / 1000000000000 : ℝ) := cert_14_sign0_term_0 r inside
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (183 / 500 : ℝ)))) (3641340769 / 500000000000 : ℝ) (3641340801 / 500000000000 : ℝ) := cert_14_sign0_term_1 r inside
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (183 / 500 : ℝ)))) (-86505281 / 62500000000 : ℝ) (-346021107 / 250000000000 : ℝ) := cert_14_sign0_term_2 r inside
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (183 / 500 : ℝ)))) (10639843 / 25000000000 : ℝ) (425593753 / 1000000000000 : ℝ) := cert_14_sign0_term_3 r inside
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (183 / 500 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (183 / 500 : ℝ))))) (22907519 / 25000000000 : ℝ) (916300913 / 1000000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (183 / 500 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (183 / 500 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (183 / 500 : ℝ))))) (-58472967 / 125000000000 : ℝ) (-93556703 / 200000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (183 / 500 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (183 / 500 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (183 / 500 : ℝ))))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (183 / 500 : ℝ))))) (-659219 / 15625000000 : ℝ) (-21094881 / 500000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (49 / 50 : ℝ) r (183 / 500 : ℝ)) (-659219 / 15625000000 : ℝ) (-21094881 / 500000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

private theorem cert_14_sign1_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (367 / 1000 : ℝ)))) (-3112997333 / 500000000000 : ℝ) (-1556498639 / 250000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (367 / 1000 : ℝ) (367 / 1000 : ℝ) (367 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := cert_14_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (367 / 1000 : ℝ)) (-4091669559359 / 500000000000 : ℝ) (-8183339118351 / 1000000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-4091669559359 / 16000000000000 : ℝ)) (387175760319 / 500000000000 : ℝ) (1209924251 / 1562500000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-4091669559359 / 8000000000000 : ℝ)) (299810138757 / 500000000000 : ℝ) (299810138759 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 8000000000000 : ℝ) = (-4091669559359 / 16000000000000 : ℝ) + (-4091669559359 / 16000000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-4091669559359 / 4000000000000 : ℝ)) (71908895441 / 200000000000 : ℝ) (359544477211 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 4000000000000 : ℝ) = (-4091669559359 / 8000000000000 : ℝ) + (-4091669559359 / 8000000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-4091669559359 / 2000000000000 : ℝ)) (8079514443 / 62500000000 : ℝ) (129272231093 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 2000000000000 : ℝ) = (-4091669559359 / 4000000000000 : ℝ) + (-4091669559359 / 4000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-4091669559359 / 1000000000000 : ℝ)) (1671130973 / 100000000000 : ℝ) (4177827433 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 1000000000000 : ℝ) = (-4091669559359 / 2000000000000 : ℝ) + (-4091669559359 / 2000000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-4091669559359 / 500000000000 : ℝ)) (8727121 / 31250000000 : ℝ) (279267873 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 500000000000 : ℝ) = (-4091669559359 / 1000000000000 : ℝ) + (-4091669559359 / 1000000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-8183339118351 / 32000000000000 : ℝ)) (774351520647 / 1000000000000 : ℝ) (96793940081 / 125000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-8183339118351 / 16000000000000 : ℝ)) (74952534691 / 125000000000 : ℝ) (59962027753 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-8183339118351 / 16000000000000 : ℝ) = (-8183339118351 / 32000000000000 : ℝ) + (-8183339118351 / 32000000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-8183339118351 / 8000000000000 : ℝ)) (179772238611 / 500000000000 : ℝ) (179772238613 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-8183339118351 / 8000000000000 : ℝ) = (-8183339118351 / 16000000000000 : ℝ) + (-8183339118351 / 16000000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-8183339118351 / 4000000000000 : ℝ)) (1292722311 / 10000000000 : ℝ) (2019878611 / 15625000000 : ℝ) := bound_exp_step (by norm_num : (-8183339118351 / 4000000000000 : ℝ) = (-8183339118351 / 8000000000000 : ℝ) + (-8183339118351 / 8000000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-8183339118351 / 2000000000000 : ℝ)) (16711309733 / 1000000000000 : ℝ) (3342261947 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-8183339118351 / 2000000000000 : ℝ) = (-8183339118351 / 4000000000000 : ℝ) + (-8183339118351 / 4000000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-8183339118351 / 1000000000000 : ℝ)) (8727121 / 31250000000 : ℝ) (139633937 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-8183339118351 / 1000000000000 : ℝ) = (-8183339118351 / 2000000000000 : ℝ) + (-8183339118351 / 2000000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 0) * (367 / 1000 : ℝ))) (8727121 / 31250000000 : ℝ) (139633937 / 500000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (367 / 1000 : ℝ)))) (-3112997333 / 500000000000 : ℝ) (-1556498639 / 250000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_14_sign1_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (367 / 1000 : ℝ)))) (7271765501 / 1000000000000 : ℝ) (1454353113 / 200000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (367 / 1000 : ℝ) (367 / 1000 : ℝ) (367 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := cert_14_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (367 / 1000 : ℝ)) (-27525514167 / 50000000000 : ℝ) (-550510282973 / 1000000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-27525514167 / 100000000000 : ℝ)) (189844587361 / 250000000000 : ℝ) (379689174723 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-27525514167 / 50000000000 : ℝ)) (144163869401 / 250000000000 : ℝ) (72081934701 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-27525514167 / 50000000000 : ℝ) = (-27525514167 / 100000000000 : ℝ) + (-27525514167 / 100000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-550510282973 / 2000000000000 : ℝ)) (759378349583 / 1000000000000 : ℝ) (379689174793 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-550510282973 / 1000000000000 : ℝ)) (115331095563 / 200000000000 : ℝ) (28832773891 / 50000000000 : ℝ) := bound_exp_step (by norm_num : (-550510282973 / 1000000000000 : ℝ) = (-550510282973 / 2000000000000 : ℝ) + (-550510282973 / 2000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 1) * (367 / 1000 : ℝ))) (144163869401 / 250000000000 : ℝ) (28832773891 / 50000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (367 / 1000 : ℝ)))) (7271765501 / 1000000000000 : ℝ) (1454353113 / 200000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_14_sign1_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (367 / 1000 : ℝ)))) (-1383976641 / 1000000000000 : ℝ) (-1383976573 / 1000000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (367 / 1000 : ℝ) (367 / 1000 : ℝ) (367 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := cert_14_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (367 / 1000 : ℝ)) (-5719941991 / 200000000000 : ℝ) (-7149927397 / 250000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-5719941991 / 200000000000 : ℝ)) (971805390643 / 1000000000000 : ℝ) (242951347661 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-7149927397 / 250000000000 : ℝ)) (971805390999 / 1000000000000 : ℝ) (971805391 / 1000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (367 / 1000 : ℝ))) (971805390643 / 1000000000000 : ℝ) (971805391 / 1000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (367 / 1000 : ℝ)))) (-1383976641 / 1000000000000 : ℝ) (-1383976573 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_14_sign1_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (367 / 1000 : ℝ)))) (212805191 / 500000000000 : ℝ) (85122083 / 200000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (367 / 1000 : ℝ) (367 / 1000 : ℝ) (367 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := cert_14_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (367 / 1000 : ℝ)) (14367478581 / 1000000000000 : ℝ) (3591869737 / 250000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (14367478581 / 1000000000000 : ℝ)) (1014471186881 / 1000000000000 : ℝ) (507235593441 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (3591869737 / 250000000000 : ℝ)) (507235593627 / 500000000000 : ℝ) (202894237451 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (367 / 1000 : ℝ))) (1014471186881 / 1000000000000 : ℝ) (202894237451 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (367 / 1000 : ℝ)))) (212805191 / 500000000000 : ℝ) (85122083 / 200000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_sign1 (r : Fin 4 → ℝ) (inside : box14.Inside r) : (0 : ℝ) < jet 2 (49 / 50 : ℝ) r (367 / 1000 : ℝ) := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (367 / 1000 : ℝ)))) (-3112997333 / 500000000000 : ℝ) (-1556498639 / 250000000000 : ℝ) := cert_14_sign1_term_0 r inside
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (367 / 1000 : ℝ)))) (7271765501 / 1000000000000 : ℝ) (1454353113 / 200000000000 : ℝ) := cert_14_sign1_term_1 r inside
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (367 / 1000 : ℝ)))) (-1383976641 / 1000000000000 : ℝ) (-1383976573 / 1000000000000 : ℝ) := cert_14_sign1_term_2 r inside
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (367 / 1000 : ℝ)))) (212805191 / 500000000000 : ℝ) (85122083 / 200000000000 : ℝ) := cert_14_sign1_term_3 r inside
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (367 / 1000 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (367 / 1000 : ℝ))))) (209154167 / 200000000000 : ℝ) (1045771009 / 1000000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (367 / 1000 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (367 / 1000 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (367 / 1000 : ℝ))))) (-169102903 / 500000000000 : ℝ) (-84551391 / 250000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (367 / 1000 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (367 / 1000 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (367 / 1000 : ℝ))))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (367 / 1000 : ℝ))))) (2731393 / 31250000000 : ℝ) (87404851 / 1000000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (49 / 50 : ℝ) r (367 / 1000 : ℝ)) (2731393 / 31250000000 : ℝ) (87404851 / 1000000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (0 : ℝ) < (2731393 / 31250000000 : ℝ)).trans_le value.1

private theorem cert_14_sign2_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (37 / 20 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (37 / 20 : ℝ) (37 / 20 : ℝ) (37 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := cert_14_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (37 / 20 : ℝ)) (-412511644949 / 10000000000 : ℝ) (-825023289861 / 20000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-412511644949 / 1280000000000 : ℝ)) (181124781671 / 250000000000 : ℝ) (724499126693 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-412511644949 / 640000000000 : ℝ)) (104979796913 / 200000000000 : ℝ) (524898984579 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-412511644949 / 640000000000 : ℝ) = (-412511644949 / 1280000000000 : ℝ) + (-412511644949 / 1280000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-412511644949 / 320000000000 : ℝ)) (275518943997 / 1000000000000 : ℝ) (275518944013 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-412511644949 / 320000000000 : ℝ) = (-412511644949 / 640000000000 : ℝ) + (-412511644949 / 640000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-412511644949 / 160000000000 : ℝ)) (75910688501 / 1000000000000 : ℝ) (75910688511 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-412511644949 / 160000000000 : ℝ) = (-412511644949 / 320000000000 : ℝ) + (-412511644949 / 320000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-412511644949 / 80000000000 : ℝ)) (1440608157 / 250000000000 : ℝ) (5762432631 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-412511644949 / 80000000000 : ℝ) = (-412511644949 / 160000000000 : ℝ) + (-412511644949 / 160000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-412511644949 / 40000000000 : ℝ)) (33205629 / 1000000000000 : ℝ) (3320563 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-412511644949 / 40000000000 : ℝ) = (-412511644949 / 80000000000 : ℝ) + (-412511644949 / 80000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-412511644949 / 20000000000 : ℝ)) (551 / 500000000000 : ℝ) (1103 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-412511644949 / 20000000000 : ℝ) = (-412511644949 / 40000000000 : ℝ) + (-412511644949 / 40000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-412511644949 / 10000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-412511644949 / 10000000000 : ℝ) = (-412511644949 / 20000000000 : ℝ) + (-412511644949 / 20000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-825023289861 / 2560000000000 : ℝ)) (144899825339 / 200000000000 : ℝ) (724499126703 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc13 : Bound (Real.exp (-825023289861 / 1280000000000 : ℝ)) (524898984581 / 1000000000000 : ℝ) (262449492297 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-825023289861 / 1280000000000 : ℝ) = (-825023289861 / 2560000000000 : ℝ) + (-825023289861 / 2560000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-825023289861 / 640000000000 : ℝ)) (137759472007 / 500000000000 : ℝ) (68879736007 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-825023289861 / 640000000000 : ℝ) = (-825023289861 / 1280000000000 : ℝ) + (-825023289861 / 1280000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-825023289861 / 320000000000 : ℝ)) (7591068851 / 100000000000 : ℝ) (75910688519 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-825023289861 / 320000000000 : ℝ) = (-825023289861 / 640000000000 : ℝ) + (-825023289861 / 640000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-825023289861 / 160000000000 : ℝ)) (576243263 / 100000000000 : ℝ) (720304079 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-825023289861 / 160000000000 : ℝ) = (-825023289861 / 320000000000 : ℝ) + (-825023289861 / 320000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-825023289861 / 80000000000 : ℝ)) (33205629 / 1000000000000 : ℝ) (3320563 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-825023289861 / 80000000000 : ℝ) = (-825023289861 / 160000000000 : ℝ) + (-825023289861 / 160000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-825023289861 / 40000000000 : ℝ)) (551 / 500000000000 : ℝ) (1103 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-825023289861 / 40000000000 : ℝ) = (-825023289861 / 80000000000 : ℝ) + (-825023289861 / 80000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-825023289861 / 20000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-825023289861 / 20000000000 : ℝ) = (-825023289861 / 40000000000 : ℝ) + (-825023289861 / 40000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp ((r 0) * (37 / 20 : ℝ))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc11 hc19
  have hc21 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (37 / 20 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := bound_mul hc2 hc20 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc21

private theorem cert_14_sign2_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (37 / 20 : ℝ)))) (31448051 / 40000000000 : ℝ) (196550321 / 250000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (37 / 20 : ℝ) (37 / 20 : ℝ) (37 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := cert_14_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (37 / 20 : ℝ)) (-2775051837 / 1000000000 : ℝ) (-55501036703 / 20000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-2775051837 / 8000000000 : ℝ)) (17672227601 / 25000000000 : ℝ) (88361138007 / 125000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-2775051837 / 4000000000 : ℝ)) (49969220541 / 100000000000 : ℝ) (249846102717 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-2775051837 / 4000000000 : ℝ) = (-2775051837 / 8000000000 : ℝ) + (-2775051837 / 8000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-2775051837 / 2000000000 : ℝ)) (249692300147 / 1000000000000 : ℝ) (62423075043 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-2775051837 / 2000000000 : ℝ) = (-2775051837 / 4000000000 : ℝ) + (-2775051837 / 4000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-2775051837 / 1000000000 : ℝ)) (3896640297 / 62500000000 : ℝ) (31173122383 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-2775051837 / 1000000000 : ℝ) = (-2775051837 / 2000000000 : ℝ) + (-2775051837 / 2000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-55501036703 / 160000000000 : ℝ)) (706889104203 / 1000000000000 : ℝ) (35344455211 / 50000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc9 : Bound (Real.exp (-55501036703 / 80000000000 : ℝ)) (12492305141 / 25000000000 : ℝ) (99938441133 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-55501036703 / 80000000000 : ℝ) = (-55501036703 / 160000000000 : ℝ) + (-55501036703 / 160000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-55501036703 / 40000000000 : ℝ)) (249692300377 / 1000000000000 : ℝ) (249692300403 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-55501036703 / 40000000000 : ℝ) = (-55501036703 / 80000000000 : ℝ) + (-55501036703 / 80000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-55501036703 / 20000000000 : ℝ)) (62346244867 / 1000000000000 : ℝ) (62346244881 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-55501036703 / 20000000000 : ℝ) = (-55501036703 / 40000000000 : ℝ) + (-55501036703 / 40000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp ((r 1) * (37 / 20 : ℝ))) (3896640297 / 62500000000 : ℝ) (62346244881 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc7 hc11
  have hc13 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (37 / 20 : ℝ)))) (31448051 / 40000000000 : ℝ) (196550321 / 250000000000 : ℝ) := bound_mul hc2 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc13

private theorem cert_14_sign2_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (37 / 20 : ℝ)))) (-123292971 / 100000000000 : ℝ) (-77058103 / 62500000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (37 / 20 : ℝ) (37 / 20 : ℝ) (37 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := cert_14_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (37 / 20 : ℝ)) (-576669901 / 4000000000 : ℝ) (-720837367 / 5000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-576669901 / 4000000000 : ℝ)) (432871372717 / 500000000000 : ℝ) (173148549087 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-720837367 / 5000000000 : ℝ)) (216435686759 / 250000000000 : ℝ) (865742747037 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (37 / 20 : ℝ))) (432871372717 / 500000000000 : ℝ) (865742747037 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (37 / 20 : ℝ)))) (-123292971 / 100000000000 : ℝ) (-77058103 / 62500000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_14_sign2_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (37 / 20 : ℝ)))) (451051477 / 1000000000000 : ℝ) (56381439 / 125000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (37 / 20 : ℝ) (37 / 20 : ℝ) (37 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := cert_14_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (37 / 20 : ℝ)) (1448492391 / 20000000000 : ℝ) (362123107 / 5000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (1448492391 / 20000000000 : ℝ)) (1075111760627 / 1000000000000 : ℝ) (268777940157 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (362123107 / 5000000000 : ℝ)) (134388970327 / 125000000000 : ℝ) (1075111762617 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (37 / 20 : ℝ))) (1075111760627 / 1000000000000 : ℝ) (1075111762617 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (37 / 20 : ℝ)))) (451051477 / 1000000000000 : ℝ) (56381439 / 125000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_sign2 (r : Fin 4 → ℝ) (inside : box14.Inside r) : (0 : ℝ) < jet 2 (49 / 50 : ℝ) r (37 / 20 : ℝ) := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (37 / 20 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := cert_14_sign2_term_0 r inside
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (37 / 20 : ℝ)))) (31448051 / 40000000000 : ℝ) (196550321 / 250000000000 : ℝ) := cert_14_sign2_term_1 r inside
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (37 / 20 : ℝ)))) (-123292971 / 100000000000 : ℝ) (-77058103 / 62500000000 : ℝ) := cert_14_sign2_term_2 r inside
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (37 / 20 : ℝ)))) (451051477 / 1000000000000 : ℝ) (56381439 / 125000000000 : ℝ) := cert_14_sign2_term_3 r inside
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (37 / 20 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (37 / 20 : ℝ))))) (196550313 / 250000000000 : ℝ) (196550321 / 250000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (37 / 20 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (37 / 20 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (37 / 20 : ℝ))))) (-223364229 / 500000000000 : ℝ) (-111682091 / 250000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (37 / 20 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (37 / 20 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (37 / 20 : ℝ))))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (37 / 20 : ℝ))))) (4323019 / 1000000000000 : ℝ) (1080787 / 250000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (49 / 50 : ℝ) r (37 / 20 : ℝ)) (4323019 / 1000000000000 : ℝ) (1080787 / 250000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (0 : ℝ) < (4323019 / 1000000000000 : ℝ)).trans_le value.1

private theorem cert_14_sign3_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (93 / 50 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (93 / 50 : ℝ) (93 / 50 : ℝ) (93 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := cert_14_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (93 / 50 : ℝ)) (-1036853594061 / 25000000000 : ℝ) (-2073707188029 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1036853594061 / 3200000000000 : ℝ)) (361619064687 / 500000000000 : ℝ) (723238129383 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-1036853594061 / 1600000000000 : ℝ)) (26153669589 / 50000000000 : ℝ) (261536695897 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-1036853594061 / 1600000000000 : ℝ) = (-1036853594061 / 3200000000000 : ℝ) + (-1036853594061 / 3200000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-1036853594061 / 800000000000 : ℝ)) (68401443297 / 250000000000 : ℝ) (273605773203 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1036853594061 / 800000000000 : ℝ) = (-1036853594061 / 1600000000000 : ℝ) + (-1036853594061 / 1600000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-1036853594061 / 400000000000 : ℝ)) (74860119121 / 1000000000000 : ℝ) (74860119131 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1036853594061 / 400000000000 : ℝ) = (-1036853594061 / 800000000000 : ℝ) + (-1036853594061 / 800000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-1036853594061 / 200000000000 : ℝ)) (2802018717 / 500000000000 : ℝ) (5604037437 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1036853594061 / 200000000000 : ℝ) = (-1036853594061 / 400000000000 : ℝ) + (-1036853594061 / 400000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-1036853594061 / 100000000000 : ℝ)) (6281047 / 200000000000 : ℝ) (7851309 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1036853594061 / 100000000000 : ℝ) = (-1036853594061 / 200000000000 : ℝ) + (-1036853594061 / 200000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-1036853594061 / 50000000000 : ℝ)) (493 / 500000000000 : ℝ) (987 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1036853594061 / 50000000000 : ℝ) = (-1036853594061 / 100000000000 : ℝ) + (-1036853594061 / 100000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-1036853594061 / 25000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1036853594061 / 25000000000 : ℝ) = (-1036853594061 / 50000000000 : ℝ) + (-1036853594061 / 50000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-2073707188029 / 6400000000000 : ℝ)) (144647625877 / 200000000000 : ℝ) (723238129393 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc13 : Bound (Real.exp (-2073707188029 / 3200000000000 : ℝ)) (130768347949 / 250000000000 : ℝ) (8173021747 / 15625000000 : ℝ) := bound_exp_step (by norm_num : (-2073707188029 / 3200000000000 : ℝ) = (-2073707188029 / 6400000000000 : ℝ) + (-2073707188029 / 6400000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-2073707188029 / 1600000000000 : ℝ)) (68401443301 / 250000000000 : ℝ) (136802886609 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-2073707188029 / 1600000000000 : ℝ) = (-2073707188029 / 3200000000000 : ℝ) + (-2073707188029 / 3200000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-2073707188029 / 800000000000 : ℝ)) (7486011913 / 100000000000 : ℝ) (74860119139 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2073707188029 / 800000000000 : ℝ) = (-2073707188029 / 1600000000000 : ℝ) + (-2073707188029 / 1600000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-2073707188029 / 400000000000 : ℝ)) (1401009359 / 250000000000 : ℝ) (2802018719 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-2073707188029 / 400000000000 : ℝ) = (-2073707188029 / 800000000000 : ℝ) + (-2073707188029 / 800000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-2073707188029 / 200000000000 : ℝ)) (6281047 / 200000000000 : ℝ) (7851309 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-2073707188029 / 200000000000 : ℝ) = (-2073707188029 / 400000000000 : ℝ) + (-2073707188029 / 400000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-2073707188029 / 100000000000 : ℝ)) (493 / 500000000000 : ℝ) (987 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2073707188029 / 100000000000 : ℝ) = (-2073707188029 / 200000000000 : ℝ) + (-2073707188029 / 200000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-2073707188029 / 50000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2073707188029 / 50000000000 : ℝ) = (-2073707188029 / 100000000000 : ℝ) + (-2073707188029 / 100000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp ((r 0) * (93 / 50 : ℝ))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc11 hc19
  have hc21 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (93 / 50 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := bound_mul hc2 hc20 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc21

private theorem cert_14_sign3_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (93 / 50 : ℝ)))) (154899209 / 200000000000 : ℝ) (387248027 / 500000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (93 / 50 : ℝ) (93 / 50 : ℝ) (93 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := cert_14_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (93 / 50 : ℝ)) (-6975130293 / 2500000000 : ℝ) (-139502605767 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-6975130293 / 20000000000 : ℝ)) (705564904059 / 1000000000000 : ℝ) (176391226019 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-6975130293 / 10000000000 : ℝ)) (497821833839 / 1000000000000 : ℝ) (62227729233 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-6975130293 / 10000000000 : ℝ) = (-6975130293 / 20000000000 : ℝ) + (-6975130293 / 20000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-6975130293 / 5000000000 : ℝ)) (123913289123 / 500000000000 : ℝ) (7744580571 / 31250000000 : ℝ) := bound_exp_step (by norm_num : (-6975130293 / 5000000000 : ℝ) = (-6975130293 / 10000000000 : ℝ) + (-6975130293 / 10000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-6975130293 / 2500000000 : ℝ)) (12283602577 / 200000000000 : ℝ) (61418012899 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-6975130293 / 2500000000 : ℝ) = (-6975130293 / 5000000000 : ℝ) + (-6975130293 / 5000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-139502605767 / 400000000000 : ℝ)) (705564904223 / 1000000000000 : ℝ) (8819561303 / 12500000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc9 : Bound (Real.exp (-139502605767 / 200000000000 : ℝ)) (497821834071 / 1000000000000 : ℝ) (31113864631 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-139502605767 / 200000000000 : ℝ) = (-139502605767 / 400000000000 : ℝ) + (-139502605767 / 400000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-139502605767 / 100000000000 : ℝ)) (247826578477 / 1000000000000 : ℝ) (247826578503 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-139502605767 / 100000000000 : ℝ) = (-139502605767 / 200000000000 : ℝ) + (-139502605767 / 200000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-139502605767 / 50000000000 : ℝ)) (61418012999 / 1000000000000 : ℝ) (61418013013 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-139502605767 / 50000000000 : ℝ) = (-139502605767 / 100000000000 : ℝ) + (-139502605767 / 100000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp ((r 1) * (93 / 50 : ℝ))) (12283602577 / 200000000000 : ℝ) (61418013013 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc7 hc11
  have hc13 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (93 / 50 : ℝ)))) (154899209 / 200000000000 : ℝ) (387248027 / 500000000000 : ℝ) := bound_mul hc2 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc13

private theorem cert_14_sign3_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (93 / 50 : ℝ)))) (-615984641 / 500000000000 : ℝ) (-61598461 / 50000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (93 / 50 : ℝ) (93 / 50 : ℝ) (93 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := cert_14_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (93 / 50 : ℝ)) (-1449467589 / 10000000000 : ℝ) (-1811834463 / 12500000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1449467589 / 10000000000 : ℝ)) (34602733963 / 40000000000 : ℝ) (216267087269 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-1811834463 / 12500000000 : ℝ)) (216267087671 / 250000000000 : ℝ) (173013670137 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (93 / 50 : ℝ))) (34602733963 / 40000000000 : ℝ) (173013670137 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (93 / 50 : ℝ)))) (-615984641 / 500000000000 : ℝ) (-61598461 / 50000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_14_sign3_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (93 / 50 : ℝ)))) (451228091 / 1000000000000 : ℝ) (225614063 / 500000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (93 / 50 : ℝ) (93 / 50 : ℝ) (93 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := cert_14_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (93 / 50 : ℝ)) (3640805199 / 50000000000 : ℝ) (910201323 / 12500000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (3640805199 / 50000000000 : ℝ)) (537766366269 / 500000000000 : ℝ) (1075532732539 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (910201323 / 12500000000 : ℝ)) (1075532734539 / 1000000000000 : ℝ) (53776636727 / 50000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (93 / 50 : ℝ))) (537766366269 / 500000000000 : ℝ) (53776636727 / 50000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (93 / 50 : ℝ)))) (451228091 / 1000000000000 : ℝ) (225614063 / 500000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_sign3 (r : Fin 4 → ℝ) (inside : box14.Inside r) : jet 2 (49 / 50 : ℝ) r (93 / 50 : ℝ) < (0 : ℝ) := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (93 / 50 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := cert_14_sign3_term_0 r inside
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (93 / 50 : ℝ)))) (154899209 / 200000000000 : ℝ) (387248027 / 500000000000 : ℝ) := cert_14_sign3_term_1 r inside
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (93 / 50 : ℝ)))) (-615984641 / 500000000000 : ℝ) (-61598461 / 50000000000 : ℝ) := cert_14_sign3_term_2 r inside
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (93 / 50 : ℝ)))) (451228091 / 1000000000000 : ℝ) (225614063 / 500000000000 : ℝ) := cert_14_sign3_term_3 r inside
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (93 / 50 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (93 / 50 : ℝ))))) (387248011 / 500000000000 : ℝ) (387248027 / 500000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (93 / 50 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (93 / 50 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (93 / 50 : ℝ))))) (-22873663 / 50000000000 : ℝ) (-228736583 / 500000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (93 / 50 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (93 / 50 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (93 / 50 : ℝ))))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (93 / 50 : ℝ))))) (-6245169 / 1000000000000 : ℝ) (-78063 / 12500000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (49 / 50 : ℝ) r (93 / 50 : ℝ)) (-6245169 / 1000000000000 : ℝ) (-78063 / 12500000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

private theorem cert_14_sign4_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1043 / 100 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (1043 / 100 : ℝ) (1043 / 100 : ℝ) (1043 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := cert_14_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (1043 / 100 : ℝ)) (-11628368802211 / 50000000000 : ℝ) (-23256737603379 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-11628368802211 / 25600000000000 : ℝ)) (634934676731 / 1000000000000 : ℝ) (317467338479 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-11628368802211 / 12800000000000 : ℝ)) (80628408743 / 200000000000 : ℝ) (100785511001 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 12800000000000 : ℝ) = (-11628368802211 / 25600000000000 : ℝ) + (-11628368802211 / 25600000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-11628368802211 / 6400000000000 : ℝ)) (16252350741 / 100000000000 : ℝ) (40630876911 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 6400000000000 : ℝ) = (-11628368802211 / 12800000000000 : ℝ) + (-11628368802211 / 12800000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-11628368802211 / 3200000000000 : ℝ)) (1320694523 / 50000000000 : ℝ) (26413890537 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 3200000000000 : ℝ) = (-11628368802211 / 6400000000000 : ℝ) + (-11628368802211 / 6400000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-11628368802211 / 1600000000000 : ℝ)) (697693609 / 1000000000000 : ℝ) (348846807 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 1600000000000 : ℝ) = (-11628368802211 / 3200000000000 : ℝ) + (-11628368802211 / 3200000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-11628368802211 / 800000000000 : ℝ)) (60847 / 125000000000 : ℝ) (486777 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 800000000000 : ℝ) = (-11628368802211 / 1600000000000 : ℝ) + (-11628368802211 / 1600000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-11628368802211 / 400000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 400000000000 : ℝ) = (-11628368802211 / 800000000000 : ℝ) + (-11628368802211 / 800000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-11628368802211 / 200000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 200000000000 : ℝ) = (-11628368802211 / 400000000000 : ℝ) + (-11628368802211 / 400000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-11628368802211 / 100000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 100000000000 : ℝ) = (-11628368802211 / 200000000000 : ℝ) + (-11628368802211 / 200000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-11628368802211 / 50000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11628368802211 / 50000000000 : ℝ) = (-11628368802211 / 100000000000 : ℝ) + (-11628368802211 / 100000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-23256737603379 / 51200000000000 : ℝ)) (634934676743 / 1000000000000 : ℝ) (634934676971 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc15 : Bound (Real.exp (-23256737603379 / 25600000000000 : ℝ)) (40314204373 / 100000000000 : ℝ) (403142044021 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 25600000000000 : ℝ) = (-23256737603379 / 51200000000000 : ℝ) + (-23256737603379 / 51200000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-23256737603379 / 12800000000000 : ℝ)) (81261753711 / 500000000000 : ℝ) (81261753829 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 12800000000000 : ℝ) = (-23256737603379 / 25600000000000 : ℝ) + (-23256737603379 / 25600000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-23256737603379 / 6400000000000 : ℝ)) (825434077 / 31250000000 : ℝ) (13206945271 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 6400000000000 : ℝ) = (-23256737603379 / 12800000000000 : ℝ) + (-23256737603379 / 12800000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-23256737603379 / 3200000000000 : ℝ)) (697693609 / 1000000000000 : ℝ) (348846807 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 3200000000000 : ℝ) = (-23256737603379 / 6400000000000 : ℝ) + (-23256737603379 / 6400000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-23256737603379 / 1600000000000 : ℝ)) (60847 / 125000000000 : ℝ) (486777 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 1600000000000 : ℝ) = (-23256737603379 / 3200000000000 : ℝ) + (-23256737603379 / 3200000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp (-23256737603379 / 800000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 800000000000 : ℝ) = (-23256737603379 / 1600000000000 : ℝ) + (-23256737603379 / 1600000000000 : ℝ)) hc19 (by norm_num [min_def]) (by norm_num [max_def])
  have hc21 : Bound (Real.exp (-23256737603379 / 400000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 400000000000 : ℝ) = (-23256737603379 / 800000000000 : ℝ) + (-23256737603379 / 800000000000 : ℝ)) hc20 (by norm_num [min_def]) (by norm_num [max_def])
  have hc22 : Bound (Real.exp (-23256737603379 / 200000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 200000000000 : ℝ) = (-23256737603379 / 400000000000 : ℝ) + (-23256737603379 / 400000000000 : ℝ)) hc21 (by norm_num [min_def]) (by norm_num [max_def])
  have hc23 : Bound (Real.exp (-23256737603379 / 100000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 100000000000 : ℝ) = (-23256737603379 / 200000000000 : ℝ) + (-23256737603379 / 200000000000 : ℝ)) hc22 (by norm_num [min_def]) (by norm_num [max_def])
  have hc24 : Bound (Real.exp ((r 0) * (1043 / 100 : ℝ))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc13 hc23
  have hc25 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1043 / 100 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := bound_mul hc2 hc24 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc25

private theorem cert_14_sign4_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1043 / 100 : ℝ)))) (2023 / 1000000000000 : ℝ) (253 / 125000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (1043 / 100 : ℝ) (1043 / 100 : ℝ) (1043 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := cert_14_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (1043 / 100 : ℝ)) (-78226461243 / 5000000000 : ℝ) (-1564529223817 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-78226461243 / 160000000000 : ℝ)) (3833070121 / 6250000000 : ℝ) (122658243967 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-78226461243 / 80000000000 : ℝ)) (5876970621 / 15625000000 : ℝ) (376126120327 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-78226461243 / 80000000000 : ℝ) = (-78226461243 / 160000000000 : ℝ) + (-78226461243 / 160000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-78226461243 / 40000000000 : ℝ)) (141470857953 / 1000000000000 : ℝ) (141470858393 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-78226461243 / 40000000000 : ℝ) = (-78226461243 / 80000000000 : ℝ) + (-78226461243 / 80000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-78226461243 / 20000000000 : ℝ)) (20014003649 / 1000000000000 : ℝ) (800560151 / 40000000000 : ℝ) := bound_exp_step (by norm_num : (-78226461243 / 20000000000 : ℝ) = (-78226461243 / 40000000000 : ℝ) + (-78226461243 / 40000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-78226461243 / 10000000000 : ℝ)) (200280171 / 500000000000 : ℝ) (100140087 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-78226461243 / 10000000000 : ℝ) = (-78226461243 / 20000000000 : ℝ) + (-78226461243 / 20000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-78226461243 / 5000000000 : ℝ)) (2507 / 15625000000 : ℝ) (160449 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-78226461243 / 5000000000 : ℝ) = (-78226461243 / 10000000000 : ℝ) + (-78226461243 / 10000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-1564529223817 / 3200000000000 : ℝ)) (15332280489 / 25000000000 : ℝ) (306645610017 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-1564529223817 / 1600000000000 : ℝ)) (376126119989 / 1000000000000 : ℝ) (376126120571 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 1600000000000 : ℝ) = (-1564529223817 / 3200000000000 : ℝ) + (-1564529223817 / 3200000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-1564529223817 / 800000000000 : ℝ)) (141470858137 / 1000000000000 : ℝ) (8841928661 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 800000000000 : ℝ) = (-1564529223817 / 1600000000000 : ℝ) + (-1564529223817 / 1600000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-1564529223817 / 400000000000 : ℝ)) (10007001851 / 500000000000 : ℝ) (20014003827 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 400000000000 : ℝ) = (-1564529223817 / 800000000000 : ℝ) + (-1564529223817 / 800000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-1564529223817 / 200000000000 : ℝ)) (50070043 / 125000000000 : ℝ) (8011207 / 20000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 200000000000 : ℝ) = (-1564529223817 / 400000000000 : ℝ) + (-1564529223817 / 400000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-1564529223817 / 100000000000 : ℝ)) (2507 / 15625000000 : ℝ) (160449 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 100000000000 : ℝ) = (-1564529223817 / 200000000000 : ℝ) + (-1564529223817 / 200000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 1) * (1043 / 100 : ℝ))) (2507 / 15625000000 : ℝ) (160449 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1043 / 100 : ℝ)))) (2023 / 1000000000000 : ℝ) (253 / 125000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_14_sign4_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1043 / 100 : ℝ)))) (-157942141 / 250000000000 : ℝ) (-315884263 / 500000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (1043 / 100 : ℝ) (1043 / 100 : ℝ) (1043 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := cert_14_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (1043 / 100 : ℝ)) (-16255856939 / 20000000000 : ℝ) (-20319820913 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-16255856939 / 40000000000 : ℝ)) (666046078711 / 1000000000000 : ℝ) (666046078787 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-16255856939 / 20000000000 : ℝ)) (221808689483 / 500000000000 : ℝ) (110904344767 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-16255856939 / 20000000000 : ℝ) = (-16255856939 / 40000000000 : ℝ) + (-16255856939 / 40000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-20319820913 / 50000000000 : ℝ)) (133209216437 / 200000000000 : ℝ) (33302304113 / 50000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-20319820913 / 25000000000 : ℝ)) (443617383593 / 1000000000000 : ℝ) (221808691847 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-20319820913 / 25000000000 : ℝ) = (-20319820913 / 50000000000 : ℝ) + (-20319820913 / 50000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 2) * (1043 / 100 : ℝ))) (221808689483 / 500000000000 : ℝ) (221808691847 / 500000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1043 / 100 : ℝ)))) (-157942141 / 250000000000 : ℝ) (-315884263 / 500000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_14_sign4_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1043 / 100 : ℝ)))) (631106807 / 1000000000000 : ℝ) (631106861 / 1000000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (1043 / 100 : ℝ) (1043 / 100 : ℝ) (1043 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := cert_14_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (1043 / 100 : ℝ)) (40831826049 / 100000000000 : ℝ) (10207956773 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (40831826049 / 100000000000 : ℝ)) (752142919833 / 500000000000 : ℝ) (300857167949 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (10207956773 / 25000000000 : ℝ)) (376071463839 / 250000000000 : ℝ) (300857171087 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (1043 / 100 : ℝ))) (752142919833 / 500000000000 : ℝ) (300857171087 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1043 / 100 : ℝ)))) (631106807 / 1000000000000 : ℝ) (631106861 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_sign4 (r : Fin 4 → ℝ) (inside : box14.Inside r) : jet 2 (49 / 50 : ℝ) r (1043 / 100 : ℝ) < (0 : ℝ) := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1043 / 100 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := cert_14_sign4_term_0 r inside
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1043 / 100 : ℝ)))) (2023 / 1000000000000 : ℝ) (253 / 125000000000 : ℝ) := cert_14_sign4_term_1 r inside
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1043 / 100 : ℝ)))) (-157942141 / 250000000000 : ℝ) (-315884263 / 500000000000 : ℝ) := cert_14_sign4_term_2 r inside
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1043 / 100 : ℝ)))) (631106807 / 1000000000000 : ℝ) (631106861 / 1000000000000 : ℝ) := cert_14_sign4_term_3 r inside
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1043 / 100 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1043 / 100 : ℝ))))) (1 / 500000000 : ℝ) (253 / 125000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1043 / 100 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1043 / 100 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1043 / 100 : ℝ))))) (-157941641 / 250000000000 : ℝ) (-315883251 / 500000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1043 / 100 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1043 / 100 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1043 / 100 : ℝ))))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1043 / 100 : ℝ))))) (-659757 / 1000000000000 : ℝ) (-659641 / 1000000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (49 / 50 : ℝ) r (1043 / 100 : ℝ)) (-659757 / 1000000000000 : ℝ) (-659641 / 1000000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

private theorem cert_14_sign5_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (209 / 20 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (209 / 20 : ℝ) (209 / 20 : ℝ) (209 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) (-22293988119953 / 1000000000000 : ℝ) (-11146993944869 / 500000000000 : ℝ) := cert_14_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (209 / 20 : ℝ)) (-2330133345793 / 10000000000 : ℝ) (-4660266691377 / 20000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-2330133345793 / 5120000000000 : ℝ)) (6343818813 / 10000000000 : ℝ) (158595470383 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-2330133345793 / 2560000000000 : ℝ)) (402440371321 / 1000000000000 : ℝ) (402440371617 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 2560000000000 : ℝ) = (-2330133345793 / 5120000000000 : ℝ) + (-2330133345793 / 5120000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-2330133345793 / 1280000000000 : ℝ)) (40489563117 / 250000000000 : ℝ) (40489563177 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 1280000000000 : ℝ) = (-2330133345793 / 2560000000000 : ℝ) + (-2330133345793 / 2560000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-2330133345793 / 640000000000 : ℝ)) (13115237771 / 500000000000 : ℝ) (26230475621 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 640000000000 : ℝ) = (-2330133345793 / 1280000000000 : ℝ) + (-2330133345793 / 1280000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-2330133345793 / 320000000000 : ℝ)) (688037847 / 1000000000000 : ℝ) (172009463 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 320000000000 : ℝ) = (-2330133345793 / 640000000000 : ℝ) + (-2330133345793 / 640000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-2330133345793 / 160000000000 : ℝ)) (118349 / 250000000000 : ℝ) (473397 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 160000000000 : ℝ) = (-2330133345793 / 320000000000 : ℝ) + (-2330133345793 / 320000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-2330133345793 / 80000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 80000000000 : ℝ) = (-2330133345793 / 160000000000 : ℝ) + (-2330133345793 / 160000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-2330133345793 / 40000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 40000000000 : ℝ) = (-2330133345793 / 80000000000 : ℝ) + (-2330133345793 / 80000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-2330133345793 / 20000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 20000000000 : ℝ) = (-2330133345793 / 40000000000 : ℝ) + (-2330133345793 / 40000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-2330133345793 / 10000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 10000000000 : ℝ) = (-2330133345793 / 20000000000 : ℝ) + (-2330133345793 / 20000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-4660266691377 / 10240000000000 : ℝ)) (19824433791 / 31250000000 : ℝ) (126876376309 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc15 : Bound (Real.exp (-4660266691377 / 5120000000000 : ℝ)) (50305046417 / 125000000000 : ℝ) (402440371633 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 5120000000000 : ℝ) = (-4660266691377 / 10240000000000 : ℝ) + (-4660266691377 / 10240000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-4660266691377 / 2560000000000 : ℝ)) (161958252481 / 1000000000000 : ℝ) (161958252721 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 2560000000000 : ℝ) = (-4660266691377 / 5120000000000 : ℝ) + (-4660266691377 / 5120000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-4660266691377 / 1280000000000 : ℝ)) (13115237773 / 500000000000 : ℝ) (41968761 / 1600000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 1280000000000 : ℝ) = (-4660266691377 / 2560000000000 : ℝ) + (-4660266691377 / 2560000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-4660266691377 / 640000000000 : ℝ)) (688037847 / 1000000000000 : ℝ) (172009463 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 640000000000 : ℝ) = (-4660266691377 / 1280000000000 : ℝ) + (-4660266691377 / 1280000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-4660266691377 / 320000000000 : ℝ)) (118349 / 250000000000 : ℝ) (473397 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 320000000000 : ℝ) = (-4660266691377 / 640000000000 : ℝ) + (-4660266691377 / 640000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp (-4660266691377 / 160000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 160000000000 : ℝ) = (-4660266691377 / 320000000000 : ℝ) + (-4660266691377 / 320000000000 : ℝ)) hc19 (by norm_num [min_def]) (by norm_num [max_def])
  have hc21 : Bound (Real.exp (-4660266691377 / 80000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 80000000000 : ℝ) = (-4660266691377 / 160000000000 : ℝ) + (-4660266691377 / 160000000000 : ℝ)) hc20 (by norm_num [min_def]) (by norm_num [max_def])
  have hc22 : Bound (Real.exp (-4660266691377 / 40000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 40000000000 : ℝ) = (-4660266691377 / 80000000000 : ℝ) + (-4660266691377 / 80000000000 : ℝ)) hc21 (by norm_num [min_def]) (by norm_num [max_def])
  have hc23 : Bound (Real.exp (-4660266691377 / 20000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4660266691377 / 20000000000 : ℝ) = (-4660266691377 / 40000000000 : ℝ) + (-4660266691377 / 40000000000 : ℝ)) hc22 (by norm_num [min_def]) (by norm_num [max_def])
  have hc24 : Bound (Real.exp ((r 0) * (209 / 20 : ℝ))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc13 hc23
  have hc25 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (209 / 20 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := bound_mul hc2 hc24 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc25

private theorem cert_14_sign5_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (209 / 20 : ℝ)))) (1963 / 1000000000000 : ℝ) (491 / 250000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (209 / 20 : ℝ) (209 / 20 : ℝ) (209 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) (394070083 / 31250000000 : ℝ) (12610242761 / 1000000000000 : ℝ) := cert_14_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (209 / 20 : ℝ)) (-15675292809 / 1000000000 : ℝ) (-313505855971 / 20000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-15675292809 / 32000000000 : ℝ)) (153179129383 / 250000000000 : ℝ) (122543303603 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-15675292809 / 16000000000 : ℝ)) (46927691357 / 125000000000 : ℝ) (375421531449 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 16000000000 : ℝ) = (-15675292809 / 32000000000 : ℝ) + (-15675292809 / 32000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-15675292809 / 8000000000 : ℝ)) (14094132583 / 100000000000 : ℝ) (35235331569 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 8000000000 : ℝ) = (-15675292809 / 16000000000 : ℝ) + (-15675292809 / 16000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-15675292809 / 4000000000 : ℝ)) (9932228663 / 500000000000 : ℝ) (19864457453 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 4000000000 : ℝ) = (-15675292809 / 8000000000 : ℝ) + (-15675292809 / 8000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-15675292809 / 2000000000 : ℝ)) (49324583 / 125000000000 : ℝ) (39459667 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 2000000000 : ℝ) = (-15675292809 / 4000000000 : ℝ) + (-15675292809 / 4000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-15675292809 / 1000000000 : ℝ)) (77853 / 500000000000 : ℝ) (155707 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 1000000000 : ℝ) = (-15675292809 / 2000000000 : ℝ) + (-15675292809 / 2000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-313505855971 / 640000000000 : ℝ)) (153179129433 / 250000000000 : ℝ) (122543303643 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-313505855971 / 320000000000 : ℝ)) (375421531101 / 1000000000000 : ℝ) (187710765847 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-313505855971 / 320000000000 : ℝ) = (-313505855971 / 640000000000 : ℝ) + (-313505855971 / 640000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-313505855971 / 160000000000 : ℝ)) (70470663007 / 500000000000 : ℝ) (7047066323 / 50000000000 : ℝ) := bound_exp_step (by norm_num : (-313505855971 / 160000000000 : ℝ) = (-313505855971 / 320000000000 : ℝ) + (-313505855971 / 320000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-313505855971 / 80000000000 : ℝ)) (9932228689 / 500000000000 : ℝ) (3972891501 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-313505855971 / 80000000000 : ℝ) = (-313505855971 / 160000000000 : ℝ) + (-313505855971 / 160000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-313505855971 / 40000000000 : ℝ)) (197298333 / 500000000000 : ℝ) (6165573 / 15625000000 : ℝ) := bound_exp_step (by norm_num : (-313505855971 / 40000000000 : ℝ) = (-313505855971 / 80000000000 : ℝ) + (-313505855971 / 80000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-313505855971 / 20000000000 : ℝ)) (77853 / 500000000000 : ℝ) (155707 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-313505855971 / 20000000000 : ℝ) = (-313505855971 / 40000000000 : ℝ) + (-313505855971 / 40000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 1) * (209 / 20 : ℝ))) (77853 / 500000000000 : ℝ) (155707 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (209 / 20 : ℝ)))) (1963 / 1000000000000 : ℝ) (491 / 250000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_14_sign5_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (209 / 20 : ℝ)))) (-630784677 / 1000000000000 : ℝ) (-985601 / 1562500000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (209 / 20 : ℝ) (209 / 20 : ℝ) (209 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) (-356032353 / 250000000000 : ℝ) (-22252021 / 15625000000 : ℝ) := cert_14_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (209 / 20 : ℝ)) (-3257405657 / 4000000000 : ℝ) (-4071757019 / 5000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-3257405657 / 8000000000 : ℝ)) (665527242077 / 1000000000000 : ℝ) (332763621077 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-3257405657 / 4000000000 : ℝ)) (221463254973 / 500000000000 : ℝ) (8858530201 / 20000000000 : ℝ) := bound_exp_step (by norm_num : (-3257405657 / 4000000000 : ℝ) = (-3257405657 / 8000000000 : ℝ) + (-3257405657 / 8000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-4071757019 / 10000000000 : ℝ)) (133105449111 / 200000000000 : ℝ) (10398863213 / 15625000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-4071757019 / 5000000000 : ℝ)) (27682907161 / 62500000000 : ℝ) (442926514679 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4071757019 / 5000000000 : ℝ) = (-4071757019 / 10000000000 : ℝ) + (-4071757019 / 10000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 2) * (209 / 20 : ℝ))) (221463254973 / 500000000000 : ℝ) (442926514679 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (209 / 20 : ℝ)))) (-630784677 / 1000000000000 : ℝ) (-985601 / 1562500000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_14_sign5_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (209 / 20 : ℝ)))) (631601137 / 1000000000000 : ℝ) (631601191 / 1000000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (209 / 20 : ℝ) (209 / 20 : ℝ) (209 / 20 : ℝ) := bound_point _
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) (419539153 / 1000000000000 : ℝ) (26221199 / 62500000000 : ℝ) := cert_14_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (209 / 20 : ℝ)) (8182024587 / 20000000000 : ℝ) (2045506199 / 5000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (8182024587 / 20000000000 : ℝ)) (188183013731 / 125000000000 : ℝ) (188183013741 / 125000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (2045506199 / 5000000000 : ℝ)) (75273206279 / 50000000000 : ℝ) (75273206283 / 50000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (209 / 20 : ℝ))) (188183013731 / 125000000000 : ℝ) (75273206283 / 50000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (209 / 20 : ℝ)))) (631601137 / 1000000000000 : ℝ) (631601191 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_sign5 (r : Fin 4 → ℝ) (inside : box14.Inside r) : (0 : ℝ) < jet 2 (49 / 50 : ℝ) r (209 / 20 : ℝ) := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (209 / 20 : ℝ)))) (-23 / 1000000000000 : ℝ) (0 : ℝ) := cert_14_sign5_term_0 r inside
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (209 / 20 : ℝ)))) (1963 / 1000000000000 : ℝ) (491 / 250000000000 : ℝ) := cert_14_sign5_term_1 r inside
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (209 / 20 : ℝ)))) (-630784677 / 1000000000000 : ℝ) (-985601 / 1562500000 : ℝ) := cert_14_sign5_term_2 r inside
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (209 / 20 : ℝ)))) (631601137 / 1000000000000 : ℝ) (631601191 / 1000000000000 : ℝ) := cert_14_sign5_term_3 r inside
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (209 / 20 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (209 / 20 : ℝ))))) (97 / 50000000000 : ℝ) (491 / 250000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (209 / 20 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (209 / 20 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (209 / 20 : ℝ))))) (-630782737 / 1000000000000 : ℝ) (-157695669 / 250000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (209 / 20 : ℝ)))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (209 / 20 : ℝ))))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (209 / 20 : ℝ))))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (209 / 20 : ℝ))))) (1023 / 1250000000 : ℝ) (163703 / 200000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (49 / 50 : ℝ) r (209 / 20 : ℝ)) (1023 / 1250000000 : ℝ) (163703 / 200000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (0 : ℝ) < (1023 / 1250000000 : ℝ)).trans_le value.1

private theorem cert_14_early_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (183 / 500 : ℝ) (367 / 1000 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (13960927 / 50000000000 : ℝ) (35689309 / 125000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound x (183 / 500 : ℝ) (367 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) (999823352937 / 1000000000000 : ℝ) (499911681609 / 500000000000 : ℝ) := cert_14_coeff_1_0 r inside
  have hc3 : Bound ((r 0) * x) (-4091669559359 / 500000000000 : ℝ) (-4080520595799 / 500000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-4091669559359 / 16000000000000 : ℝ)) (387175760319 / 500000000000 : ℝ) (1209924251 / 1562500000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-4091669559359 / 8000000000000 : ℝ)) (299810138757 / 500000000000 : ℝ) (299810138759 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 8000000000000 : ℝ) = (-4091669559359 / 16000000000000 : ℝ) + (-4091669559359 / 16000000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-4091669559359 / 4000000000000 : ℝ)) (71908895441 / 200000000000 : ℝ) (359544477211 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 4000000000000 : ℝ) = (-4091669559359 / 8000000000000 : ℝ) + (-4091669559359 / 8000000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-4091669559359 / 2000000000000 : ℝ)) (8079514443 / 62500000000 : ℝ) (129272231093 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 2000000000000 : ℝ) = (-4091669559359 / 4000000000000 : ℝ) + (-4091669559359 / 4000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-4091669559359 / 1000000000000 : ℝ)) (1671130973 / 100000000000 : ℝ) (4177827433 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 1000000000000 : ℝ) = (-4091669559359 / 2000000000000 : ℝ) + (-4091669559359 / 2000000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-4091669559359 / 500000000000 : ℝ)) (8727121 / 31250000000 : ℝ) (279267873 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4091669559359 / 500000000000 : ℝ) = (-4091669559359 / 1000000000000 : ℝ) + (-4091669559359 / 1000000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-4080520595799 / 16000000000000 : ℝ)) (96861410591 / 125000000000 : ℝ) (77489128473 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-4080520595799 / 8000000000000 : ℝ)) (600456503147 / 1000000000000 : ℝ) (600456503151 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 8000000000000 : ℝ) = (-4080520595799 / 16000000000000 : ℝ) + (-4080520595799 / 16000000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-4080520595799 / 4000000000000 : ℝ)) (360548012171 / 1000000000000 : ℝ) (360548012177 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 4000000000000 : ℝ) = (-4080520595799 / 8000000000000 : ℝ) + (-4080520595799 / 8000000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-4080520595799 / 2000000000000 : ℝ)) (3249871727 / 25000000000 : ℝ) (25998973817 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 2000000000000 : ℝ) = (-4080520595799 / 4000000000000 : ℝ) + (-4080520595799 / 4000000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-4080520595799 / 1000000000000 : ℝ)) (16898665987 / 1000000000000 : ℝ) (16898665989 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 1000000000000 : ℝ) = (-4080520595799 / 2000000000000 : ℝ) + (-4080520595799 / 2000000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-4080520595799 / 500000000000 : ℝ)) (17847807 / 62500000000 : ℝ) (285564913 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-4080520595799 / 500000000000 : ℝ) = (-4080520595799 / 1000000000000 : ℝ) + (-4080520595799 / 1000000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 0) * x)) (8727121 / 31250000000 : ℝ) (285564913 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (13960927 / 50000000000 : ℝ) (35689309 / 125000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_14_early_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (183 / 500 : ℝ) (367 / 1000 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-4855030377 / 1000000000000 : ℝ) (-2423876557 / 500000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound x (183 / 500 : ℝ) (367 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) (-8406671471 / 1000000000000 : ℝ) (-4203335703 / 500000000000 : ℝ) := cert_14_coeff_1_1 r inside
  have hc3 : Bound ((r 1) * x) (-27525514167 / 50000000000 : ℝ) (-274505127477 / 500000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-27525514167 / 100000000000 : ℝ)) (189844587361 / 250000000000 : ℝ) (379689174723 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-27525514167 / 50000000000 : ℝ)) (144163869401 / 250000000000 : ℝ) (72081934701 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-27525514167 / 50000000000 : ℝ) = (-27525514167 / 100000000000 : ℝ) + (-27525514167 / 100000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-274505127477 / 1000000000000 : ℝ)) (759948107621 / 1000000000000 : ℝ) (759948107623 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-274505127477 / 500000000000 : ℝ)) (144380281569 / 250000000000 : ℝ) (14438028157 / 25000000000 : ℝ) := bound_exp_step (by norm_num : (-274505127477 / 500000000000 : ℝ) = (-274505127477 / 1000000000000 : ℝ) + (-274505127477 / 1000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 1) * x)) (144163869401 / 250000000000 : ℝ) (14438028157 / 25000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-4855030377 / 1000000000000 : ℝ) (-2423876557 / 500000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_14_early_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (183 / 500 : ℝ) (367 / 1000 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (4439900003 / 250000000000 : ℝ) (2220123081 / 125000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound x (183 / 500 : ℝ) (367 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) (3654970467 / 200000000000 : ℝ) (365497059 / 20000000000 : ℝ) := cert_14_coeff_1_2 r inside
  have hc3 : Bound ((r 2) * x) (-5719941991 / 200000000000 : ℝ) (-3565222653 / 125000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-5719941991 / 200000000000 : ℝ)) (971805390643 / 1000000000000 : ℝ) (242951347661 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-3565222653 / 125000000000 : ℝ)) (194376225031 / 200000000000 : ℝ) (242970281289 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * x)) (971805390643 / 1000000000000 : ℝ) (242970281289 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (4439900003 / 250000000000 : ℝ) (2220123081 / 125000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_14_early_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (183 / 500 : ℝ) (367 / 1000 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (434851237 / 40000000000 : ℝ) (1358963379 / 125000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound x (183 / 500 : ℝ) (367 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) (2143324851 / 200000000000 : ℝ) (2679156187 / 250000000000 : ℝ) := cert_14_coeff_1_3 r inside
  have hc3 : Bound ((r 3) * x) (7164165069 / 500000000000 : ℝ) (3591869737 / 250000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (7164165069 / 500000000000 : ℝ)) (1014431472691 / 1000000000000 : ℝ) (253607868173 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (3591869737 / 250000000000 : ℝ)) (507235593627 / 500000000000 : ℝ) (202894237451 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * x)) (1014431472691 / 1000000000000 : ℝ) (202894237451 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (434851237 / 40000000000 : ℝ) (1358963379 / 125000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_early (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (183 / 500 : ℝ) (367 / 1000 : ℝ)) : jet 1 (49 / 50 : ℝ) r x < (1207 / 50000 : ℝ) := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (13960927 / 50000000000 : ℝ) (35689309 / 125000000000 : ℝ) := cert_14_early_term_0 r inside x hx
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-4855030377 / 1000000000000 : ℝ) (-2423876557 / 500000000000 : ℝ) := cert_14_early_term_1 r inside x hx
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (4439900003 / 250000000000 : ℝ) (2220123081 / 125000000000 : ℝ) := cert_14_early_term_2 r inside x hx
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (434851237 / 40000000000 : ℝ) (1358963379 / 125000000000 : ℝ) := cert_14_early_term_3 r inside x hx
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) (-4575811837 / 1000000000000 : ℝ) (-2281119321 / 500000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) (527351527 / 40000000000 : ℝ) (6599373003 / 500000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x)))) (240550691 / 10000000000 : ℝ) (12035226519 / 500000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 1 (49 / 50 : ℝ) r x) (240550691 / 10000000000 : ℝ) (12035226519 / 500000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

private theorem cert_14_late_term_0 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1043 / 100 : ℝ) (209 / 20 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (0 : ℝ) (1 / 1000000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box14] at hr0
  have hc0 : Bound (r 0) (-11148963377 / 500000000 : ℝ) (-22297926753 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound x (1043 / 100 : ℝ) (209 / 20 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) (999823352937 / 1000000000000 : ℝ) (499911681609 / 500000000000 : ℝ) := cert_14_coeff_1_0 r inside
  have hc3 : Bound ((r 0) * x) (-2330133345793 / 10000000000 : ℝ) (-23256737603379 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-2330133345793 / 5120000000000 : ℝ)) (6343818813 / 10000000000 : ℝ) (158595470383 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-2330133345793 / 2560000000000 : ℝ)) (402440371321 / 1000000000000 : ℝ) (402440371617 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 2560000000000 : ℝ) = (-2330133345793 / 5120000000000 : ℝ) + (-2330133345793 / 5120000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-2330133345793 / 1280000000000 : ℝ)) (40489563117 / 250000000000 : ℝ) (40489563177 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 1280000000000 : ℝ) = (-2330133345793 / 2560000000000 : ℝ) + (-2330133345793 / 2560000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-2330133345793 / 640000000000 : ℝ)) (13115237771 / 500000000000 : ℝ) (26230475621 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 640000000000 : ℝ) = (-2330133345793 / 1280000000000 : ℝ) + (-2330133345793 / 1280000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-2330133345793 / 320000000000 : ℝ)) (688037847 / 1000000000000 : ℝ) (172009463 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 320000000000 : ℝ) = (-2330133345793 / 640000000000 : ℝ) + (-2330133345793 / 640000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-2330133345793 / 160000000000 : ℝ)) (118349 / 250000000000 : ℝ) (473397 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 160000000000 : ℝ) = (-2330133345793 / 320000000000 : ℝ) + (-2330133345793 / 320000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-2330133345793 / 80000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 80000000000 : ℝ) = (-2330133345793 / 160000000000 : ℝ) + (-2330133345793 / 160000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-2330133345793 / 40000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 40000000000 : ℝ) = (-2330133345793 / 80000000000 : ℝ) + (-2330133345793 / 80000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-2330133345793 / 20000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 20000000000 : ℝ) = (-2330133345793 / 40000000000 : ℝ) + (-2330133345793 / 40000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-2330133345793 / 10000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2330133345793 / 10000000000 : ℝ) = (-2330133345793 / 20000000000 : ℝ) + (-2330133345793 / 20000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-23256737603379 / 51200000000000 : ℝ)) (634934676743 / 1000000000000 : ℝ) (634934676971 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc15 : Bound (Real.exp (-23256737603379 / 25600000000000 : ℝ)) (40314204373 / 100000000000 : ℝ) (403142044021 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 25600000000000 : ℝ) = (-23256737603379 / 51200000000000 : ℝ) + (-23256737603379 / 51200000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-23256737603379 / 12800000000000 : ℝ)) (81261753711 / 500000000000 : ℝ) (81261753829 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 12800000000000 : ℝ) = (-23256737603379 / 25600000000000 : ℝ) + (-23256737603379 / 25600000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-23256737603379 / 6400000000000 : ℝ)) (825434077 / 31250000000 : ℝ) (13206945271 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 6400000000000 : ℝ) = (-23256737603379 / 12800000000000 : ℝ) + (-23256737603379 / 12800000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-23256737603379 / 3200000000000 : ℝ)) (697693609 / 1000000000000 : ℝ) (348846807 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 3200000000000 : ℝ) = (-23256737603379 / 6400000000000 : ℝ) + (-23256737603379 / 6400000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-23256737603379 / 1600000000000 : ℝ)) (60847 / 125000000000 : ℝ) (486777 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 1600000000000 : ℝ) = (-23256737603379 / 3200000000000 : ℝ) + (-23256737603379 / 3200000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp (-23256737603379 / 800000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 800000000000 : ℝ) = (-23256737603379 / 1600000000000 : ℝ) + (-23256737603379 / 1600000000000 : ℝ)) hc19 (by norm_num [min_def]) (by norm_num [max_def])
  have hc21 : Bound (Real.exp (-23256737603379 / 400000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 400000000000 : ℝ) = (-23256737603379 / 800000000000 : ℝ) + (-23256737603379 / 800000000000 : ℝ)) hc20 (by norm_num [min_def]) (by norm_num [max_def])
  have hc22 : Bound (Real.exp (-23256737603379 / 200000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 200000000000 : ℝ) = (-23256737603379 / 400000000000 : ℝ) + (-23256737603379 / 400000000000 : ℝ)) hc21 (by norm_num [min_def]) (by norm_num [max_def])
  have hc23 : Bound (Real.exp (-23256737603379 / 100000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-23256737603379 / 100000000000 : ℝ) = (-23256737603379 / 200000000000 : ℝ) + (-23256737603379 / 200000000000 : ℝ)) hc22 (by norm_num [min_def]) (by norm_num [max_def])
  have hc24 : Bound (Real.exp ((r 0) * x)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc13 hc23
  have hc25 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_mul hc2 hc24 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc25

private theorem cert_14_late_term_1 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1043 / 100 : ℝ) (209 / 20 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-1349 / 1000000000000 : ℝ) (-327 / 250000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box14] at hr1
  have hc0 : Bound (r 1) (-75001401 / 50000000 : ℝ) (-1500028019 / 1000000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound x (1043 / 100 : ℝ) (209 / 20 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) (-8406671471 / 1000000000000 : ℝ) (-4203335703 / 500000000000 : ℝ) := cert_14_coeff_1_1 r inside
  have hc3 : Bound ((r 1) * x) (-15675292809 / 1000000000 : ℝ) (-1564529223817 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-15675292809 / 32000000000 : ℝ)) (153179129383 / 250000000000 : ℝ) (122543303603 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-15675292809 / 16000000000 : ℝ)) (46927691357 / 125000000000 : ℝ) (375421531449 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 16000000000 : ℝ) = (-15675292809 / 32000000000 : ℝ) + (-15675292809 / 32000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-15675292809 / 8000000000 : ℝ)) (14094132583 / 100000000000 : ℝ) (35235331569 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 8000000000 : ℝ) = (-15675292809 / 16000000000 : ℝ) + (-15675292809 / 16000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-15675292809 / 4000000000 : ℝ)) (9932228663 / 500000000000 : ℝ) (19864457453 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 4000000000 : ℝ) = (-15675292809 / 8000000000 : ℝ) + (-15675292809 / 8000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-15675292809 / 2000000000 : ℝ)) (49324583 / 125000000000 : ℝ) (39459667 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 2000000000 : ℝ) = (-15675292809 / 4000000000 : ℝ) + (-15675292809 / 4000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-15675292809 / 1000000000 : ℝ)) (77853 / 500000000000 : ℝ) (155707 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-15675292809 / 1000000000 : ℝ) = (-15675292809 / 2000000000 : ℝ) + (-15675292809 / 2000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-1564529223817 / 3200000000000 : ℝ)) (15332280489 / 25000000000 : ℝ) (306645610017 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-1564529223817 / 1600000000000 : ℝ)) (376126119989 / 1000000000000 : ℝ) (376126120571 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 1600000000000 : ℝ) = (-1564529223817 / 3200000000000 : ℝ) + (-1564529223817 / 3200000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-1564529223817 / 800000000000 : ℝ)) (141470858137 / 1000000000000 : ℝ) (8841928661 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 800000000000 : ℝ) = (-1564529223817 / 1600000000000 : ℝ) + (-1564529223817 / 1600000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-1564529223817 / 400000000000 : ℝ)) (10007001851 / 500000000000 : ℝ) (20014003827 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 400000000000 : ℝ) = (-1564529223817 / 800000000000 : ℝ) + (-1564529223817 / 800000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-1564529223817 / 200000000000 : ℝ)) (50070043 / 125000000000 : ℝ) (8011207 / 20000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 200000000000 : ℝ) = (-1564529223817 / 400000000000 : ℝ) + (-1564529223817 / 400000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-1564529223817 / 100000000000 : ℝ)) (2507 / 15625000000 : ℝ) (160449 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1564529223817 / 100000000000 : ℝ) = (-1564529223817 / 200000000000 : ℝ) + (-1564529223817 / 200000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 1) * x)) (77853 / 500000000000 : ℝ) (160449 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-1349 / 1000000000000 : ℝ) (-327 / 250000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_14_late_term_2 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1043 / 100 : ℝ) (209 / 20 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (2023604141 / 250000000000 : ℝ) (4053521227 / 500000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box14] at hr2
  have hc0 : Bound (r 2) (-15585673 / 200000000 : ℝ) (-19482091 / 250000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound x (1043 / 100 : ℝ) (209 / 20 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) (3654970467 / 200000000000 : ℝ) (365497059 / 20000000000 : ℝ) := cert_14_coeff_1_2 r inside
  have hc3 : Bound ((r 2) * x) (-3257405657 / 4000000000 : ℝ) (-20319820913 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-3257405657 / 8000000000 : ℝ)) (665527242077 / 1000000000000 : ℝ) (332763621077 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-3257405657 / 4000000000 : ℝ)) (221463254973 / 500000000000 : ℝ) (8858530201 / 20000000000 : ℝ) := bound_exp_step (by norm_num : (-3257405657 / 4000000000 : ℝ) = (-3257405657 / 8000000000 : ℝ) + (-3257405657 / 8000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-20319820913 / 50000000000 : ℝ)) (133209216437 / 200000000000 : ℝ) (33302304113 / 50000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-20319820913 / 25000000000 : ℝ)) (443617383593 / 1000000000000 : ℝ) (221808691847 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-20319820913 / 25000000000 : ℝ) = (-20319820913 / 50000000000 : ℝ) + (-20319820913 / 50000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 2) * x)) (221463254973 / 500000000000 : ℝ) (221808691847 / 500000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (2023604141 / 250000000000 : ℝ) (4053521227 / 500000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_14_late_term_3 (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1043 / 100 : ℝ) (209 / 20 : ℝ)) :
    Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (3224173223 / 200000000000 : ℝ) (16133494107 / 1000000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box14] at hr3
  have hc0 : Bound (r 3) (39148443 / 1000000000 : ℝ) (9787111 / 250000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound x (1043 / 100 : ℝ) (209 / 20 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) (2143324851 / 200000000000 : ℝ) (2679156187 / 250000000000 : ℝ) := cert_14_coeff_1_3 r inside
  have hc3 : Bound ((r 3) * x) (40831826049 / 100000000000 : ℝ) (2045506199 / 5000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (40831826049 / 100000000000 : ℝ)) (752142919833 / 500000000000 : ℝ) (300857167949 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (2045506199 / 5000000000 : ℝ)) (75273206279 / 50000000000 : ℝ) (75273206283 / 50000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * x)) (752142919833 / 500000000000 : ℝ) (75273206283 / 50000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (3224173223 / 200000000000 : ℝ) (16133494107 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_14_late (r : Fin 4 → ℝ) (inside : box14.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1043 / 100 : ℝ) (209 / 20 : ℝ)) : (1207 / 50000 : ℝ) < jet 1 (49 / 50 : ℝ) r x := by
  have hc0 : Bound ((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (0 : ℝ) (1 / 1000000000000 : ℝ) := cert_14_late_term_0 r inside x hx
  have hc1 : Bound ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-1349 / 1000000000000 : ℝ) (-327 / 250000000000 : ℝ) := cert_14_late_term_1 r inside x hx
  have hc2 : Bound ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (2023604141 / 250000000000 : ℝ) (4053521227 / 500000000000 : ℝ) := cert_14_late_term_2 r inside x hx
  have hc3 : Bound ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (3224173223 / 200000000000 : ℝ) (16133494107 / 1000000000000 : ℝ) := cert_14_late_term_3 r inside x hx
  have hc4 : Bound (((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) (-1349 / 1000000000000 : ℝ) (-1307 / 1000000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) (1618883043 / 200000000000 : ℝ) (8107041147 / 1000000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (49 / 50 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (49 / 50 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (49 / 50 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) + ((residue (49 / 50 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x)))) (2421528133 / 100000000000 : ℝ) (12120267627 / 500000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 1 (49 / 50 : ℝ) r x) (2421528133 / 100000000000 : ℝ) (12120267627 / 500000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (1207 / 50000 : ℝ) < (2421528133 / 100000000000 : ℝ)).trans_le value.1

theorem signs14 (r : Fin 4 → ℝ) (h : box14.Inside r) :
    windows14.Signs (jet 2 (49 / 50 : ℝ) r) := by
  exact ⟨cert_14_sign0 r h,cert_14_sign1 r h,cert_14_sign2 r h,cert_14_sign3 r h,cert_14_sign4 r h,cert_14_sign5 r h⟩
#print axioms signs14
#print axioms cert_14_early
#print axioms cert_14_late

end ErlangCertificates

end

section -- Bounds2


open Set
noncomputable section
namespace ErlangCertificates

set_option maxHeartbeats 1800000

def windows2 : Windows := ⟨(127 / 200 : ℝ), (637 / 1000 : ℝ), (97 / 50 : ℝ), (49 / 25 : ℝ), (1053 / 100 : ℝ), (527 / 50 : ℝ)⟩
theorem ordered2 : windows2.Ordered := by norm_num [windows2, Windows.Ordered]

private theorem cert_2_coeff_1_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 0 * r 0 ^ 1) (240527655041 / 500000000000 : ℝ) (240527656267 / 500000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 0)) (-2537154133 / 250000000 : ℝ) (-10148616531 / 1000000000 : ℝ) := bound_add hc4 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) (51497208746643 / 500000000000 : ℝ) (6437151094599 / 62500000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 0) - (r 1)) (-963501287 / 100000000 : ℝ) (-2408753217 / 250000000 : ℝ) := bound_sub hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 0) - (r 2)) (-11072108369 / 1000000000 : ℝ) (-11072108367 / 1000000000 : ℝ) := bound_sub hc0 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 0) - (r 3)) (-1118734489 / 100000000 : ℝ) (-1398418111 / 125000000 : ℝ) := bound_sub hc0 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound ((1 : ℝ) * ((r 0) - (r 1))) (-963501287 / 100000000 : ℝ) (-2408753217 / 250000000 : ℝ) := bound_mul hc4 hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) (21335981318387 / 200000000000 : ℝ) (2133598132667 / 20000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))) (-596732454170143 / 500000000000 : ℝ) (-1193464907663601 / 1000000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3)))) (-596732454170143 / 250000000000 : ℝ) (-1193464907663601 / 500000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹ (-209474111 / 500000000000 : ℝ) (-20947411 / 50000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) (-21574664047 / 500000000000 : ℝ) (-21574663939 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) * (r 0)) (240527655041 / 500000000000 : ℝ) (240527656267 / 500000000000 : ℝ) := bound_mul hc16 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_2_coeff_1_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 1 * r 1 ^ 1) (-4643932091 / 500000000000 : ℝ) (-928786411 / 100000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 1)) (-513603663 / 1000000000 : ℝ) (-256801831 / 500000000 : ℝ) := bound_add hc4 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) (263788721619 / 1000000000000 : ℝ) (32973590331 / 125000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 1) - (r 0)) (2408753217 / 250000000 : ℝ) (963501287 / 100000000 : ℝ) := bound_sub hc1 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 1) - (r 2)) (-2874191 / 2000000 : ℝ) (-718547749 / 500000000 : ℝ) := bound_sub hc1 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 1) - (r 3)) (-1552332021 / 1000000000 : ℝ) (-1552332019 / 1000000000 : ℝ) := bound_sub hc1 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 1) - (r 0)) * (1 : ℝ)) (2408753217 / 250000000 : ℝ) (963501287 / 100000000 : ℝ) := bound_mul hc7 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) (-86540210237 / 6250000000 : ℝ) (-6923216807887 / 500000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))) (21494262250723 / 1000000000000 : ℝ) (4298852462559 / 200000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3)))) (21494262250723 / 500000000000 : ℝ) (4298852462559 / 100000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹ (2326202187 / 100000000000 : ℝ) (11631010969 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) (6136259011 / 1000000000000 : ℝ) (3068129527 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) * (r 1)) (-4643932091 / 500000000000 : ℝ) (-928786411 / 100000000000 : ℝ) := bound_mul hc16 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_2_coeff_1_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 2 * r 2 ^ 1) (1779253383 / 100000000000 : ℝ) (17792534439 / 1000000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 2)) (230872959 / 250000000 : ℝ) (923491837 / 1000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) (426418585579 / 500000000000 : ℝ) (426418586503 / 500000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 2) - (r 0)) (11072108367 / 1000000000 : ℝ) (11072108369 / 1000000000 : ℝ) := bound_sub hc2 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 2) - (r 1)) (718547749 / 500000000 : ℝ) (2874191 / 2000000 : ℝ) := bound_sub hc2 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 2) - (r 3)) (-57618261 / 500000000 : ℝ) (-2880913 / 25000000 : ℝ) := bound_sub hc2 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 2) - (r 0)) * ((r 2) - (r 1))) (15911677087583 / 1000000000000 : ℝ) (15911677112603 / 1000000000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) (15911677087583 / 1000000000000 : ℝ) (15911677112603 / 1000000000000 : ℝ) := bound_mul hc10 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))) (-458401582411 / 250000000000 : ℝ) (-229200786867 / 125000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3)))) (-458401582411 / 125000000000 : ℝ) (-229200786867 / 62500000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹ (-136343336457 / 500000000000 : ℝ) (-34085833469 / 125000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) (-46511466249 / 200000000000 : ℝ) (-116278663169 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) * (r 2)) (1779253383 / 100000000000 : ℝ) (17792534439 / 1000000000000 : ℝ) := bound_mul hc16 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_2_coeff_1_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 3 * r 3 ^ 1) (2610004623 / 250000000000 : ℝ) (10440018979 / 1000000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 3)) (1038728357 / 1000000000 : ℝ) (519364179 / 500000000 : ℝ) := bound_add hc4 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) (215791319927 / 200000000000 : ℝ) (539478300857 / 500000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 3) - (r 0)) (1398418111 / 125000000 : ℝ) (1118734489 / 100000000 : ℝ) := bound_sub hc3 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 3) - (r 1)) (1552332019 / 1000000000 : ℝ) (1552332021 / 1000000000 : ℝ) := bound_sub hc3 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 3) - (r 2)) (2880913 / 25000000 : ℝ) (57618261 / 500000000 : ℝ) := bound_sub hc3 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 3) - (r 0)) * ((r 3) - (r 1))) (8683236838619 / 500000000000 : ℝ) (8683236851359 / 500000000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) (500312997809 / 250000000000 : ℝ) (1000626014453 / 500000000000 : ℝ) := bound_mul hc10 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)) (500312997809 / 250000000000 : ℝ) (1000626014453 / 500000000000 : ℝ) := bound_mul hc11 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ))) (500312997809 / 125000000000 : ℝ) (1000626014453 / 250000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹ (124921797149 / 500000000000 : ℝ) (124921799501 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) (4212037421 / 15625000000 : ℝ) (13478520027 / 50000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) * (r 3)) (2610004623 / 250000000000 : ℝ) (10440018979 / 1000000000000 : ℝ) := bound_mul hc16 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc17

private theorem cert_2_coeff_2_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 0 * r 0 ^ 2) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 0)) (-2537154133 / 250000000 : ℝ) (-10148616531 / 1000000000 : ℝ) := bound_add hc4 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) (51497208746643 / 500000000000 : ℝ) (6437151094599 / 62500000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 0) - (r 1)) (-963501287 / 100000000 : ℝ) (-2408753217 / 250000000 : ℝ) := bound_sub hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 0) - (r 2)) (-11072108369 / 1000000000 : ℝ) (-11072108367 / 1000000000 : ℝ) := bound_sub hc0 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 0) - (r 3)) (-1118734489 / 100000000 : ℝ) (-1398418111 / 125000000 : ℝ) := bound_sub hc0 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound ((1 : ℝ) * ((r 0) - (r 1))) (-963501287 / 100000000 : ℝ) (-2408753217 / 250000000 : ℝ) := bound_mul hc4 hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) (21335981318387 / 200000000000 : ℝ) (2133598132667 / 20000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))) (-596732454170143 / 500000000000 : ℝ) (-1193464907663601 / 1000000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3)))) (-596732454170143 / 250000000000 : ℝ) (-1193464907663601 / 500000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹ (-209474111 / 500000000000 : ℝ) (-20947411 / 50000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) (-21574664047 / 500000000000 : ℝ) (-21574663939 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 0) * (r 0)) (62145825277643 / 500000000000 : ℝ) (7768228161099 / 62500000000 : ℝ) := bound_mul hc0 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 0)) * ((1 : ℝ) + (r 0))) * ((2 : ℝ) * ((((1 : ℝ) * ((r 0) - (r 1))) * ((r 0) - (r 2))) * ((r 0) - (r 3))))⁻¹) * ((r 0) * (r 0))) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_2_coeff_2_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 1 * r 1 ^ 2) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 1)) (-513603663 / 1000000000 : ℝ) (-256801831 / 500000000 : ℝ) := bound_add hc4 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) (263788721619 / 1000000000000 : ℝ) (32973590331 / 125000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 1) - (r 0)) (2408753217 / 250000000 : ℝ) (963501287 / 100000000 : ℝ) := bound_sub hc1 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 1) - (r 2)) (-2874191 / 2000000 : ℝ) (-718547749 / 500000000 : ℝ) := bound_sub hc1 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 1) - (r 3)) (-1552332021 / 1000000000 : ℝ) (-1552332019 / 1000000000 : ℝ) := bound_sub hc1 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 1) - (r 0)) * (1 : ℝ)) (2408753217 / 250000000 : ℝ) (963501287 / 100000000 : ℝ) := bound_mul hc7 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) (-86540210237 / 6250000000 : ℝ) (-6923216807887 / 500000000000 : ℝ) := bound_mul hc10 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))) (21494262250723 / 1000000000000 : ℝ) (4298852462559 / 200000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3)))) (21494262250723 / 500000000000 : ℝ) (4298852462559 / 100000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹ (2326202187 / 100000000000 : ℝ) (11631010969 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) (6136259011 / 1000000000000 : ℝ) (3068129527 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 1) * (r 1)) (2290996045619 / 1000000000000 : ℝ) (286374506081 / 125000000000 : ℝ) := bound_mul hc1 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 1)) * ((1 : ℝ) + (r 1))) * ((2 : ℝ) * (((((r 1) - (r 0)) * (1 : ℝ)) * ((r 1) - (r 2))) * ((r 1) - (r 3))))⁻¹) * ((r 1) * (r 1))) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_2_coeff_2_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 2 * r 2 ^ 2) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 2)) (230872959 / 250000000 : ℝ) (923491837 / 1000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) (426418585579 / 500000000000 : ℝ) (426418586503 / 500000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 2) - (r 0)) (11072108367 / 1000000000 : ℝ) (11072108369 / 1000000000 : ℝ) := bound_sub hc2 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 2) - (r 1)) (718547749 / 500000000 : ℝ) (2874191 / 2000000 : ℝ) := bound_sub hc2 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 2) - (r 3)) (-57618261 / 500000000 : ℝ) (-2880913 / 25000000 : ℝ) := bound_sub hc2 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 2) - (r 0)) * ((r 2) - (r 1))) (15911677087583 / 1000000000000 : ℝ) (15911677112603 / 1000000000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) (15911677087583 / 1000000000000 : ℝ) (15911677112603 / 1000000000000 : ℝ) := bound_mul hc10 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))) (-458401582411 / 250000000000 : ℝ) (-229200786867 / 125000000000 : ℝ) := bound_mul hc11 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3)))) (-458401582411 / 125000000000 : ℝ) (-229200786867 / 62500000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹ (-136343336457 / 500000000000 : ℝ) (-34085833469 / 125000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) (-46511466249 / 200000000000 : ℝ) (-116278663169 / 500000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 2) * (r 2)) (1170699801 / 200000000000 : ℝ) (5853499159 / 1000000000000 : ℝ) := bound_mul hc2 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 2)) * ((1 : ℝ) + (r 2))) * ((2 : ℝ) * (((((r 2) - (r 0)) * ((r 2) - (r 1))) * (1 : ℝ)) * ((r 2) - (r 3))))⁻¹) * ((r 2) * (r 2))) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_2_coeff_2_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound (residue (2 : ℝ) r 3 * r 3 ^ 2) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := by
  obtain ⟨hr0,hr1,hr2,hr3⟩ := inside
  dsimp [box2] at hr0 hr1 hr2 hr3
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc2 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc3 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc4 : Bound (1 : ℝ) (1 : ℝ) (1 : ℝ) := bound_point _
  have hc5 : Bound ((1 : ℝ) + (r 3)) (1038728357 / 1000000000 : ℝ) (519364179 / 500000000 : ℝ) := bound_add hc4 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) (215791319927 / 200000000000 : ℝ) (539478300857 / 500000000000 : ℝ) := bound_mul hc5 hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound ((r 3) - (r 0)) (1398418111 / 125000000 : ℝ) (1118734489 / 100000000 : ℝ) := bound_sub hc3 hc0 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound ((r 3) - (r 1)) (1552332019 / 1000000000 : ℝ) (1552332021 / 1000000000 : ℝ) := bound_sub hc3 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound ((r 3) - (r 2)) (2880913 / 25000000 : ℝ) (57618261 / 500000000 : ℝ) := bound_sub hc3 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (((r 3) - (r 0)) * ((r 3) - (r 1))) (8683236838619 / 500000000000 : ℝ) (8683236851359 / 500000000000 : ℝ) := bound_mul hc7 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound ((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) (500312997809 / 250000000000 : ℝ) (1000626014453 / 500000000000 : ℝ) := bound_mul hc10 hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)) (500312997809 / 250000000000 : ℝ) (1000626014453 / 500000000000 : ℝ) := bound_mul hc11 hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (2 : ℝ) (2 : ℝ) (2 : ℝ) := bound_point _
  have hc14 : Bound ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ))) (500312997809 / 125000000000 : ℝ) (1000626014453 / 250000000000 : ℝ) := bound_mul hc13 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹ (124921797149 / 500000000000 : ℝ) (124921799501 / 500000000000 : ℝ) := bound_inv hc14 (by norm_num) (by norm_num) (by norm_num)
  have hc16 : Bound ((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) (4212037421 / 15625000000 : ℝ) (13478520027 / 50000000000 : ℝ) := bound_mul hc6 hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound ((r 3) * (r 3)) (299977127 / 200000000000 : ℝ) (749942857 / 500000000000 : ℝ) := bound_mul hc3 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (((((1 : ℝ) + (r 3)) * ((1 : ℝ) + (r 3))) * ((2 : ℝ) * (((((r 3) - (r 0)) * ((r 3) - (r 1))) * ((r 3) - (r 2))) * (1 : ℝ)))⁻¹) * ((r 3) * (r 3))) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := bound_mul hc16 hc17 (by norm_num [min_def]) (by norm_num [max_def])
  simpa [residue, Fin.prod_univ_four, pow_succ, div_eq_mul_inv] using hc18

private theorem cert_2_sign0_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (127 / 200 : ℝ)))) (-4517352871 / 1000000000000 : ℝ) (-225867641 / 50000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (127 / 200 : ℝ) (127 / 200 : ℝ) (127 / 200 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 2) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := cert_2_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (127 / 200 : ℝ)) (-353968574891 / 50000000000 : ℝ) (-1415874299437 / 200000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-353968574891 / 800000000000 : ℝ)) (80306697097 / 125000000000 : ℝ) (642453576951 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-353968574891 / 400000000000 : ℝ)) (51593324789 / 125000000000 : ℝ) (206373299269 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-353968574891 / 400000000000 : ℝ) = (-353968574891 / 800000000000 : ℝ) + (-353968574891 / 800000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-353968574891 / 200000000000 : ℝ)) (85179877209 / 500000000000 : ℝ) (34071950921 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-353968574891 / 200000000000 : ℝ) = (-353968574891 / 400000000000 : ℝ) + (-353968574891 / 400000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-353968574891 / 100000000000 : ℝ)) (1160897837 / 40000000000 : ℝ) (2902244599 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-353968574891 / 100000000000 : ℝ) = (-353968574891 / 200000000000 : ℝ) + (-353968574891 / 200000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-353968574891 / 50000000000 : ℝ)) (842302367 / 1000000000000 : ℝ) (210575593 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-353968574891 / 50000000000 : ℝ) = (-353968574891 / 100000000000 : ℝ) + (-353968574891 / 100000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-1415874299437 / 3200000000000 : ℝ)) (642453576801 / 1000000000000 : ℝ) (642453576977 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc10 : Bound (Real.exp (-1415874299437 / 1600000000000 : ℝ)) (51593324793 / 125000000000 : ℝ) (412746598571 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 1600000000000 : ℝ) = (-1415874299437 / 3200000000000 : ℝ) + (-1415874299437 / 3200000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-1415874299437 / 800000000000 : ℝ)) (42589938611 / 250000000000 : ℝ) (21294969329 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 800000000000 : ℝ) = (-1415874299437 / 1600000000000 : ℝ) + (-1415874299437 / 1600000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-1415874299437 / 400000000000 : ℝ)) (14511222967 / 500000000000 : ℝ) (29022445999 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 400000000000 : ℝ) = (-1415874299437 / 800000000000 : ℝ) + (-1415874299437 / 800000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-1415874299437 / 200000000000 : ℝ)) (842302367 / 1000000000000 : ℝ) (210575593 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 200000000000 : ℝ) = (-1415874299437 / 400000000000 : ℝ) + (-1415874299437 / 400000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp ((r 0) * (127 / 200 : ℝ))) (842302367 / 1000000000000 : ℝ) (210575593 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc8 hc13
  have hc15 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (127 / 200 : ℝ)))) (-4517352871 / 1000000000000 : ℝ) (-225867641 / 50000000000 : ℝ) := bound_mul hc2 hc14 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc15

private theorem cert_2_sign0_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (127 / 200 : ℝ)))) (5376639899 / 1000000000000 : ℝ) (1344159989 / 250000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (127 / 200 : ℝ) (127 / 200 : ℝ) (127 / 200 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 2) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := cert_2_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (127 / 200 : ℝ)) (-192227665201 / 200000000000 : ℝ) (-96113832537 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-192227665201 / 400000000000 : ℝ)) (618431303027 / 1000000000000 : ℝ) (618431303427 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-192227665201 / 200000000000 : ℝ)) (382457276563 / 1000000000000 : ℝ) (382457277059 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-192227665201 / 200000000000 : ℝ) = (-192227665201 / 400000000000 : ℝ) + (-192227665201 / 400000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-96113832537 / 200000000000 : ℝ)) (77303912903 / 125000000000 : ℝ) (618431303623 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-96113832537 / 100000000000 : ℝ)) (382457276807 / 1000000000000 : ℝ) (382457277301 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-96113832537 / 100000000000 : ℝ) = (-96113832537 / 200000000000 : ℝ) + (-96113832537 / 200000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 1) * (127 / 200 : ℝ))) (382457276563 / 1000000000000 : ℝ) (382457277301 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (127 / 200 : ℝ)))) (5376639899 / 1000000000000 : ℝ) (1344159989 / 250000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_2_sign0_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (127 / 200 : ℝ)))) (-648360291 / 500000000000 : ℝ) (-648360259 / 500000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (127 / 200 : ℝ) (127 / 200 : ℝ) (127 / 200 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 2) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := cert_2_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (127 / 200 : ℝ)) (-2429134207 / 50000000000 : ℝ) (-9716536701 / 200000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-2429134207 / 50000000000 : ℝ)) (952578572909 / 1000000000000 : ℝ) (95257857291 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-9716536701 / 200000000000 : ℝ)) (476289286757 / 500000000000 : ℝ) (190515714703 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (127 / 200 : ℝ))) (952578572909 / 1000000000000 : ℝ) (190515714703 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (127 / 200 : ℝ)))) (-648360291 / 500000000000 : ℝ) (-648360259 / 500000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_2_sign0_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (127 / 200 : ℝ)))) (82878279 / 200000000000 : ℝ) (103597857 / 250000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (127 / 200 : ℝ) (127 / 200 : ℝ) (127 / 200 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 2) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := cert_2_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (127 / 200 : ℝ)) (4918501339 / 200000000000 : ℝ) (2459250733 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (4918501339 / 200000000000 : ℝ)) (64056087287 / 62500000000 : ℝ) (1024897396593 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (2459250733 / 100000000000 : ℝ)) (1024897397243 / 1000000000000 : ℝ) (256224349311 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (127 / 200 : ℝ))) (64056087287 / 62500000000 : ℝ) (256224349311 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (127 / 200 : ℝ)))) (82878279 / 200000000000 : ℝ) (103597857 / 250000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_sign0 (r : Fin 4 → ℝ) (inside : box2.Inside r) : jet 2 (2 : ℝ) r (127 / 200 : ℝ) < (0 : ℝ) := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (127 / 200 : ℝ)))) (-4517352871 / 1000000000000 : ℝ) (-225867641 / 50000000000 : ℝ) := cert_2_sign0_term_0 r inside
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (127 / 200 : ℝ)))) (5376639899 / 1000000000000 : ℝ) (1344159989 / 250000000000 : ℝ) := cert_2_sign0_term_1 r inside
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (127 / 200 : ℝ)))) (-648360291 / 500000000000 : ℝ) (-648360259 / 500000000000 : ℝ) := cert_2_sign0_term_2 r inside
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (127 / 200 : ℝ)))) (82878279 / 200000000000 : ℝ) (103597857 / 250000000000 : ℝ) := cert_2_sign0_term_3 r inside
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (127 / 200 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (127 / 200 : ℝ))))) (214821757 / 250000000000 : ℝ) (26852723 / 31250000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (127 / 200 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (127 / 200 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (127 / 200 : ℝ))))) (-218716777 / 500000000000 : ℝ) (-218716691 / 500000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (127 / 200 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (127 / 200 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (127 / 200 : ℝ))))) + ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (127 / 200 : ℝ))))) (-23042159 / 1000000000000 : ℝ) (-11520977 / 500000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (2 : ℝ) r (127 / 200 : ℝ)) (-23042159 / 1000000000000 : ℝ) (-11520977 / 500000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

private theorem cert_2_sign1_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (637 / 1000 : ℝ)))) (-4417743043 / 1000000000000 : ℝ) (-4417742987 / 1000000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (637 / 1000 : ℝ) (637 / 1000 : ℝ) (637 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 2) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := cert_2_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (637 / 1000 : ℝ)) (-1775417182721 / 250000000000 : ℝ) (-7101668730247 / 1000000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1775417182721 / 4000000000000 : ℝ)) (2566235567 / 4000000000 : ℝ) (641558891931 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-1775417182721 / 2000000000000 : ℝ)) (411597811583 / 1000000000000 : ℝ) (51449726477 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 2000000000000 : ℝ) = (-1775417182721 / 4000000000000 : ℝ) + (-1775417182721 / 4000000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-1775417182721 / 1000000000000 : ℝ)) (169412758499 / 1000000000000 : ℝ) (42353189673 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 1000000000000 : ℝ) = (-1775417182721 / 2000000000000 : ℝ) + (-1775417182721 / 2000000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-1775417182721 / 500000000000 : ℝ)) (14350341371 / 500000000000 : ℝ) (3587585351 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 500000000000 : ℝ) = (-1775417182721 / 1000000000000 : ℝ) + (-1775417182721 / 1000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-1775417182721 / 250000000000 : ℝ)) (823729189 / 1000000000000 : ℝ) (411864597 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 250000000000 : ℝ) = (-1775417182721 / 500000000000 : ℝ) + (-1775417182721 / 500000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-7101668730247 / 16000000000000 : ℝ)) (2506089421 / 3906250000 : ℝ) (641558891957 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc10 : Bound (Real.exp (-7101668730247 / 8000000000000 : ℝ)) (12862431613 / 31250000000 : ℝ) (8231956237 / 20000000000 : ℝ) := bound_exp_step (by norm_num : (-7101668730247 / 8000000000000 : ℝ) = (-7101668730247 / 16000000000000 : ℝ) + (-7101668730247 / 16000000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-7101668730247 / 4000000000000 : ℝ)) (169412758527 / 1000000000000 : ℝ) (529414871 / 3125000000 : ℝ) := bound_exp_step (by norm_num : (-7101668730247 / 4000000000000 : ℝ) = (-7101668730247 / 8000000000000 : ℝ) + (-7101668730247 / 8000000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-7101668730247 / 2000000000000 : ℝ)) (28700682751 / 1000000000000 : ℝ) (14350341409 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-7101668730247 / 2000000000000 : ℝ) = (-7101668730247 / 4000000000000 : ℝ) + (-7101668730247 / 4000000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-7101668730247 / 1000000000000 : ℝ)) (82372919 / 100000000000 : ℝ) (164745839 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-7101668730247 / 1000000000000 : ℝ) = (-7101668730247 / 2000000000000 : ℝ) + (-7101668730247 / 2000000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp ((r 0) * (637 / 1000 : ℝ))) (823729189 / 1000000000000 : ℝ) (164745839 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc8 hc13
  have hc15 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (637 / 1000 : ℝ)))) (-4417743043 / 1000000000000 : ℝ) (-4417742987 / 1000000000000 : ℝ) := bound_mul hc2 hc14 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc15

private theorem cert_2_sign1_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (637 / 1000 : ℝ)))) (2680194153 / 500000000000 : ℝ) (5360388363 / 1000000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (637 / 1000 : ℝ) (637 / 1000 : ℝ) (637 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 2) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := cert_2_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (637 / 1000 : ℝ)) (-964165533331 / 1000000000000 : ℝ) (-482082766347 / 500000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-964165533331 / 2000000000000 : ℝ)) (38593496949 / 62500000000 : ℝ) (154373987899 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-964165533331 / 1000000000000 : ℝ)) (5957832027 / 15625000000 : ℝ) (190650625119 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-964165533331 / 1000000000000 : ℝ) = (-964165533331 / 2000000000000 : ℝ) + (-964165533331 / 2000000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-482082766347 / 1000000000000 : ℝ)) (30874797569 / 50000000000 : ℝ) (38593496987 / 62500000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-482082766347 / 500000000000 : ℝ)) (38130124997 / 100000000000 : ℝ) (4766265631 / 12500000000 : ℝ) := bound_exp_step (by norm_num : (-482082766347 / 500000000000 : ℝ) = (-482082766347 / 1000000000000 : ℝ) + (-482082766347 / 1000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 1) * (637 / 1000 : ℝ))) (5957832027 / 15625000000 : ℝ) (4766265631 / 12500000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (637 / 1000 : ℝ)))) (2680194153 / 500000000000 : ℝ) (5360388363 / 1000000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_2_sign1_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (637 / 1000 : ℝ)))) (-648261089 / 500000000000 : ℝ) (-648261057 / 500000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (637 / 1000 : ℝ) (637 / 1000 : ℝ) (637 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 2) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := cert_2_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (637 / 1000 : ℝ)) (-12183925117 / 250000000000 : ℝ) (-48735699831 / 1000000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-12183925117 / 250000000000 : ℝ)) (190486564797 / 200000000000 : ℝ) (476216411993 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-48735699831 / 1000000000000 : ℝ)) (59527051537 / 62500000000 : ℝ) (952432824593 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (637 / 1000 : ℝ))) (190486564797 / 200000000000 : ℝ) (952432824593 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (637 / 1000 : ℝ)))) (-648261089 / 500000000000 : ℝ) (-648261057 / 500000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_2_sign1_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (637 / 1000 : ℝ)))) (207211747 / 500000000000 : ℝ) (414423527 / 1000000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (637 / 1000 : ℝ) (637 / 1000 : ℝ) (637 / 1000 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 2) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := cert_2_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (637 / 1000 : ℝ)) (24669963409 / 1000000000000 : ℝ) (12334982023 / 500000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (24669963409 / 1000000000000 : ℝ)) (1024976784851 / 1000000000000 : ℝ) (256244196213 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (12334982023 / 500000000000 : ℝ)) (32030524547 / 31250000000 : ℝ) (204995357101 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (637 / 1000 : ℝ))) (1024976784851 / 1000000000000 : ℝ) (204995357101 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (637 / 1000 : ℝ)))) (207211747 / 500000000000 : ℝ) (414423527 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_sign1 (r : Fin 4 → ℝ) (inside : box2.Inside r) : (0 : ℝ) < jet 2 (2 : ℝ) r (637 / 1000 : ℝ) := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (637 / 1000 : ℝ)))) (-4417743043 / 1000000000000 : ℝ) (-4417742987 / 1000000000000 : ℝ) := cert_2_sign1_term_0 r inside
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (637 / 1000 : ℝ)))) (2680194153 / 500000000000 : ℝ) (5360388363 / 1000000000000 : ℝ) := cert_2_sign1_term_1 r inside
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (637 / 1000 : ℝ)))) (-648261089 / 500000000000 : ℝ) (-648261057 / 500000000000 : ℝ) := cert_2_sign1_term_2 r inside
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (637 / 1000 : ℝ)))) (207211747 / 500000000000 : ℝ) (414423527 / 1000000000000 : ℝ) := cert_2_sign1_term_3 r inside
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (637 / 1000 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (637 / 1000 : ℝ))))) (942645263 / 1000000000000 : ℝ) (7364417 / 7812500000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (637 / 1000 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (637 / 1000 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (637 / 1000 : ℝ))))) (-70775383 / 200000000000 : ℝ) (-176938369 / 500000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (637 / 1000 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (637 / 1000 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (637 / 1000 : ℝ))))) + ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (637 / 1000 : ℝ))))) (60546579 / 1000000000000 : ℝ) (60546789 / 1000000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (2 : ℝ) r (637 / 1000 : ℝ)) (60546579 / 1000000000000 : ℝ) (60546789 / 1000000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (0 : ℝ) < (60546579 / 1000000000000 : ℝ)).trans_le value.1

private theorem cert_2_sign2_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (97 / 50 : ℝ)))) (-2173 / 1000000000000 : ℝ) (-1083 / 500000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (97 / 50 : ℝ) (97 / 50 : ℝ) (97 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 2) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := cert_2_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (97 / 50 : ℝ)) (-270353950901 / 12500000000 : ℝ) (-1081415803507 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-270353950901 / 800000000000 : ℝ)) (713236341569 / 1000000000000 : ℝ) (356618170791 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-270353950901 / 400000000000 : ℝ)) (254353039467 / 500000000000 : ℝ) (254353039477 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-270353950901 / 400000000000 : ℝ) = (-270353950901 / 800000000000 : ℝ) + (-270353950901 / 800000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-270353950901 / 200000000000 : ℝ)) (32347734343 / 125000000000 : ℝ) (51756374953 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-270353950901 / 200000000000 : ℝ) = (-270353950901 / 400000000000 : ℝ) + (-270353950901 / 400000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-270353950901 / 100000000000 : ℝ)) (8371007337 / 125000000000 : ℝ) (66968058707 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-270353950901 / 100000000000 : ℝ) = (-270353950901 / 200000000000 : ℝ) + (-270353950901 / 200000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-270353950901 / 50000000000 : ℝ)) (896944177 / 200000000000 : ℝ) (4484720887 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-270353950901 / 50000000000 : ℝ) = (-270353950901 / 100000000000 : ℝ) + (-270353950901 / 100000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-270353950901 / 25000000000 : ℝ)) (20112721 / 1000000000000 : ℝ) (10056361 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-270353950901 / 25000000000 : ℝ) = (-270353950901 / 50000000000 : ℝ) + (-270353950901 / 50000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-270353950901 / 12500000000 : ℝ)) (101 / 250000000000 : ℝ) (81 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-270353950901 / 12500000000 : ℝ) = (-270353950901 / 25000000000 : ℝ) + (-270353950901 / 25000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-1081415803507 / 3200000000000 : ℝ)) (71323634159 / 100000000000 : ℝ) (713236341603 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc12 : Bound (Real.exp (-1081415803507 / 1600000000000 : ℝ)) (127176519741 / 250000000000 : ℝ) (63588259873 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1081415803507 / 1600000000000 : ℝ) = (-1081415803507 / 3200000000000 : ℝ) + (-1081415803507 / 3200000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-1081415803507 / 800000000000 : ℝ)) (129390937387 / 500000000000 : ℝ) (64695468699 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1081415803507 / 800000000000 : ℝ) = (-1081415803507 / 1600000000000 : ℝ) + (-1081415803507 / 1600000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-1081415803507 / 400000000000 : ℝ)) (66968058711 / 1000000000000 : ℝ) (66968058723 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1081415803507 / 400000000000 : ℝ) = (-1081415803507 / 800000000000 : ℝ) + (-1081415803507 / 800000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-1081415803507 / 200000000000 : ℝ)) (4484720887 / 1000000000000 : ℝ) (448472089 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-1081415803507 / 200000000000 : ℝ) = (-1081415803507 / 400000000000 : ℝ) + (-1081415803507 / 400000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-1081415803507 / 100000000000 : ℝ)) (20112721 / 1000000000000 : ℝ) (10056361 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-1081415803507 / 100000000000 : ℝ) = (-1081415803507 / 200000000000 : ℝ) + (-1081415803507 / 200000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-1081415803507 / 50000000000 : ℝ)) (101 / 250000000000 : ℝ) (81 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-1081415803507 / 50000000000 : ℝ) = (-1081415803507 / 100000000000 : ℝ) + (-1081415803507 / 100000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp ((r 0) * (97 / 50 : ℝ))) (101 / 250000000000 : ℝ) (81 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc10 hc17
  have hc19 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (97 / 50 : ℝ)))) (-2173 / 1000000000000 : ℝ) (-1083 / 500000000000 : ℝ) := bound_mul hc2 hc18 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc19

private theorem cert_2_sign2_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (97 / 50 : ℝ)))) (9323513 / 12500000000 : ℝ) (745881049 / 1000000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (97 / 50 : ℝ) (97 / 50 : ℝ) (97 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 2) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := cert_2_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (97 / 50 : ℝ)) (-146819555311 / 50000000000 : ℝ) (-73409777607 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-146819555311 / 400000000000 : ℝ)) (86596971947 / 125000000000 : ℝ) (173193943901 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-146819555311 / 200000000000 : ℝ)) (59992284403 / 125000000000 : ℝ) (7499035551 / 15625000000 : ℝ) := bound_exp_step (by norm_num : (-146819555311 / 200000000000 : ℝ) = (-146819555311 / 400000000000 : ℝ) + (-146819555311 / 400000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-146819555311 / 100000000000 : ℝ)) (28792593503 / 125000000000 : ℝ) (7198148377 / 31250000000 : ℝ) := bound_exp_step (by norm_num : (-146819555311 / 100000000000 : ℝ) = (-146819555311 / 200000000000 : ℝ) + (-146819555311 / 200000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-146819555311 / 50000000000 : ℝ)) (265284301 / 5000000000 : ℝ) (53056860219 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-146819555311 / 50000000000 : ℝ) = (-146819555311 / 100000000000 : ℝ) + (-146819555311 / 100000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-73409777607 / 200000000000 : ℝ)) (1353077687 / 1953125000 : ℝ) (173193943943 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc9 : Bound (Real.exp (-73409777607 / 100000000000 : ℝ)) (479938275457 / 1000000000000 : ℝ) (479938275497 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-73409777607 / 100000000000 : ℝ) = (-73409777607 / 200000000000 : ℝ) + (-73409777607 / 200000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-73409777607 / 50000000000 : ℝ)) (28792593531 / 125000000000 : ℝ) (224942137 / 976562500 : ℝ) := bound_exp_step (by norm_num : (-73409777607 / 50000000000 : ℝ) = (-73409777607 / 100000000000 : ℝ) + (-73409777607 / 100000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-73409777607 / 25000000000 : ℝ)) (53056860303 / 1000000000000 : ℝ) (26528430161 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-73409777607 / 25000000000 : ℝ) = (-73409777607 / 50000000000 : ℝ) + (-73409777607 / 50000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp ((r 1) * (97 / 50 : ℝ))) (265284301 / 5000000000 : ℝ) (26528430161 / 500000000000 : ℝ) := bound_exp_of_ends hc3 hc7 hc11
  have hc13 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (97 / 50 : ℝ)))) (9323513 / 12500000000 : ℝ) (745881049 / 1000000000000 : ℝ) := bound_mul hc2 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc13

private theorem cert_2_sign2_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (97 / 50 : ℝ)))) (-23470107 / 20000000000 : ℝ) (-1173505291 / 1000000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (97 / 50 : ℝ) (97 / 50 : ℝ) (97 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 2) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := cert_2_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (97 / 50 : ℝ)) (-1855322977 / 12500000000 : ℝ) (-7421291811 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1855322977 / 12500000000 : ℝ)) (862063937047 / 1000000000000 : ℝ) (107757992131 / 125000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-7421291811 / 50000000000 : ℝ)) (5387899617 / 6250000000 : ℝ) (862063938721 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (97 / 50 : ℝ))) (862063937047 / 1000000000000 : ℝ) (862063938721 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (97 / 50 : ℝ)))) (-23470107 / 20000000000 : ℝ) (-1173505291 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_2_sign2_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (97 / 50 : ℝ)))) (17434929 / 40000000000 : ℝ) (21793663 / 50000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (97 / 50 : ℝ) (97 / 50 : ℝ) (97 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 2) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := cert_2_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (97 / 50 : ℝ)) (3756650629 / 50000000000 : ℝ) (1878325363 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (3756650629 / 50000000000 : ℝ)) (269506883143 / 250000000000 : ℝ) (1078027532573 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (1878325363 / 25000000000 : ℝ)) (1078027534663 / 1000000000000 : ℝ) (134753441833 / 125000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (97 / 50 : ℝ))) (269506883143 / 250000000000 : ℝ) (134753441833 / 125000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (97 / 50 : ℝ)))) (17434929 / 40000000000 : ℝ) (21793663 / 50000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_sign2 (r : Fin 4 → ℝ) (inside : box2.Inside r) : (0 : ℝ) < jet 2 (2 : ℝ) r (97 / 50 : ℝ) := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (97 / 50 : ℝ)))) (-2173 / 1000000000000 : ℝ) (-1083 / 500000000000 : ℝ) := cert_2_sign2_term_0 r inside
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (97 / 50 : ℝ)))) (9323513 / 12500000000 : ℝ) (745881049 / 1000000000000 : ℝ) := cert_2_sign2_term_1 r inside
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (97 / 50 : ℝ)))) (-23470107 / 20000000000 : ℝ) (-1173505291 / 1000000000000 : ℝ) := cert_2_sign2_term_2 r inside
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (97 / 50 : ℝ)))) (17434929 / 40000000000 : ℝ) (21793663 / 50000000000 : ℝ) := cert_2_sign2_term_3 r inside
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (97 / 50 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (97 / 50 : ℝ))))) (745878867 / 1000000000000 : ℝ) (745878883 / 1000000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (97 / 50 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (97 / 50 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (97 / 50 : ℝ))))) (-427626483 / 1000000000000 : ℝ) (-53453301 / 125000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (97 / 50 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (97 / 50 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (97 / 50 : ℝ))))) + ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (97 / 50 : ℝ))))) (4123371 / 500000000000 : ℝ) (2061713 / 250000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (2 : ℝ) r (97 / 50 : ℝ)) (4123371 / 500000000000 : ℝ) (2061713 / 250000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (0 : ℝ) < (4123371 / 500000000000 : ℝ)).trans_le value.1

private theorem cert_2_sign3_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (49 / 25 : ℝ)))) (-869 / 500000000000 : ℝ) (-433 / 250000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (49 / 25 : ℝ) (49 / 25 : ℝ) (49 / 25 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 2) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := cert_2_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (49 / 25 : ℝ)) (-136570552517 / 6250000000 : ℝ) (-546282210019 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-136570552517 / 400000000000 : ℝ)) (177688947651 / 250000000000 : ℝ) (355377895309 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-136570552517 / 200000000000 : ℝ)) (505173793877 / 1000000000000 : ℝ) (252586896949 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-136570552517 / 200000000000 : ℝ) = (-136570552517 / 400000000000 : ℝ) + (-136570552517 / 400000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-136570552517 / 100000000000 : ℝ)) (12760028101 / 50000000000 : ℝ) (127600281021 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-136570552517 / 100000000000 : ℝ) = (-136570552517 / 200000000000 : ℝ) + (-136570552517 / 200000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-136570552517 / 50000000000 : ℝ)) (13025465371 / 200000000000 : ℝ) (65127326867 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-136570552517 / 50000000000 : ℝ) = (-136570552517 / 100000000000 : ℝ) + (-136570552517 / 100000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-136570552517 / 25000000000 : ℝ)) (4241568703 / 1000000000000 : ℝ) (848313741 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-136570552517 / 25000000000 : ℝ) = (-136570552517 / 50000000000 : ℝ) + (-136570552517 / 50000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-136570552517 / 12500000000 : ℝ)) (3598181 / 200000000000 : ℝ) (8995453 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-136570552517 / 12500000000 : ℝ) = (-136570552517 / 25000000000 : ℝ) + (-136570552517 / 25000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-136570552517 / 6250000000 : ℝ)) (323 / 1000000000000 : ℝ) (81 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-136570552517 / 6250000000 : ℝ) = (-136570552517 / 12500000000 : ℝ) + (-136570552517 / 12500000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-546282210019 / 1600000000000 : ℝ)) (355377895313 / 500000000000 : ℝ) (8884447383 / 12500000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc12 : Bound (Real.exp (-546282210019 / 800000000000 : ℝ)) (126293448477 / 250000000000 : ℝ) (505173793929 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-546282210019 / 800000000000 : ℝ) = (-546282210019 / 1600000000000 : ℝ) + (-546282210019 / 1600000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-546282210019 / 400000000000 : ℝ)) (255200562051 / 1000000000000 : ℝ) (255200562073 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-546282210019 / 400000000000 : ℝ) = (-546282210019 / 800000000000 : ℝ) + (-546282210019 / 800000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-546282210019 / 200000000000 : ℝ)) (65127326871 / 1000000000000 : ℝ) (65127326883 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-546282210019 / 200000000000 : ℝ) = (-546282210019 / 400000000000 : ℝ) + (-546282210019 / 400000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-546282210019 / 100000000000 : ℝ)) (848313741 / 200000000000 : ℝ) (4241568707 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-546282210019 / 100000000000 : ℝ) = (-546282210019 / 200000000000 : ℝ) + (-546282210019 / 200000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-546282210019 / 50000000000 : ℝ)) (3598181 / 200000000000 : ℝ) (8995453 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-546282210019 / 50000000000 : ℝ) = (-546282210019 / 100000000000 : ℝ) + (-546282210019 / 100000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-546282210019 / 25000000000 : ℝ)) (323 / 1000000000000 : ℝ) (81 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-546282210019 / 25000000000 : ℝ) = (-546282210019 / 50000000000 : ℝ) + (-546282210019 / 50000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp ((r 0) * (49 / 25 : ℝ))) (323 / 1000000000000 : ℝ) (81 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc10 hc17
  have hc19 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (49 / 25 : ℝ)))) (-869 / 500000000000 : ℝ) (-433 / 250000000000 : ℝ) := bound_mul hc2 hc18 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc19

private theorem cert_2_sign3_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (49 / 25 : ℝ)))) (361820007 / 500000000000 : ℝ) (723640023 / 1000000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (49 / 25 : ℝ) (49 / 25 : ℝ) (49 / 25 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 2) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := cert_2_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (49 / 25 : ℝ)) (-74166579487 / 25000000000 : ℝ) (-37083289719 / 12500000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-74166579487 / 200000000000 : ℝ)) (345079629639 / 500000000000 : ℝ) (172539814827 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-74166579487 / 100000000000 : ℝ)) (476319803167 / 1000000000000 : ℝ) (476319803209 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-74166579487 / 100000000000 : ℝ) = (-74166579487 / 200000000000 : ℝ) + (-74166579487 / 200000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-74166579487 / 50000000000 : ℝ)) (226880554889 / 1000000000000 : ℝ) (22688055493 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-74166579487 / 50000000000 : ℝ) = (-74166579487 / 100000000000 : ℝ) + (-74166579487 / 100000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-74166579487 / 25000000000 : ℝ)) (25737393093 / 500000000000 : ℝ) (25737393103 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-74166579487 / 25000000000 : ℝ) = (-74166579487 / 50000000000 : ℝ) + (-74166579487 / 50000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-37083289719 / 100000000000 : ℝ)) (690159259447 / 1000000000000 : ℝ) (690159259477 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc9 : Bound (Real.exp (-37083289719 / 50000000000 : ℝ)) (2381599017 / 5000000000 : ℝ) (238159901721 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-37083289719 / 50000000000 : ℝ) = (-37083289719 / 100000000000 : ℝ) + (-37083289719 / 100000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-37083289719 / 25000000000 : ℝ)) (226880555111 / 1000000000000 : ℝ) (14180034697 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-37083289719 / 25000000000 : ℝ) = (-37083289719 / 50000000000 : ℝ) + (-37083289719 / 50000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-37083289719 / 12500000000 : ℝ)) (51474786287 / 1000000000000 : ℝ) (51474786307 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-37083289719 / 12500000000 : ℝ) = (-37083289719 / 25000000000 : ℝ) + (-37083289719 / 25000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp ((r 1) * (49 / 25 : ℝ))) (25737393093 / 500000000000 : ℝ) (51474786307 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc7 hc11
  have hc13 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (49 / 25 : ℝ)))) (361820007 / 500000000000 : ℝ) (723640023 / 1000000000000 : ℝ) := bound_mul hc2 hc12 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc13

private theorem cert_2_sign3_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (49 / 25 : ℝ)))) (-292927767 / 250000000000 : ℝ) (-1171711009 / 1000000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (49 / 25 : ℝ) (49 / 25 : ℝ) (49 / 25 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 2) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := cert_2_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (49 / 25 : ℝ)) (-937225009 / 6250000000 : ℝ) (-3748899987 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-937225009 / 6250000000 : ℝ)) (860745847169 / 1000000000000 : ℝ) (86074584717 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-3748899987 / 25000000000 : ℝ)) (107593231107 / 125000000000 : ℝ) (860745848857 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * (49 / 25 : ℝ))) (860745847169 / 1000000000000 : ℝ) (860745848857 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (49 / 25 : ℝ)))) (-292927767 / 250000000000 : ℝ) (-1171711009 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_2_sign3_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (49 / 25 : ℝ)))) (436210969 / 1000000000000 : ℝ) (109052751 / 250000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (49 / 25 : ℝ) (49 / 25 : ℝ) (49 / 25 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 2) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := cert_2_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (49 / 25 : ℝ)) (1897689493 / 25000000000 : ℝ) (948844771 / 12500000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (1897689493 / 25000000000 : ℝ)) (1078862860741 / 1000000000000 : ℝ) (539431430371 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (948844771 / 12500000000 : ℝ)) (134857857857 / 125000000000 : ℝ) (1078862862857 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (49 / 25 : ℝ))) (1078862860741 / 1000000000000 : ℝ) (1078862862857 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (49 / 25 : ℝ)))) (436210969 / 1000000000000 : ℝ) (109052751 / 250000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_sign3 (r : Fin 4 → ℝ) (inside : box2.Inside r) : jet 2 (2 : ℝ) r (49 / 25 : ℝ) < (0 : ℝ) := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (49 / 25 : ℝ)))) (-869 / 500000000000 : ℝ) (-433 / 250000000000 : ℝ) := cert_2_sign3_term_0 r inside
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (49 / 25 : ℝ)))) (361820007 / 500000000000 : ℝ) (723640023 / 1000000000000 : ℝ) := cert_2_sign3_term_1 r inside
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (49 / 25 : ℝ)))) (-292927767 / 250000000000 : ℝ) (-1171711009 / 1000000000000 : ℝ) := cert_2_sign3_term_2 r inside
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (49 / 25 : ℝ)))) (436210969 / 1000000000000 : ℝ) (109052751 / 250000000000 : ℝ) := cert_2_sign3_term_3 r inside
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (49 / 25 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (49 / 25 : ℝ))))) (180909569 / 250000000000 : ℝ) (723638291 / 1000000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (49 / 25 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (49 / 25 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (49 / 25 : ℝ))))) (-56009099 / 125000000000 : ℝ) (-224036359 / 500000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (49 / 25 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (49 / 25 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (49 / 25 : ℝ))))) + ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (49 / 25 : ℝ))))) (-11861823 / 1000000000000 : ℝ) (-5930857 / 500000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (2 : ℝ) r (49 / 25 : ℝ)) (-11861823 / 1000000000000 : ℝ) (-5930857 / 500000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

private theorem cert_2_sign4_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1053 / 100 : ℝ)))) (-3 / 500000000000 : ℝ) (0 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (1053 / 100 : ℝ) (1053 / 100 : ℝ) (1053 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 2) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := cert_2_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (1053 / 100 : ℝ)) (-2934873302049 / 25000000000 : ℝ) (-11739493207143 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-2934873302049 / 6400000000000 : ℝ)) (316092263669 / 500000000000 : ℝ) (158046131897 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-2934873302049 / 3200000000000 : ℝ)) (79931455321 / 200000000000 : ℝ) (199828638461 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 3200000000000 : ℝ) = (-2934873302049 / 6400000000000 : ℝ) + (-2934873302049 / 6400000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-2934873302049 / 1600000000000 : ℝ)) (159725938743 / 1000000000000 : ℝ) (159725938997 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 1600000000000 : ℝ) = (-2934873302049 / 3200000000000 : ℝ) + (-2934873302049 / 3200000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-2934873302049 / 800000000000 : ℝ)) (25512375507 / 1000000000000 : ℝ) (25512375589 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 800000000000 : ℝ) = (-2934873302049 / 1600000000000 : ℝ) + (-2934873302049 / 1600000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-2934873302049 / 400000000000 : ℝ)) (81360163 / 125000000000 : ℝ) (650881309 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 400000000000 : ℝ) = (-2934873302049 / 800000000000 : ℝ) + (-2934873302049 / 800000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-2934873302049 / 200000000000 : ℝ)) (211823 / 500000000000 : ℝ) (423647 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 200000000000 : ℝ) = (-2934873302049 / 400000000000 : ℝ) + (-2934873302049 / 400000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-2934873302049 / 100000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 100000000000 : ℝ) = (-2934873302049 / 200000000000 : ℝ) + (-2934873302049 / 200000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-2934873302049 / 50000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 50000000000 : ℝ) = (-2934873302049 / 100000000000 : ℝ) + (-2934873302049 / 100000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-2934873302049 / 25000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-2934873302049 / 25000000000 : ℝ) = (-2934873302049 / 50000000000 : ℝ) + (-2934873302049 / 50000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-11739493207143 / 25600000000000 : ℝ)) (158046131841 / 250000000000 : ℝ) (316092263807 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc14 : Bound (Real.exp (-11739493207143 / 12800000000000 : ℝ)) (199828638319 / 500000000000 : ℝ) (79931455391 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 12800000000000 : ℝ) = (-11739493207143 / 25600000000000 : ℝ) + (-11739493207143 / 25600000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-11739493207143 / 6400000000000 : ℝ)) (159725938769 / 1000000000000 : ℝ) (9982871189 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 6400000000000 : ℝ) = (-11739493207143 / 12800000000000 : ℝ) + (-11739493207143 / 12800000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-11739493207143 / 3200000000000 : ℝ)) (5102475103 / 200000000000 : ℝ) (12756187799 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 3200000000000 : ℝ) = (-11739493207143 / 6400000000000 : ℝ) + (-11739493207143 / 6400000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-11739493207143 / 1600000000000 : ℝ)) (81360163 / 125000000000 : ℝ) (650881309 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 1600000000000 : ℝ) = (-11739493207143 / 3200000000000 : ℝ) + (-11739493207143 / 3200000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-11739493207143 / 800000000000 : ℝ)) (211823 / 500000000000 : ℝ) (423647 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 800000000000 : ℝ) = (-11739493207143 / 1600000000000 : ℝ) + (-11739493207143 / 1600000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-11739493207143 / 400000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 400000000000 : ℝ) = (-11739493207143 / 800000000000 : ℝ) + (-11739493207143 / 800000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp (-11739493207143 / 200000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 200000000000 : ℝ) = (-11739493207143 / 400000000000 : ℝ) + (-11739493207143 / 400000000000 : ℝ)) hc19 (by norm_num [min_def]) (by norm_num [max_def])
  have hc21 : Bound (Real.exp (-11739493207143 / 100000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 100000000000 : ℝ) = (-11739493207143 / 200000000000 : ℝ) + (-11739493207143 / 200000000000 : ℝ)) hc20 (by norm_num [min_def]) (by norm_num [max_def])
  have hc22 : Bound (Real.exp ((r 0) * (1053 / 100 : ℝ))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc12 hc21
  have hc23 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1053 / 100 : ℝ)))) (-3 / 500000000000 : ℝ) (0 : ℝ) := bound_mul hc2 hc22 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc23

private theorem cert_2_sign4_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1053 / 100 : ℝ)))) (841 / 500000000000 : ℝ) (1683 / 1000000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (1053 / 100 : ℝ) (1053 / 100 : ℝ) (1053 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 2) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := cert_2_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (1053 / 100 : ℝ)) (-1593824657139 / 100000000000 : ℝ) (-796912328043 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1593824657139 / 3200000000000 : ℝ)) (303851134459 / 500000000000 : ℝ) (37981391843 / 62500000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-1593824657139 / 1600000000000 : ℝ)) (11540688989 / 31250000000 : ℝ) (369302048341 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1593824657139 / 1600000000000 : ℝ) = (-1593824657139 / 3200000000000 : ℝ) + (-1593824657139 / 3200000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-1593824657139 / 800000000000 : ℝ)) (136384002397 / 1000000000000 : ℝ) (136384002909 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1593824657139 / 800000000000 : ℝ) = (-1593824657139 / 1600000000000 : ℝ) + (-1593824657139 / 1600000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-1593824657139 / 400000000000 : ℝ)) (18600596109 / 1000000000000 : ℝ) (14880477 / 800000000 : ℝ) := bound_exp_step (by norm_num : (-1593824657139 / 400000000000 : ℝ) = (-1593824657139 / 800000000000 : ℝ) + (-1593824657139 / 800000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-1593824657139 / 200000000000 : ℝ)) (13839287 / 40000000000 : ℝ) (345982181 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1593824657139 / 200000000000 : ℝ) = (-1593824657139 / 400000000000 : ℝ) + (-1593824657139 / 400000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-1593824657139 / 100000000000 : ℝ)) (119703 / 1000000000000 : ℝ) (14963 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1593824657139 / 100000000000 : ℝ) = (-1593824657139 / 200000000000 : ℝ) + (-1593824657139 / 200000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-796912328043 / 1600000000000 : ℝ)) (303851134559 / 500000000000 : ℝ) (75962783711 / 125000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-796912328043 / 800000000000 : ℝ)) (369302047891 / 1000000000000 : ℝ) (46162756073 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 800000000000 : ℝ) = (-796912328043 / 1600000000000 : ℝ) + (-796912328043 / 1600000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-796912328043 / 400000000000 : ℝ)) (8524000161 / 62500000000 : ℝ) (136384003089 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 400000000000 : ℝ) = (-796912328043 / 800000000000 : ℝ) + (-796912328043 / 800000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-796912328043 / 200000000000 : ℝ)) (9300298079 / 500000000000 : ℝ) (18600596299 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 200000000000 : ℝ) = (-796912328043 / 400000000000 : ℝ) + (-796912328043 / 400000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-796912328043 / 100000000000 : ℝ)) (345982177 / 1000000000000 : ℝ) (345982183 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 100000000000 : ℝ) = (-796912328043 / 200000000000 : ℝ) + (-796912328043 / 200000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-796912328043 / 50000000000 : ℝ)) (119703 / 1000000000000 : ℝ) (14963 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 50000000000 : ℝ) = (-796912328043 / 100000000000 : ℝ) + (-796912328043 / 100000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 1) * (1053 / 100 : ℝ))) (119703 / 1000000000000 : ℝ) (14963 / 125000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1053 / 100 : ℝ)))) (841 / 500000000000 : ℝ) (1683 / 1000000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_2_sign4_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1053 / 100 : ℝ)))) (-12164507 / 20000000000 : ℝ) (-608225313 / 1000000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (1053 / 100 : ℝ) (1053 / 100 : ℝ) (1053 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 2) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := cert_2_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (1053 / 100 : ℝ)) (-20140774173 / 25000000000 : ℝ) (-80563095639 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-20140774173 / 50000000000 : ℝ)) (668435425273 / 1000000000000 : ℝ) (334217712671 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-20140774173 / 25000000000 : ℝ)) (446805917759 / 1000000000000 : ℝ) (446805917853 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-20140774173 / 25000000000 : ℝ) = (-20140774173 / 50000000000 : ℝ) + (-20140774173 / 50000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-80563095639 / 200000000000 : ℝ)) (83554428599 / 125000000000 : ℝ) (668435428861 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-80563095639 / 100000000000 : ℝ)) (13962685077 / 31250000000 : ℝ) (446805922557 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-80563095639 / 100000000000 : ℝ) = (-80563095639 / 200000000000 : ℝ) + (-80563095639 / 200000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 2) * (1053 / 100 : ℝ))) (446805917759 / 1000000000000 : ℝ) (446805922557 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1053 / 100 : ℝ)))) (-12164507 / 20000000000 : ℝ) (-608225313 / 1000000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_2_sign4_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1053 / 100 : ℝ)))) (303955357 / 500000000000 : ℝ) (37994423 / 62500000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (1053 / 100 : ℝ) (1053 / 100 : ℝ) (1053 / 100 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 2) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := cert_2_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (1053 / 100 : ℝ)) (40780959921 / 100000000000 : ℝ) (20390480487 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (40780959921 / 100000000000 : ℝ)) (37588021557 / 25000000000 : ℝ) (751760431179 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (20390480487 / 50000000000 : ℝ)) (46985027441 / 31250000000 : ℝ) (150352087819 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (1053 / 100 : ℝ))) (37588021557 / 25000000000 : ℝ) (150352087819 / 100000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1053 / 100 : ℝ)))) (303955357 / 500000000000 : ℝ) (37994423 / 62500000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_sign4 (r : Fin 4 → ℝ) (inside : box2.Inside r) : jet 2 (2 : ℝ) r (1053 / 100 : ℝ) < (0 : ℝ) := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1053 / 100 : ℝ)))) (-3 / 500000000000 : ℝ) (0 : ℝ) := cert_2_sign4_term_0 r inside
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1053 / 100 : ℝ)))) (841 / 500000000000 : ℝ) (1683 / 1000000000000 : ℝ) := cert_2_sign4_term_1 r inside
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1053 / 100 : ℝ)))) (-12164507 / 20000000000 : ℝ) (-608225313 / 1000000000000 : ℝ) := cert_2_sign4_term_2 r inside
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1053 / 100 : ℝ)))) (303955357 / 500000000000 : ℝ) (37994423 / 62500000000 : ℝ) := cert_2_sign4_term_3 r inside
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1053 / 100 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1053 / 100 : ℝ))))) (419 / 250000000000 : ℝ) (1683 / 1000000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1053 / 100 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1053 / 100 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1053 / 100 : ℝ))))) (-304111837 / 500000000000 : ℝ) (-60822363 / 100000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (1053 / 100 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (1053 / 100 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (1053 / 100 : ℝ))))) + ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (1053 / 100 : ℝ))))) (-489 / 1562500000 : ℝ) (-156431 / 500000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (2 : ℝ) r (1053 / 100 : ℝ)) (-489 / 1562500000 : ℝ) (-156431 / 500000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

private theorem cert_2_sign5_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (527 / 50 : ℝ)))) (-3 / 500000000000 : ℝ) (0 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound (527 / 50 : ℝ) (527 / 50 : ℝ) (527 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 2) (-5363101210117 / 1000000000000 : ℝ) (-5363101182307 / 1000000000000 : ℝ) := cert_2_coeff_2_0 r inside
  have hc3 : Bound ((r 0) * (527 / 50 : ℝ)) (-1468830228091 / 12500000000 : ℝ) (-5875320911837 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1468830228091 / 3200000000000 : ℝ)) (157977318861 / 250000000000 : ℝ) (631909275697 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-1468830228091 / 1600000000000 : ℝ)) (49913666549 / 125000000000 : ℝ) (49913666589 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 1600000000000 : ℝ) = (-1468830228091 / 3200000000000 : ℝ) + (-1468830228091 / 3200000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-1468830228091 / 800000000000 : ℝ)) (31889588587 / 200000000000 : ℝ) (159447943191 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 800000000000 : ℝ) = (-1468830228091 / 1600000000000 : ℝ) + (-1468830228091 / 1600000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-1468830228091 / 400000000000 : ℝ)) (12711823253 / 500000000000 : ℝ) (6355911647 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 400000000000 : ℝ) = (-1468830228091 / 800000000000 : ℝ) + (-1468830228091 / 800000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-1468830228091 / 200000000000 : ℝ)) (646361801 / 1000000000000 : ℝ) (323180903 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 200000000000 : ℝ) = (-1468830228091 / 400000000000 : ℝ) + (-1468830228091 / 400000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-1468830228091 / 100000000000 : ℝ)) (417783 / 1000000000000 : ℝ) (52223 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 100000000000 : ℝ) = (-1468830228091 / 200000000000 : ℝ) + (-1468830228091 / 200000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-1468830228091 / 50000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 50000000000 : ℝ) = (-1468830228091 / 100000000000 : ℝ) + (-1468830228091 / 100000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-1468830228091 / 25000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 25000000000 : ℝ) = (-1468830228091 / 50000000000 : ℝ) + (-1468830228091 / 50000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-1468830228091 / 12500000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 12500000000 : ℝ) = (-1468830228091 / 25000000000 : ℝ) + (-1468830228091 / 25000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-5875320911837 / 12800000000000 : ℝ)) (63190927547 / 100000000000 : ℝ) (631909275723 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc14 : Bound (Real.exp (-5875320911837 / 6400000000000 : ℝ)) (15972373297 / 40000000000 : ℝ) (79861866549 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 6400000000000 : ℝ) = (-5875320911837 / 12800000000000 : ℝ) + (-5875320911837 / 12800000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-5875320911837 / 3200000000000 : ℝ)) (159447942961 / 1000000000000 : ℝ) (79723971609 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 3200000000000 : ℝ) = (-5875320911837 / 6400000000000 : ℝ) + (-5875320911837 / 6400000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-5875320911837 / 1600000000000 : ℝ)) (12711823257 / 500000000000 : ℝ) (25423646597 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 1600000000000 : ℝ) = (-5875320911837 / 3200000000000 : ℝ) + (-5875320911837 / 3200000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-5875320911837 / 800000000000 : ℝ)) (323180901 / 500000000000 : ℝ) (646361807 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 800000000000 : ℝ) = (-5875320911837 / 1600000000000 : ℝ) + (-5875320911837 / 1600000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-5875320911837 / 400000000000 : ℝ)) (417783 / 1000000000000 : ℝ) (52223 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 400000000000 : ℝ) = (-5875320911837 / 800000000000 : ℝ) + (-5875320911837 / 800000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-5875320911837 / 200000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 200000000000 : ℝ) = (-5875320911837 / 400000000000 : ℝ) + (-5875320911837 / 400000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp (-5875320911837 / 100000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 100000000000 : ℝ) = (-5875320911837 / 200000000000 : ℝ) + (-5875320911837 / 200000000000 : ℝ)) hc19 (by norm_num [min_def]) (by norm_num [max_def])
  have hc21 : Bound (Real.exp (-5875320911837 / 50000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-5875320911837 / 50000000000 : ℝ) = (-5875320911837 / 100000000000 : ℝ) + (-5875320911837 / 100000000000 : ℝ)) hc20 (by norm_num [min_def]) (by norm_num [max_def])
  have hc22 : Bound (Real.exp ((r 0) * (527 / 50 : ℝ))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc12 hc21
  have hc23 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (527 / 50 : ℝ)))) (-3 / 500000000000 : ℝ) (0 : ℝ) := bound_mul hc2 hc22 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc23

private theorem cert_2_sign5_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (527 / 50 : ℝ)))) (1657 / 1000000000000 : ℝ) (829 / 500000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound (527 / 50 : ℝ) (527 / 50 : ℝ) (527 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 2) (14058145129 / 1000000000000 : ℝ) (14058145247 / 1000000000000 : ℝ) := cert_2_coeff_2_1 r inside
  have hc3 : Bound ((r 1) * (527 / 50 : ℝ)) (-797669130401 / 50000000000 : ℝ) (-398834564937 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-797669130401 / 1600000000000 : ℝ)) (303707446507 / 500000000000 : ℝ) (60741489359 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-797669130401 / 800000000000 : ℝ)) (73790570451 / 200000000000 : ℝ) (73790570591 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 800000000000 : ℝ) = (-797669130401 / 1600000000000 : ℝ) + (-797669130401 / 1600000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-797669130401 / 400000000000 : ℝ)) (136126207187 / 1000000000000 : ℝ) (17015775963 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 400000000000 : ℝ) = (-797669130401 / 800000000000 : ℝ) + (-797669130401 / 800000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-797669130401 / 200000000000 : ℝ)) (18530344283 / 1000000000000 : ℝ) (2316293053 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 200000000000 : ℝ) = (-797669130401 / 400000000000 : ℝ) + (-797669130401 / 400000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-797669130401 / 100000000000 : ℝ)) (343373659 / 1000000000000 : ℝ) (68674733 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 100000000000 : ℝ) = (-797669130401 / 200000000000 : ℝ) + (-797669130401 / 200000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-797669130401 / 50000000000 : ℝ)) (23581 / 200000000000 : ℝ) (58953 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 50000000000 : ℝ) = (-797669130401 / 100000000000 : ℝ) + (-797669130401 / 100000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-398834564937 / 800000000000 : ℝ)) (303707446607 / 500000000000 : ℝ) (60741489379 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-398834564937 / 400000000000 : ℝ)) (184476426249 / 500000000000 : ℝ) (184476426599 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-398834564937 / 400000000000 : ℝ) = (-398834564937 / 800000000000 : ℝ) + (-398834564937 / 800000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-398834564937 / 200000000000 : ℝ)) (68063103683 / 500000000000 : ℝ) (136126207883 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-398834564937 / 200000000000 : ℝ) = (-398834564937 / 400000000000 : ℝ) + (-398834564937 / 400000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-398834564937 / 100000000000 : ℝ)) (18530344331 / 1000000000000 : ℝ) (18530344473 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-398834564937 / 100000000000 : ℝ) = (-398834564937 / 200000000000 : ℝ) + (-398834564937 / 200000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-398834564937 / 50000000000 : ℝ)) (343373661 / 1000000000000 : ℝ) (343373667 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-398834564937 / 50000000000 : ℝ) = (-398834564937 / 100000000000 : ℝ) + (-398834564937 / 100000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-398834564937 / 25000000000 : ℝ)) (23581 / 200000000000 : ℝ) (58953 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-398834564937 / 25000000000 : ℝ) = (-398834564937 / 50000000000 : ℝ) + (-398834564937 / 50000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 1) * (527 / 50 : ℝ))) (23581 / 200000000000 : ℝ) (58953 / 500000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (527 / 50 : ℝ)))) (1657 / 1000000000000 : ℝ) (829 / 500000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_2_sign5_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (527 / 50 : ℝ)))) (-303880093 / 500000000000 : ℝ) (-607760149 / 1000000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound (527 / 50 : ℝ) (527 / 50 : ℝ) (527 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 2) (-1361274143 / 1000000000000 : ℝ) (-680637039 / 500000000000 : ℝ) := cert_2_coeff_2_2 r inside
  have hc3 : Bound ((r 2) * (527 / 50 : ℝ)) (-10079950607 / 12500000000 : ℝ) (-40319801901 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-10079950607 / 25000000000 : ℝ)) (668179770339 / 1000000000000 : ℝ) (668179770409 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-10079950607 / 12500000000 : ℝ)) (44646420549 / 100000000000 : ℝ) (27904012849 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-10079950607 / 12500000000 : ℝ) = (-10079950607 / 25000000000 : ℝ) + (-10079950607 / 25000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-40319801901 / 100000000000 : ℝ)) (33408988693 / 50000000000 : ℝ) (66817977393 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-40319801901 / 50000000000 : ℝ)) (89292842039 / 200000000000 : ℝ) (44646421029 / 100000000000 : ℝ) := bound_exp_step (by norm_num : (-40319801901 / 50000000000 : ℝ) = (-40319801901 / 100000000000 : ℝ) + (-40319801901 / 100000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 2) * (527 / 50 : ℝ))) (44646420549 / 100000000000 : ℝ) (44646421029 / 100000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (527 / 50 : ℝ)))) (-303880093 / 500000000000 : ℝ) (-607760149 / 1000000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_2_sign5_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (527 / 50 : ℝ)))) (304073097 / 500000000000 : ℝ) (76018281 / 125000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound (527 / 50 : ℝ) (527 / 50 : ℝ) (527 / 50 : ℝ) := bound_point _
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 2) (202162381 / 500000000000 : ℝ) (404324793 / 1000000000000 : ℝ) := cert_2_coeff_2_3 r inside
  have hc3 : Bound ((r 3) * (527 / 50 : ℝ)) (20409844139 / 50000000000 : ℝ) (10204922333 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (20409844139 / 50000000000 : ℝ)) (188012907997 / 125000000000 : ℝ) (300820652811 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (10204922333 / 25000000000 : ℝ)) (1504103279829 / 1000000000000 : ℝ) (376025819977 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * (527 / 50 : ℝ))) (188012907997 / 125000000000 : ℝ) (376025819977 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (527 / 50 : ℝ)))) (304073097 / 500000000000 : ℝ) (76018281 / 125000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_sign5 (r : Fin 4 → ℝ) (inside : box2.Inside r) : (0 : ℝ) < jet 2 (2 : ℝ) r (527 / 50 : ℝ) := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (527 / 50 : ℝ)))) (-3 / 500000000000 : ℝ) (0 : ℝ) := cert_2_sign5_term_0 r inside
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (527 / 50 : ℝ)))) (1657 / 1000000000000 : ℝ) (829 / 500000000000 : ℝ) := cert_2_sign5_term_1 r inside
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (527 / 50 : ℝ)))) (-303880093 / 500000000000 : ℝ) (-607760149 / 1000000000000 : ℝ) := cert_2_sign5_term_2 r inside
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (527 / 50 : ℝ)))) (304073097 / 500000000000 : ℝ) (76018281 / 125000000000 : ℝ) := cert_2_sign5_term_3 r inside
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (527 / 50 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (527 / 50 : ℝ))))) (1651 / 1000000000000 : ℝ) (829 / 500000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (527 / 50 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (527 / 50 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (527 / 50 : ℝ))))) (-121551707 / 200000000000 : ℝ) (-607758491 / 1000000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 2) * (Real.exp ((r 0) * (527 / 50 : ℝ)))) + ((residue (2 : ℝ) r 1 * r 1 ^ 2) * (Real.exp ((r 1) * (527 / 50 : ℝ))))) + ((residue (2 : ℝ) r 2 * r 2 ^ 2) * (Real.exp ((r 2) * (527 / 50 : ℝ))))) + ((residue (2 : ℝ) r 3 * r 3 ^ 2) * (Real.exp ((r 3) * (527 / 50 : ℝ))))) (387659 / 1000000000000 : ℝ) (387757 / 1000000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 2 (2 : ℝ) r (527 / 50 : ℝ)) (387659 / 1000000000000 : ℝ) (387757 / 1000000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (0 : ℝ) < (387659 / 1000000000000 : ℝ)).trans_le value.1

private theorem cert_2_early_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (127 / 200 : ℝ) (637 / 1000 : ℝ)) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (3962593 / 10000000000 : ℝ) (405194031 / 1000000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound x (127 / 200 : ℝ) (637 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 1) (240527655041 / 500000000000 : ℝ) (240527656267 / 500000000000 : ℝ) := cert_2_coeff_1_0 r inside
  have hc3 : Bound ((r 0) * x) (-1775417182721 / 250000000000 : ℝ) (-1415874299437 / 200000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1775417182721 / 4000000000000 : ℝ)) (2566235567 / 4000000000 : ℝ) (641558891931 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-1775417182721 / 2000000000000 : ℝ)) (411597811583 / 1000000000000 : ℝ) (51449726477 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 2000000000000 : ℝ) = (-1775417182721 / 4000000000000 : ℝ) + (-1775417182721 / 4000000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-1775417182721 / 1000000000000 : ℝ)) (169412758499 / 1000000000000 : ℝ) (42353189673 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 1000000000000 : ℝ) = (-1775417182721 / 2000000000000 : ℝ) + (-1775417182721 / 2000000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-1775417182721 / 500000000000 : ℝ)) (14350341371 / 500000000000 : ℝ) (3587585351 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 500000000000 : ℝ) = (-1775417182721 / 1000000000000 : ℝ) + (-1775417182721 / 1000000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-1775417182721 / 250000000000 : ℝ)) (823729189 / 1000000000000 : ℝ) (411864597 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-1775417182721 / 250000000000 : ℝ) = (-1775417182721 / 500000000000 : ℝ) + (-1775417182721 / 500000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-1415874299437 / 3200000000000 : ℝ)) (642453576801 / 1000000000000 : ℝ) (642453576977 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc10 : Bound (Real.exp (-1415874299437 / 1600000000000 : ℝ)) (51593324793 / 125000000000 : ℝ) (412746598571 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 1600000000000 : ℝ) = (-1415874299437 / 3200000000000 : ℝ) + (-1415874299437 / 3200000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-1415874299437 / 800000000000 : ℝ)) (42589938611 / 250000000000 : ℝ) (21294969329 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 800000000000 : ℝ) = (-1415874299437 / 1600000000000 : ℝ) + (-1415874299437 / 1600000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-1415874299437 / 400000000000 : ℝ)) (14511222967 / 500000000000 : ℝ) (29022445999 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 400000000000 : ℝ) = (-1415874299437 / 800000000000 : ℝ) + (-1415874299437 / 800000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-1415874299437 / 200000000000 : ℝ)) (842302367 / 1000000000000 : ℝ) (210575593 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1415874299437 / 200000000000 : ℝ) = (-1415874299437 / 400000000000 : ℝ) + (-1415874299437 / 400000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp ((r 0) * x)) (823729189 / 1000000000000 : ℝ) (210575593 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc8 hc13
  have hc15 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (3962593 / 10000000000 : ℝ) (405194031 / 1000000000000 : ℝ) := bound_mul hc2 hc14 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc15

private theorem cert_2_early_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (127 / 200 : ℝ) (637 / 1000 : ℝ)) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-3552211247 / 1000000000000 : ℝ) (-221342137 / 62500000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound x (127 / 200 : ℝ) (637 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 1) (-4643932091 / 500000000000 : ℝ) (-928786411 / 100000000000 : ℝ) := cert_2_coeff_1_1 r inside
  have hc3 : Bound ((r 1) * x) (-964165533331 / 1000000000000 : ℝ) (-96113832537 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-964165533331 / 2000000000000 : ℝ)) (38593496949 / 62500000000 : ℝ) (154373987899 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-964165533331 / 1000000000000 : ℝ)) (5957832027 / 15625000000 : ℝ) (190650625119 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-964165533331 / 1000000000000 : ℝ) = (-964165533331 / 2000000000000 : ℝ) + (-964165533331 / 2000000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-96113832537 / 200000000000 : ℝ)) (77303912903 / 125000000000 : ℝ) (618431303623 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-96113832537 / 100000000000 : ℝ)) (382457276807 / 1000000000000 : ℝ) (382457277301 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-96113832537 / 100000000000 : ℝ) = (-96113832537 / 200000000000 : ℝ) + (-96113832537 / 200000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 1) * x)) (5957832027 / 15625000000 : ℝ) (382457277301 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-3552211247 / 1000000000000 : ℝ) (-221342137 / 62500000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_2_early_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (127 / 200 : ℝ) (637 / 1000 : ℝ)) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (16946193241 / 1000000000000 : ℝ) (4237196769 / 250000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound x (127 / 200 : ℝ) (637 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 1) (1779253383 / 100000000000 : ℝ) (17792534439 / 1000000000000 : ℝ) := cert_2_coeff_1_2 r inside
  have hc3 : Bound ((r 2) * x) (-12183925117 / 250000000000 : ℝ) (-9716536701 / 200000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-12183925117 / 250000000000 : ℝ)) (190486564797 / 200000000000 : ℝ) (476216411993 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-9716536701 / 200000000000 : ℝ)) (476289286757 / 500000000000 : ℝ) (190515714703 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 2) * x)) (190486564797 / 200000000000 : ℝ) (190515714703 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (16946193241 / 1000000000000 : ℝ) (4237196769 / 250000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

private theorem cert_2_early_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (127 / 200 : ℝ) (637 / 1000 : ℝ)) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (2674986943 / 250000000000 : ℝ) (5350388547 / 500000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound x (127 / 200 : ℝ) (637 / 1000 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 1) (2610004623 / 250000000000 : ℝ) (10440018979 / 1000000000000 : ℝ) := cert_2_coeff_1_3 r inside
  have hc3 : Bound ((r 3) * x) (4918501339 / 200000000000 : ℝ) (12334982023 / 500000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (4918501339 / 200000000000 : ℝ)) (64056087287 / 62500000000 : ℝ) (1024897396593 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (12334982023 / 500000000000 : ℝ)) (32030524547 / 31250000000 : ℝ) (204995357101 / 200000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * x)) (64056087287 / 62500000000 : ℝ) (204995357101 / 200000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (2674986943 / 250000000000 : ℝ) (5350388547 / 500000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_early (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (127 / 200 : ℝ) (637 / 1000 : ℝ)) : (3 / 125 : ℝ) < jet 1 (2 : ℝ) r x := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (3962593 / 10000000000 : ℝ) (405194031 / 1000000000000 : ℝ) := cert_2_early_term_0 r inside x hx
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-3552211247 / 1000000000000 : ℝ) (-221342137 / 62500000000 : ℝ) := cert_2_early_term_1 r inside x hx
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (16946193241 / 1000000000000 : ℝ) (4237196769 / 250000000000 : ℝ) := cert_2_early_term_2 r inside x hx
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (2674986943 / 250000000000 : ℝ) (5350388547 / 500000000000 : ℝ) := cert_2_early_term_3 r inside x hx
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) (-3155951947 / 1000000000000 : ℝ) (-3136280161 / 1000000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) (6895120647 / 500000000000 : ℝ) (2762501383 / 200000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) + ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x)))) (12245094533 / 500000000000 : ℝ) (24513284009 / 1000000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 1 (2 : ℝ) r x) (12245094533 / 500000000000 : ℝ) (24513284009 / 1000000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact (by norm_num : (3 / 125 : ℝ) < (12245094533 / 500000000000 : ℝ)).trans_le value.1

private theorem cert_2_late_term_0 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1053 / 100 : ℝ) (527 / 50 : ℝ)) :
    Bound ((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (0 : ℝ) (1 / 1000000000000 : ℝ) := by
  have hr0 := inside.1
  dsimp [box2] at hr0
  have hc0 : Bound (r 0) (-2787154133 / 250000000 : ℝ) (-11148616531 / 1000000000 : ℝ) := by constructor <;> linarith only [hr0.1,hr0.2]
  have hc1 : Bound x (1053 / 100 : ℝ) (527 / 50 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 0 * r 0 ^ 1) (240527655041 / 500000000000 : ℝ) (240527656267 / 500000000000 : ℝ) := cert_2_coeff_1_0 r inside
  have hc3 : Bound ((r 0) * x) (-1468830228091 / 12500000000 : ℝ) (-11739493207143 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-1468830228091 / 3200000000000 : ℝ)) (157977318861 / 250000000000 : ℝ) (631909275697 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-1468830228091 / 1600000000000 : ℝ)) (49913666549 / 125000000000 : ℝ) (49913666589 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 1600000000000 : ℝ) = (-1468830228091 / 3200000000000 : ℝ) + (-1468830228091 / 3200000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-1468830228091 / 800000000000 : ℝ)) (31889588587 / 200000000000 : ℝ) (159447943191 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 800000000000 : ℝ) = (-1468830228091 / 1600000000000 : ℝ) + (-1468830228091 / 1600000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-1468830228091 / 400000000000 : ℝ)) (12711823253 / 500000000000 : ℝ) (6355911647 / 250000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 400000000000 : ℝ) = (-1468830228091 / 800000000000 : ℝ) + (-1468830228091 / 800000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-1468830228091 / 200000000000 : ℝ)) (646361801 / 1000000000000 : ℝ) (323180903 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 200000000000 : ℝ) = (-1468830228091 / 400000000000 : ℝ) + (-1468830228091 / 400000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-1468830228091 / 100000000000 : ℝ)) (417783 / 1000000000000 : ℝ) (52223 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 100000000000 : ℝ) = (-1468830228091 / 200000000000 : ℝ) + (-1468830228091 / 200000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-1468830228091 / 50000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 50000000000 : ℝ) = (-1468830228091 / 100000000000 : ℝ) + (-1468830228091 / 100000000000 : ℝ)) hc9 (by norm_num [min_def]) (by norm_num [max_def])
  have hc11 : Bound (Real.exp (-1468830228091 / 25000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 25000000000 : ℝ) = (-1468830228091 / 50000000000 : ℝ) + (-1468830228091 / 50000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-1468830228091 / 12500000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-1468830228091 / 12500000000 : ℝ) = (-1468830228091 / 25000000000 : ℝ) + (-1468830228091 / 25000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-11739493207143 / 25600000000000 : ℝ)) (158046131841 / 250000000000 : ℝ) (316092263807 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc14 : Bound (Real.exp (-11739493207143 / 12800000000000 : ℝ)) (199828638319 / 500000000000 : ℝ) (79931455391 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 12800000000000 : ℝ) = (-11739493207143 / 25600000000000 : ℝ) + (-11739493207143 / 25600000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-11739493207143 / 6400000000000 : ℝ)) (159725938769 / 1000000000000 : ℝ) (9982871189 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 6400000000000 : ℝ) = (-11739493207143 / 12800000000000 : ℝ) + (-11739493207143 / 12800000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp (-11739493207143 / 3200000000000 : ℝ)) (5102475103 / 200000000000 : ℝ) (12756187799 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 3200000000000 : ℝ) = (-11739493207143 / 6400000000000 : ℝ) + (-11739493207143 / 6400000000000 : ℝ)) hc15 (by norm_num [min_def]) (by norm_num [max_def])
  have hc17 : Bound (Real.exp (-11739493207143 / 1600000000000 : ℝ)) (81360163 / 125000000000 : ℝ) (650881309 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 1600000000000 : ℝ) = (-11739493207143 / 3200000000000 : ℝ) + (-11739493207143 / 3200000000000 : ℝ)) hc16 (by norm_num [min_def]) (by norm_num [max_def])
  have hc18 : Bound (Real.exp (-11739493207143 / 800000000000 : ℝ)) (211823 / 500000000000 : ℝ) (423647 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 800000000000 : ℝ) = (-11739493207143 / 1600000000000 : ℝ) + (-11739493207143 / 1600000000000 : ℝ)) hc17 (by norm_num [min_def]) (by norm_num [max_def])
  have hc19 : Bound (Real.exp (-11739493207143 / 400000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 400000000000 : ℝ) = (-11739493207143 / 800000000000 : ℝ) + (-11739493207143 / 800000000000 : ℝ)) hc18 (by norm_num [min_def]) (by norm_num [max_def])
  have hc20 : Bound (Real.exp (-11739493207143 / 200000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 200000000000 : ℝ) = (-11739493207143 / 400000000000 : ℝ) + (-11739493207143 / 400000000000 : ℝ)) hc19 (by norm_num [min_def]) (by norm_num [max_def])
  have hc21 : Bound (Real.exp (-11739493207143 / 100000000000 : ℝ)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-11739493207143 / 100000000000 : ℝ) = (-11739493207143 / 200000000000 : ℝ) + (-11739493207143 / 200000000000 : ℝ)) hc20 (by norm_num [min_def]) (by norm_num [max_def])
  have hc22 : Bound (Real.exp ((r 0) * x)) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc12 hc21
  have hc23 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (0 : ℝ) (1 / 1000000000000 : ℝ) := bound_mul hc2 hc22 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc23

private theorem cert_2_late_term_1 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1053 / 100 : ℝ) (527 / 50 : ℝ)) :
    Bound ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-139 / 125000000000 : ℝ) (-219 / 200000000000 : ℝ) := by
  have hr1 := inside.2.1
  dsimp [box2] at hr1
  have hc0 : Bound (r 1) (-1513603663 / 1000000000 : ℝ) (-756801831 / 500000000 : ℝ) := by constructor <;> linarith only [hr1.1,hr1.2]
  have hc1 : Bound x (1053 / 100 : ℝ) (527 / 50 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 1 * r 1 ^ 1) (-4643932091 / 500000000000 : ℝ) (-928786411 / 100000000000 : ℝ) := cert_2_coeff_1_1 r inside
  have hc3 : Bound ((r 1) * x) (-797669130401 / 50000000000 : ℝ) (-796912328043 / 50000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-797669130401 / 1600000000000 : ℝ)) (303707446507 / 500000000000 : ℝ) (60741489359 / 100000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-797669130401 / 800000000000 : ℝ)) (73790570451 / 200000000000 : ℝ) (73790570591 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 800000000000 : ℝ) = (-797669130401 / 1600000000000 : ℝ) + (-797669130401 / 1600000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-797669130401 / 400000000000 : ℝ)) (136126207187 / 1000000000000 : ℝ) (17015775963 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 400000000000 : ℝ) = (-797669130401 / 800000000000 : ℝ) + (-797669130401 / 800000000000 : ℝ)) hc5 (by norm_num [min_def]) (by norm_num [max_def])
  have hc7 : Bound (Real.exp (-797669130401 / 200000000000 : ℝ)) (18530344283 / 1000000000000 : ℝ) (2316293053 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 200000000000 : ℝ) = (-797669130401 / 400000000000 : ℝ) + (-797669130401 / 400000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp (-797669130401 / 100000000000 : ℝ)) (343373659 / 1000000000000 : ℝ) (68674733 / 200000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 100000000000 : ℝ) = (-797669130401 / 200000000000 : ℝ) + (-797669130401 / 200000000000 : ℝ)) hc7 (by norm_num [min_def]) (by norm_num [max_def])
  have hc9 : Bound (Real.exp (-797669130401 / 50000000000 : ℝ)) (23581 / 200000000000 : ℝ) (58953 / 500000000000 : ℝ) := bound_exp_step (by norm_num : (-797669130401 / 50000000000 : ℝ) = (-797669130401 / 100000000000 : ℝ) + (-797669130401 / 100000000000 : ℝ)) hc8 (by norm_num [min_def]) (by norm_num [max_def])
  have hc10 : Bound (Real.exp (-796912328043 / 1600000000000 : ℝ)) (303851134559 / 500000000000 : ℝ) (75962783711 / 125000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc11 : Bound (Real.exp (-796912328043 / 800000000000 : ℝ)) (369302047891 / 1000000000000 : ℝ) (46162756073 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 800000000000 : ℝ) = (-796912328043 / 1600000000000 : ℝ) + (-796912328043 / 1600000000000 : ℝ)) hc10 (by norm_num [min_def]) (by norm_num [max_def])
  have hc12 : Bound (Real.exp (-796912328043 / 400000000000 : ℝ)) (8524000161 / 62500000000 : ℝ) (136384003089 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 400000000000 : ℝ) = (-796912328043 / 800000000000 : ℝ) + (-796912328043 / 800000000000 : ℝ)) hc11 (by norm_num [min_def]) (by norm_num [max_def])
  have hc13 : Bound (Real.exp (-796912328043 / 200000000000 : ℝ)) (9300298079 / 500000000000 : ℝ) (18600596299 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 200000000000 : ℝ) = (-796912328043 / 400000000000 : ℝ) + (-796912328043 / 400000000000 : ℝ)) hc12 (by norm_num [min_def]) (by norm_num [max_def])
  have hc14 : Bound (Real.exp (-796912328043 / 100000000000 : ℝ)) (345982177 / 1000000000000 : ℝ) (345982183 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 100000000000 : ℝ) = (-796912328043 / 200000000000 : ℝ) + (-796912328043 / 200000000000 : ℝ)) hc13 (by norm_num [min_def]) (by norm_num [max_def])
  have hc15 : Bound (Real.exp (-796912328043 / 50000000000 : ℝ)) (119703 / 1000000000000 : ℝ) (14963 / 125000000000 : ℝ) := bound_exp_step (by norm_num : (-796912328043 / 50000000000 : ℝ) = (-796912328043 / 100000000000 : ℝ) + (-796912328043 / 100000000000 : ℝ)) hc14 (by norm_num [min_def]) (by norm_num [max_def])
  have hc16 : Bound (Real.exp ((r 1) * x)) (23581 / 200000000000 : ℝ) (14963 / 125000000000 : ℝ) := bound_exp_of_ends hc3 hc9 hc15
  have hc17 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-139 / 125000000000 : ℝ) (-219 / 200000000000 : ℝ) := bound_mul hc2 hc16 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc17

private theorem cert_2_late_term_2 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1053 / 100 : ℝ) (527 / 50 : ℝ)) :
    Bound ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (198593237 / 25000000000 : ℝ) (1589961953 / 200000000000 : ℝ) := by
  have hr2 := inside.2.2.1
  dsimp [box2] at hr2
  have hc0 : Bound (r 2) (-19127041 / 250000000 : ℝ) (-76508163 / 1000000000 : ℝ) := by constructor <;> linarith only [hr2.1,hr2.2]
  have hc1 : Bound x (1053 / 100 : ℝ) (527 / 50 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 2 * r 2 ^ 1) (1779253383 / 100000000000 : ℝ) (17792534439 / 1000000000000 : ℝ) := cert_2_coeff_1_2 r inside
  have hc3 : Bound ((r 2) * x) (-10079950607 / 12500000000 : ℝ) (-80563095639 / 100000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (-10079950607 / 25000000000 : ℝ)) (668179770339 / 1000000000000 : ℝ) (668179770409 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (-10079950607 / 12500000000 : ℝ)) (44646420549 / 100000000000 : ℝ) (27904012849 / 62500000000 : ℝ) := bound_exp_step (by norm_num : (-10079950607 / 12500000000 : ℝ) = (-10079950607 / 25000000000 : ℝ) + (-10079950607 / 25000000000 : ℝ)) hc4 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (Real.exp (-80563095639 / 200000000000 : ℝ)) (83554428599 / 125000000000 : ℝ) (668435428861 / 1000000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc7 : Bound (Real.exp (-80563095639 / 100000000000 : ℝ)) (13962685077 / 31250000000 : ℝ) (446805922557 / 1000000000000 : ℝ) := bound_exp_step (by norm_num : (-80563095639 / 100000000000 : ℝ) = (-80563095639 / 200000000000 : ℝ) + (-80563095639 / 200000000000 : ℝ)) hc6 (by norm_num [min_def]) (by norm_num [max_def])
  have hc8 : Bound (Real.exp ((r 2) * x)) (44646420549 / 100000000000 : ℝ) (446805922557 / 1000000000000 : ℝ) := bound_exp_of_ends hc3 hc5 hc7
  have hc9 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (198593237 / 25000000000 : ℝ) (1589961953 / 200000000000 : ℝ) := bound_mul hc2 hc8 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc9

private theorem cert_2_late_term_3 (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1053 / 100 : ℝ) (527 / 50 : ℝ)) :
    Bound ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (3139357121 / 200000000000 : ℝ) (15702866789 / 1000000000000 : ℝ) := by
  have hr3 := inside.2.2.2
  dsimp [box2] at hr3
  have hc0 : Bound (r 3) (38728357 / 1000000000 : ℝ) (19364179 / 500000000 : ℝ) := by constructor <;> linarith only [hr3.1,hr3.2]
  have hc1 : Bound x (1053 / 100 : ℝ) (527 / 50 : ℝ) := ⟨hx.1.le,hx.2.le⟩
  have hc2 : Bound (residue (2 : ℝ) r 3 * r 3 ^ 1) (2610004623 / 250000000000 : ℝ) (10440018979 / 1000000000000 : ℝ) := cert_2_coeff_1_3 r inside
  have hc3 : Bound ((r 3) * x) (40780959921 / 100000000000 : ℝ) (10204922333 / 25000000000 : ℝ) := bound_mul hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc4 : Bound (Real.exp (40780959921 / 100000000000 : ℝ)) (37588021557 / 25000000000 : ℝ) (751760431179 / 500000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc5 : Bound (Real.exp (10204922333 / 25000000000 : ℝ)) (1504103279829 / 1000000000000 : ℝ) (376025819977 / 250000000000 : ℝ) := bound_exp_small (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hc6 : Bound (Real.exp ((r 3) * x)) (37588021557 / 25000000000 : ℝ) (376025819977 / 250000000000 : ℝ) := bound_exp_of_ends hc3 hc4 hc5
  have hc7 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (3139357121 / 200000000000 : ℝ) (15702866789 / 1000000000000 : ℝ) := bound_mul hc2 hc6 (by norm_num [min_def]) (by norm_num [max_def])
  exact hc7

theorem cert_2_late (r : Fin 4 → ℝ) (inside : box2.Inside r)
    (x : ℝ) (hx : x ∈ Ioo (1053 / 100 : ℝ) (527 / 50 : ℝ)) : jet 1 (2 : ℝ) r x < (3 / 125 : ℝ) := by
  have hc0 : Bound ((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) (0 : ℝ) (1 / 1000000000000 : ℝ) := cert_2_late_term_0 r inside x hx
  have hc1 : Bound ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x))) (-139 / 125000000000 : ℝ) (-219 / 200000000000 : ℝ) := cert_2_late_term_1 r inside x hx
  have hc2 : Bound ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x))) (198593237 / 25000000000 : ℝ) (1589961953 / 200000000000 : ℝ) := cert_2_late_term_2 r inside x hx
  have hc3 : Bound ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x))) (3139357121 / 200000000000 : ℝ) (15702866789 / 1000000000000 : ℝ) := cert_2_late_term_3 r inside x hx
  have hc4 : Bound (((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) (-139 / 125000000000 : ℝ) (-547 / 500000000000 : ℝ) := bound_add hc0 hc1 (by norm_num [min_def]) (by norm_num [max_def])
  have hc5 : Bound ((((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) (496483023 / 62500000000 : ℝ) (7949808671 / 1000000000000 : ℝ) := bound_add hc4 hc2 (by norm_num [min_def]) (by norm_num [max_def])
  have hc6 : Bound (((((residue (2 : ℝ) r 0 * r 0 ^ 1) * (Real.exp ((r 0) * x))) + ((residue (2 : ℝ) r 1 * r 1 ^ 1) * (Real.exp ((r 1) * x)))) + ((residue (2 : ℝ) r 2 * r 2 ^ 1) * (Real.exp ((r 2) * x)))) + ((residue (2 : ℝ) r 3 * r 3 ^ 1) * (Real.exp ((r 3) * x)))) (23640513973 / 1000000000000 : ℝ) (1182633773 / 50000000000 : ℝ) := bound_add hc5 hc3 (by norm_num [min_def]) (by norm_num [max_def])
  have value : Bound (jet 1 (2 : ℝ) r x) (23640513973 / 1000000000000 : ℝ) (1182633773 / 50000000000 : ℝ) := by
    simpa [jet, expSum, Fin.sum_univ_four] using hc6
  exact value.2.trans_lt (by norm_num)

theorem signs2 (r : Fin 4 → ℝ) (h : box2.Inside r) :
    windows2.Signs (jet 2 (2 : ℝ) r) := by
  exact ⟨cert_2_sign0 r h,cert_2_sign1 r h,cert_2_sign2 r h,cert_2_sign3 r h,cert_2_sign4 r h,cert_2_sign5 r h⟩
#print axioms signs2
#print axioms cert_2_early
#print axioms cert_2_late

end ErlangCertificates

end

section -- Classify


open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
namespace ErlangCertificates

private theorem highest_coeff_ne_zero (k : ℝ) (hk : k ≠ 0) (r : Fin 4 → ℝ)
    (hr : StrictMono r) (hr3 : 0 < r 3) : residue k r 3 * r 3 ^ 2 ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ hr3.ne')
  unfold residue
  apply div_ne_zero (pow_ne_zero _ (by linarith))
  refine mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr ?_)
  intro j _
  split_ifs with h
  · norm_num
  · exact sub_ne_zero.mpr (fun h' => h (hr.injective h').symm)

def minimizers (W : ℝ → ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}

theorem minimizers_eq_singleton (W f : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (he : ∀ x ≥ 0, scaleDeriv W x = (f x : EReal)) (hmin : ∀ x, x ≠ t → f t < f x) :
    minimizers W = {t} := by
  ext x
  simp only [minimizers, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hx,h⟩
    by_contra hn
    have hle := h t ht
    rw [he x hx, he t ht] at hle
    exact (not_le_of_gt (hmin x hn)) (EReal.coe_le_coe_iff.mp hle)
  · intro h
    subst x
    refine ⟨ht, fun y hy => ?_⟩
    rw [he t ht, he y hy, EReal.coe_le_coe_iff]
    by_cases hy' : y = t
    · simpa only [hy'] using (le_rfl : f t ≤ f t)
    · exact (hmin y hy').le

theorem monotone_scaleDeriv_iff (W f : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (he : ∀ x ≥ 0, scaleDeriv W x = (f x : EReal)) :
    MonotoneOn (scaleDeriv W) (Ici t) ↔ MonotoneOn f (Ici t) := by
  constructor <;> intro hm x hx y hy hxy
  · have a := hm hx hy hxy
    rw [he x (ht.trans hx), he y (ht.trans hy), EReal.coe_le_coe_iff] at a
    exact a
  · rw [he x (ht.trans hx), he y (ht.trans hy), EReal.coe_le_coe_iff]
    exact hm hx hy hxy

theorem erl14_from_expSum (W : ℝ → ℝ) (r : Fin 4 → ℝ) (hr : StrictMono r)
    (inside : box14.Inside r)
    (he : ∀ x ≥ 0, scaleDeriv W x = (jet 1 (49/50) r x : EReal)) :
    ∃ a : ℝ, minimizers W = {a} ∧ a ∈ Ioo (3/10 : ℝ) (1/2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici a) := by
  have hp : 0 < r 3 := by
    obtain ⟨_,_,_,hr3⟩ := inside
    have h := hr3.1
    norm_num [box14] at h
    linarith
  obtain ⟨shape⟩ := extremaShape (fun i => residue (49/50) r i * r i^2) r hr
    (highest_coeff_ne_zero _ (by norm_num) _ hr hp) windows14 ordered14 (signs14 r inside)
    (jet 1 (49/50) r) (fun x => jet_hasDerivAt 1 (49/50) r x)
  have ha := cert_14_early r inside shape.a shape.ha
  have hc := cert_14_late r inside shape.c shape.hc
  obtain ⟨hmin,hmono⟩ := early_minimum shape (ha.trans hc)
  refine ⟨shape.a, minimizers_eq_singleton W _ _ shape.a_nonneg he hmin, ?_, ?_⟩
  · have h := shape.ha
    change (183 / 500 : ℝ) < shape.a ∧ shape.a < 367 / 1000 at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact fun h => hmono ((monotone_scaleDeriv_iff W _ _ shape.a_nonneg he).mp h)

theorem erl2_from_expSum (W : ℝ → ℝ) (r : Fin 4 → ℝ) (hr : StrictMono r)
    (inside : box2.Inside r)
    (he : ∀ x ≥ 0, scaleDeriv W x = (jet 1 2 r x : EReal)) :
    ∃ a : ℝ, minimizers W = {a} ∧ a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a) := by
  have hp : 0 < r 3 := by
    obtain ⟨_,_,_,hr3⟩ := inside
    have h := hr3.1
    norm_num [box2] at h
    linarith
  obtain ⟨shape⟩ := extremaShape (fun i => residue 2 r i * r i^2) r hr
    (highest_coeff_ne_zero _ (by norm_num) _ hr hp) windows2 ordered2 (signs2 r inside)
    (jet 1 2 r) (fun x => jet_hasDerivAt 1 2 r x)
  have ha := cert_2_early r inside shape.a shape.ha
  have hc := cert_2_late r inside shape.c shape.hc
  obtain ⟨hmin,hmono⟩ := late_minimum shape (hc.trans ha)
  have hn := shape.a_nonneg.trans (shape.ab.trans shape.bc).le
  refine ⟨shape.c, minimizers_eq_singleton W _ _ hn he hmin, ?_, ?_⟩
  · have h := shape.hc
    change (1053 / 100 : ℝ) < shape.c ∧ shape.c < 527 / 50 at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact (monotone_scaleDeriv_iff W _ _ hn he).mpr hmono

/-- The two minimization and monotonicity conclusions of Loeffen's Section 6 examples. -/
theorem erlang_barrier_locations
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous] (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hdiscount : q = 1/10) (s : ℝ) (hs : X.σ = s) (hcases : s = 7/5 ∨ s = 2)
    (hψ : ∀ u : ℝ, 0 ≤ u → X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
    (s = 7/5 → a ∈ Ioo (3/10 : ℝ) (1/2) ∧ ¬ MonotoneOn (scaleDeriv W) (Ici a)) ∧
    (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a)) := by
  subst q
  change IsGreatest (minimizers W) (sSup (minimizers W)) ∧
    (s = 7/5 → sSup (minimizers W) ∈ Ioo (3/10 : ℝ) (1/2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici (sSup (minimizers W)))) ∧
    (s = 2 → sSup (minimizers W) ∈ Ioo (10 : ℝ) 11 ∧
      MonotoneOn (scaleDeriv W) (Ici (sSup (minimizers W))))
  rcases hcases with h | h
  · subst h
    obtain ⟨r,hr,hi,hz⟩ := roots14
    have he := scaleDeriv_eq_jet X hX hcomplete W hW (7/5) (49/50) (by norm_num) (by norm_num) hψ r hr hz
    obtain ⟨a,ha,hl,hm⟩ := erl14_from_expSum W r hr hi he
    rw [ha, csSup_singleton]
    exact ⟨isGreatest_singleton, fun _ => ⟨hl,hm⟩, fun hn => (by norm_num at hn)⟩
  · subst h
    obtain ⟨r,hr,hi,hz⟩ := roots2
    have he := scaleDeriv_eq_jet X hX hcomplete W hW 2 2 (by norm_num) (by norm_num) hψ r hr hz
    obtain ⟨a,ha,hl,hm⟩ := erl2_from_expSum W r hr hi he
    rw [ha, csSup_singleton]
    exact ⟨isGreatest_singleton, fun hn => (by norm_num at hn), fun _ => ⟨hl,hm⟩⟩

#print axioms erlang_barrier_locations

end ErlangCertificates

end

theorem _root_.solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hdiscount : q = 1/10) (s : ℝ) (hs : X.σ = s)
    (hcases : s = 7/5 ∨ s = 2)
    (hψ : ∀ u : ℝ, 0 ≤ u →
      X.ψ u = (107/5)*u-10+10/(1+u)^2+s^2*u^2/2) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
    (s = 7/5 → a ∈ Ioo (3/10 : ℝ) (1/2) ∧
      ¬ MonotoneOn (scaleDeriv W) (Ici a)) ∧
    (s = 2 → a ∈ Ioo (10 : ℝ) 11 ∧ MonotoneOn (scaleDeriv W) (Ici a)) := ErlangCertificates.erlang_barrier_locations X hX hcomplete q hq W hW hdiscount s hs hcases hψ
