-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P77.classical_disclosure_bound
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:56:48.96957+00:00
-- url     : https://prove2.me/submissions/202397be-d089-4858-a1e2-297097657f38

import Definitions.hex_fa.hex_d2.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P77
open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)
open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon)
open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)
open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace H24

def phi (x : ℝ) : ℝ := x * Real.logb 2 x

theorem shannon_eq {Y : Type} [Fintype Y] (q : Y → ℝ) : shannon q = -∑ i, phi (q i) := rfl

theorem push_nonneg {A B : Type} [Fintype A] (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (f : A → B)
    (y : B) : 0 ≤ pushLaw p f y := by
  unfold pushLaw
  exact Finset.sum_nonneg fun x _ => by split_ifs; exacts [hp x, le_rfl]

theorem push_total {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (f : A → B) :
    ∑ y, pushLaw p f y = ∑ x, p x := by
  unfold pushLaw
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

theorem marg {Ω V Z : Type} [Fintype Ω] [Fintype V] (p : Ω → ℝ) (Vv : Ω → V) (Zv : Ω → Z)
    (z : Z) : ∑ v, pushLaw p (fun w => (Vv w, Zv w)) (v, z) = pushLaw p Zv z := by
  unfold pushLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : Zv w = z <;> simp [h]

theorem fiber {C B : Type} [Fintype C] [Fintype B] (g : C → B) (u : C → ℝ) (L : B → ℝ) :
    ∑ b, (∑ c, if g c = b then u c else 0) * L b = ∑ c, u c * L (g c) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [ite_mul]

theorem push_comp {Ω C B : Type} [Fintype Ω] [Fintype C] (p : Ω → ℝ) (F : Ω → C) (g : C → B)
    (b : B) : pushLaw p (fun w => g (F w)) b = ∑ c, if g c = b then pushLaw p F c else 0 := by
  unfold pushLaw
  have : ∀ c, (if g c = b then ∑ w, (if F w = c then p w else 0) else 0)
      = ∑ w, if g c = b then (if F w = c then p w else 0) else 0 := by
    intro c; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (F w)]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

theorem M0 {α C B : Type} [Fintype α] [Fintype C] [Fintype B] (g : C → B)
    (J : α → C → ℝ) (hJ : ∀ a c, 0 ≤ J a c) :
    ∑ a, ∑ b, phi (∑ c, if g c = b then J a c else 0) + ∑ c, phi (∑ a, J a c)
      ≤ ∑ a, ∑ c, phi (J a c) + ∑ b, phi (∑ c, if g c = b then ∑ a, J a c else 0) := by
  set Pc : C → ℝ := fun c => ∑ a, J a c with hPc
  set Jb : α → B → ℝ := fun a b => ∑ c, if g c = b then J a c else 0 with hJb
  set Pb : B → ℝ := fun b => ∑ c, if g c = b then Pc c else 0 with hPb
  have hPc0 : ∀ c, 0 ≤ Pc c := fun c => Finset.sum_nonneg fun a _ => hJ a c
  have hJb0 : ∀ a b, 0 ≤ Jb a b := fun a b =>
    Finset.sum_nonneg fun c _ => by split_ifs; exacts [hJ a c, le_rfl]
  have hPb0 : ∀ b, 0 ≤ Pb b := fun b =>
    Finset.sum_nonneg fun c _ => by split_ifs; exacts [hPc0 c, le_rfl]
  have hJPc : ∀ a c, J a c ≤ Pc c := fun a c =>
    Finset.single_le_sum (f := fun a => J a c) (fun a _ => hJ a c) (Finset.mem_univ a)
  have hJJb : ∀ a c, J a c ≤ Jb a (g c) := by
    intro a c
    have := Finset.single_le_sum (f := fun c' => if g c' = g c then J a c' else 0)
      (fun c' _ => by split_ifs; exacts [hJ a c', le_rfl]) (Finset.mem_univ c)
    simpa using this
  have hPcPb : ∀ c, Pc c ≤ Pb (g c) := by
    intro c
    have := Finset.single_le_sum (f := fun c' => if g c' = g c then Pc c' else 0)
      (fun c' _ => by split_ifs; exacts [hPc0 c', le_rfl]) (Finset.mem_univ c)
    simpa using this
  have hsumJb : ∀ b, ∑ a, Jb a b = Pb b := by
    intro b
    simp only [hJb, hPb, hPc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  have t1 : ∑ a, ∑ b, phi (Jb a b) = ∑ a, ∑ c, J a c * Real.logb 2 (Jb a (g c)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    exact fiber g (fun c => J a c) (fun b => Real.logb 2 (Jb a b))
  have t2 : ∑ c, phi (Pc c) = ∑ a, ∑ c, J a c * Real.logb 2 (Pc c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    show (∑ a, J a c) * Real.logb 2 (Pc c) = _
    rw [Finset.sum_mul]
  have t3 : ∑ b, phi (Pb b) = ∑ a, ∑ c, J a c * Real.logb 2 (Pb (g c)) := by
    have := fiber g Pc (fun b => Real.logb 2 (Pb b))
    rw [Finset.sum_comm]
    refine Eq.trans this ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    show (∑ a, J a c) * Real.logb 2 (Pb (g c)) = _
    rw [Finset.sum_mul]
  have t4 : ∑ a, ∑ c, phi (J a c) = ∑ a, ∑ c, J a c * Real.logb 2 (J a c) := rfl
  rw [t1, t2, t3, t4]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have term : ∀ a c, J a c * Real.logb 2 (Jb a (g c)) + J a c * Real.logb 2 (Pc c)
      - J a c * Real.logb 2 (J a c) - J a c * Real.logb 2 (Pb (g c))
      ≤ (Jb a (g c) * Pc c / Pb (g c) - J a c) / Real.log 2 := by
    intro a c
    rcases (hJ a c).eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, sub_zero, add_zero]
      exact div_nonneg (div_nonneg (mul_nonneg (hJb0 _ _) (hPc0 _)) (hPb0 _)) hl2.le
    · have h1 : 0 < Jb a (g c) := lt_of_lt_of_le h (hJJb a c)
      have h2 : 0 < Pc c := lt_of_lt_of_le h (hJPc a c)
      have h3 : 0 < Pb (g c) := lt_of_lt_of_le h2 (hPcPb c)
      have hy : 0 < Jb a (g c) * Pc c / (J a c * Pb (g c)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hy
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne',
        Real.log_mul h.ne' h3.ne'] at hlog
      simp only [Real.logb]
      have e : J a c * (Real.log (Jb a (g c)) / Real.log 2) + J a c * (Real.log (Pc c) / Real.log 2)
          - J a c * (Real.log (J a c) / Real.log 2) - J a c * (Real.log (Pb (g c)) / Real.log 2)
          = J a c * (Real.log (Jb a (g c)) + Real.log (Pc c) - (Real.log (J a c) +
            Real.log (Pb (g c)))) / Real.log 2 := by ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hl2.le
      have e2 : Jb a (g c) * Pc c / Pb (g c) - J a c =
          J a c * (Jb a (g c) * Pc c / (J a c * Pb (g c)) - 1) := by
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_left hlog h.le
  have hs : ∑ a, ∑ c, (Jb a (g c) * Pc c / Pb (g c) - J a c) / Real.log 2 ≤ 0 := by
    simp only [← Finset.sum_div]
    apply div_nonpos_of_nonpos_of_nonneg _ hl2.le
    simp only [Finset.sum_sub_distrib]
    rw [sub_nonpos, Finset.sum_comm, Finset.sum_comm (f := fun a c => J a c)]
    refine Finset.sum_le_sum fun c _ => ?_
    have : ∑ a, Jb a (g c) * Pc c / Pb (g c) = Pb (g c) * Pc c / Pb (g c) := by
      rw [← hsumJb, Finset.sum_mul, Finset.sum_div]
    rw [this]
    rcases (hPb0 (g c)).eq_or_lt with h | h
    · rw [← h]; simpa using hPc0 c
    · have e3 : Pb (g c) * Pc c / Pb (g c) = Pc c := by field_simp
      rw [e3]
  have hsum : ∑ a, ∑ c, (J a c * Real.logb 2 (Jb a (g c)) + J a c * Real.logb 2 (Pc c)
      - J a c * Real.logb 2 (J a c) - J a c * Real.logb 2 (Pb (g c))) ≤ 0 :=
    le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => term a c) hs
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  linarith

theorem M {Ω α C B : Type} [Fintype Ω] [Fintype α] [Fintype C] [Fintype B] (p : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (A : Ω → α) (F : Ω → C) (g : C → B) :
    shannon (pushLaw p (fun w => (A w, F w))) + shannon (pushLaw p (fun w => g (F w)))
      ≤ shannon (pushLaw p (fun w => (A w, g (F w)))) + shannon (pushLaw p F) := by
  set J : α → C → ℝ := fun a c => pushLaw p (fun w => (A w, F w)) (a, c) with hJ
  have h1 : ∀ c, pushLaw p F c = ∑ a, J a c := fun c => (marg p A F c).symm
  have h2 : ∀ a b, pushLaw p (fun w => (A w, g (F w))) (a, b)
      = ∑ c, if g c = b then J a c else 0 := by
    intro a b
    have := push_comp p (fun w => (A w, F w)) (fun x : α × C => (x.1, g x.2)) (a, b)
    rw [this, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : g c = b <;> simp [h, hJ]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [ha']
    · simp
  have h3 : ∀ b, pushLaw p (fun w => g (F w)) b = ∑ c, if g c = b then ∑ a, J a c else 0 := by
    intro b
    rw [push_comp]
    exact Finset.sum_congr rfl fun c _ => by rw [h1]
  have key := M0 g J (fun a c => push_nonneg p hp _ _)
  simp only [shannon_eq, Fintype.sum_prod_type, h1, h2, h3]
  linarith

theorem relabel {Ω V V' : Type} [Fintype Ω] [Fintype V] [Fintype V'] (p : Ω → ℝ) (X : Ω → V)
    (f : V → V') (hf : Function.Injective f) :
    shannon (pushLaw p (fun w => f (X w))) = shannon (pushLaw p X) := by
  rw [shannon_eq, shannon_eq]
  congr 1
  have h1 : ∀ v, pushLaw p (fun w => f (X w)) (f v) = pushLaw p X v := by
    intro v; simp [pushLaw, hf.eq_iff]
  have h2 : ∀ y, y ∉ Finset.univ.image f → phi (pushLaw p (fun w => f (X w)) y) = 0 := by
    intro y hy
    have : pushLaw p (fun w => f (X w)) y = 0 := by
      unfold pushLaw
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]
      intro h
      exact hy (Finset.mem_image.mpr ⟨X w, Finset.mem_univ _, h⟩)
    rw [this]; simp [phi]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun y _ hy => h2 y hy),
    Finset.sum_image (fun x _ y _ h => hf h)]
  exact Finset.sum_congr rfl fun v _ => by rw [h1]

theorem cond_entropy {Ω V Z : Type} [Fintype Ω] [Fintype V] [Fintype Z] (p : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (Vv : Ω → V) (Zv : Ω → Z) :
    ∑ z, pushLaw p Zv z * shannon (pushLaw (given p Zv z) Vv)
      = shannon (pushLaw p (fun w => (Vv w, Zv w))) - shannon (pushLaw p Zv) := by
  have G1 : ∀ z v, pushLaw (given p Zv z) Vv v
      = pushLaw p (fun w => (Vv w, Zv w)) (v, z) / pushLaw p Zv z := by
    intro z v
    simp only [given, pushLaw]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : Vv w = v <;> by_cases h2 : Zv w = z <;> simp [h1, h2]
  have G2 : ∀ Jv P : ℝ, 0 ≤ Jv → Jv ≤ P → P * phi (Jv / P) = phi Jv - Jv * Real.logb 2 P := by
    intro Jv P h0 h1
    unfold phi
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have hP : 0 < P := lt_of_lt_of_le h h1
      rw [Real.logb_div h.ne' hP.ne']
      field_simp
  have hz : ∀ z, pushLaw p Zv z * shannon (pushLaw (given p Zv z) Vv)
      = -∑ v, phi (pushLaw p (fun w => (Vv w, Zv w)) (v, z)) + phi (pushLaw p Zv z) := by
    intro z
    rw [shannon_eq, mul_neg, Finset.mul_sum]
    have : ∀ v, pushLaw p Zv z * phi (pushLaw (given p Zv z) Vv v)
        = phi (pushLaw p (fun w => (Vv w, Zv w)) (v, z))
          - pushLaw p (fun w => (Vv w, Zv w)) (v, z) * Real.logb 2 (pushLaw p Zv z) := by
      intro v
      rw [G1]
      refine G2 _ _ (push_nonneg p hp _ _) ?_
      rw [← marg p Vv Zv z]
      exact Finset.single_le_sum (f := fun v => pushLaw p (fun w => (Vv w, Zv w)) (v, z))
        (fun v _ => push_nonneg p hp _ _) (Finset.mem_univ v)
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, marg]
    unfold phi; ring
  simp only [hz, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [shannon_eq, shannon_eq, Fintype.sum_prod_type_right]
  ring

theorem avg_formula {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (Xv : Ω → X) (Yv : Ω → Y) (Zv : Ω → Z) :
    averagedConditionalInfo p Xv Yv Zv =
      shannon (pushLaw p (fun w => (Xv w, Zv w))) + shannon (pushLaw p (fun w => (Yv w, Zv w)))
        - shannon (pushLaw p (fun w => ((Xv w, Yv w), Zv w))) - shannon (pushLaw p Zv) := by
  unfold averagedConditionalInfo mutualAt classicalMutualInfo
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [cond_entropy p hp Xv Zv, cond_entropy p hp Yv Zv,
    cond_entropy p hp (fun w => (Xv w, Yv w)) Zv]
  ring

theorem prod_entropy {X Y : Type} [Fintype X] [Fintype Y] (q : X × Y → ℝ) (u : X → ℝ)
    (v : Y → ℝ) (hq : ∀ x y, q (x, y) = u x * v y) (hu : ∑ x, u x = 1) (hv : ∑ y, v y = 1) :
    shannon q = shannon u + shannon v := by
  rw [shannon_eq, shannon_eq, shannon_eq, Fintype.sum_prod_type]
  have hphi : ∀ a b : ℝ, phi (a * b) = b * phi a + a * phi b := by
    intro a b
    unfold phi
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    rw [Real.logb_mul ha hb]; ring
  simp only [hq, hphi, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hu, hv]
  ring

theorem subadd {Ω α C : Type} [Fintype Ω] [Fintype α] [Fintype C] (p : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (A : Ω → α) (F : Ω → C) :
    shannon (pushLaw p (fun w => (A w, F w))) ≤ shannon (pushLaw p A) + shannon (pushLaw p F) := by
  have h := M p hp A F (fun _ => ())
  have h0 : shannon (pushLaw p (fun _ : Ω => ())) = 0 := by
    rw [shannon_eq]
    simp [pushLaw, ht, phi]
  have h1 : shannon (pushLaw p (fun w => (A w, ()))) = shannon (pushLaw p A) :=
    relabel p A (fun a => (a, ())) (fun a b h => (Prod.mk.inj h).1)
  rw [h0, h1] at h
  linarith

def comb {m : ℕ} {A : Fin m → Type} (i : Fin m) (a : A i)
    (o : (j : {j : Fin m // j ≠ i}) → A j.val) : (j : Fin m) → A j :=
  fun j => if h : j = i then h ▸ a else o ⟨j, h⟩

theorem indep_entropy {Omega : Type} [Fintype Omega] {m : ℕ} {A : Fin m → Type}
    [∀ i, Fintype (A i)] (p : Law Omega)
    (key : (i : Fin m) → Omega → A i)
    (hind : JointIndependent p.prob key) (i : Fin m) :
    shannon (pushLaw p.prob (fun w => (key i w, others key i w)))
      = shannon (pushLaw p.prob (key i)) + shannon (pushLaw p.prob (others key i)) := by
  set Q : ((j : {j : Fin m // j ≠ i}) → A j.val) → ℝ :=
    fun o => ∏ j : {j : Fin m // j ≠ i}, pushLaw p.prob (key j.val) (o j) with hQ
  have ha : ∀ a o, pushLaw p.prob (fun w => (key i w, others key i w)) (a, o)
      = pushLaw p.prob (key i) a * Q o := by
    intro a o
    have e1 : pushLaw p.prob (fun w => (key i w, others key i w)) (a, o)
        = pushLaw p.prob (fun w j => key j w) (comb i a o) := by
      unfold pushLaw
      refine Finset.sum_congr rfl fun w _ => ?_
      have : ((key i w, others key i w) = (a, o)) ↔ ((fun j => key j w) = comb i a o) := by
        constructor
        · intro h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          funext j
          by_cases hj : j = i
          · subst hj; simp [comb, h1]
          · simp only [comb, dif_neg hj]
            exact congrFun h2 ⟨j, hj⟩
        · intro h
          refine Prod.ext ?_ ?_
          · have := congrFun h i
            simpa [comb] using this
          · funext j
            have := congrFun h j.val
            simpa [comb, j.2, others] using this
      by_cases hh : (key i w, others key i w) = (a, o)
      · rw [if_pos hh, if_pos (this.mp hh)]
      · rw [if_neg hh, if_neg (fun h' => hh (this.mpr h'))]
    rw [e1, hind (comb i a o), Fintype.prod_eq_mul_prod_compl i]
    congr 1
    · simp [comb]
    · rw [hQ]
      simp only
      rw [Finset.prod_subtype (p := fun j : Fin m => j ≠ i) _ (by intro x; simp)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [comb, j.2]
  have hu : ∑ a, pushLaw p.prob (key i) a = 1 := by rw [push_total, p.total]
  have hb : ∀ o, pushLaw p.prob (others key i) o = Q o := by
    intro o
    rw [← marg p.prob (key i) (others key i) o]
    simp only [ha, ← Finset.sum_mul, hu, one_mul]
  have hv : ∑ o, pushLaw p.prob (others key i) o = 1 := by rw [push_total, p.total]
  exact prod_entropy _ _ _ (fun a o => by rw [ha, hb]) hu hv

theorem cond_indep {Omega E : Type}
    [Fintype Omega] [Fintype E] {m : ℕ} {A : Fin m → Type}
    [∀ i, Fintype (A i)] (p : Law Omega)
    (key : (i : Fin m) → Omega → A i) (eve : Omega → E)
    (hind : JointIndependent p.prob key) (i : Fin m) :
    averagedConditionalInfo p.prob (key i) eve (previous key i) ≤
      averagedConditionalInfo p.prob (key i) eve (others key i) := by
  rw [H24.avg_formula p.prob p.nonneg, H24.avg_formula p.prob p.nonneg]
  have hI := H24.indep_entropy p key hind i
  have hS := H24.subadd p.prob p.nonneg p.total (key i) (previous key i)
  have hM : shannon (pushLaw p.prob (fun w => (key i w, (eve w, others key i w))))
      + shannon (pushLaw p.prob (fun w => (eve w, previous key i w)))
      ≤ shannon (pushLaw p.prob (fun w => (key i w, (eve w, previous key i w))))
        + shannon (pushLaw p.prob (fun w => (eve w, others key i w))) :=
    H24.M p.prob p.nonneg (key i) (fun w => (eve w, others key i w))
      (fun eo => (eo.1, fun j : {j : Fin m // j < i} => eo.2 ⟨j.val, ne_of_lt j.2⟩))
  have r1 : shannon (pushLaw p.prob (fun w => ((key i w, eve w), others key i w)))
      = shannon (pushLaw p.prob (fun w => (key i w, (eve w, others key i w)))) :=
    H24.relabel p.prob (fun w => (key i w, (eve w, others key i w)))
      (fun x => ((x.1, x.2.1), x.2.2)) (by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [h1, h2, h3])
  have r2 : shannon (pushLaw p.prob (fun w => ((key i w, eve w), previous key i w)))
      = shannon (pushLaw p.prob (fun w => (key i w, (eve w, previous key i w)))) :=
    H24.relabel p.prob (fun w => (key i w, (eve w, previous key i w)))
      (fun x => ((x.1, x.2.1), x.2.2)) (by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [h1, h2, h3])
  rw [r1, r2, hI]
  linarith

def Pk {Omega : Type} {m : ℕ} {A : Fin m → Type} (key : (i : Fin m) → Omega → A i) (k : ℕ)
    (w : Omega) : (j : {j : Fin m // j.val < k}) → A j.val := fun j => key j.val w

theorem le_finiteMax (s : Finset ℝ) (x : ℝ) (hx : x ∈ s) : x ≤ finiteMax s := by
  unfold finiteMax
  rw [dif_pos ⟨x, hx⟩]
  exact Finset.le_max' s x hx

theorem chain {Omega E : Type} [Fintype Omega] [Fintype E] {m : ℕ} {A : Fin m → Type}
    [∀ i, Fintype (A i)] (p : Law Omega)
    (key : (i : Fin m) → Omega → A i) (eve : Omega → E) :
    classicalMutualInfo p.prob (fun w i => key i w) eve =
      ∑ i : Fin m, averagedConditionalInfo p.prob (key i) eve (previous key i) := by
  set a : ℕ → ℝ := fun k => shannon (pushLaw p.prob (Pk key k)) with ha
  set b : ℕ → ℝ := fun k => shannon (pushLaw p.prob (fun w => (eve w, Pk key k w))) with hb
  have inj1 : ∀ i : Fin m, Function.Injective
      (fun π : (j : {j : Fin m // j.val < i.val + 1}) → A j.val =>
        (π ⟨i, Nat.lt_succ_self _⟩,
          fun j : {j : Fin m // j < i} => π ⟨j.val, Nat.lt_succ_of_lt (Fin.lt_def.mp j.2)⟩)) := by
    intro i π π' h
    have h' : (π ⟨i, Nat.lt_succ_self _⟩,
          fun j : {j : Fin m // j < i} => π ⟨j.val, Nat.lt_succ_of_lt (Fin.lt_def.mp j.2)⟩) =
        (π' ⟨i, Nat.lt_succ_self _⟩,
          fun j : {j : Fin m // j < i} => π' ⟨j.val, Nat.lt_succ_of_lt (Fin.lt_def.mp j.2)⟩) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    funext ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; exact h1
    · have hlt : j < i := lt_of_le_of_ne (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)) hji
      exact congrFun h2 ⟨j, hlt⟩
  have inj2 : ∀ i : Fin m, Function.Injective
      (fun π : (j : {j : Fin m // j.val < i.val}) → A j.val =>
        fun j : {j : Fin m // j < i} => π ⟨j.val, Fin.lt_def.mp j.2⟩) := by
    intro i π π' h
    funext ⟨j, hj⟩
    exact congrFun h ⟨j, Fin.lt_def.mpr hj⟩
  have e1 : ∀ i : Fin m, shannon (pushLaw p.prob (fun w => (key i w, previous key i w)))
      = a (i.val + 1) := fun i => relabel p.prob (Pk key (i.val + 1)) _ (inj1 i)
  have e2 : ∀ i : Fin m, shannon (pushLaw p.prob (previous key i)) = a i.val :=
    fun i => relabel p.prob (Pk key i.val) _ (inj2 i)
  have e3 : ∀ i : Fin m, shannon (pushLaw p.prob (fun w => (eve w, previous key i w)))
      = b i.val := fun i =>
    relabel p.prob (fun w => (eve w, Pk key i.val w))
      (fun x : E × ((j : {j : Fin m // j.val < i.val}) → A j.val) =>
        (x.1, fun j : {j : Fin m // j < i} => x.2 ⟨j.val, Fin.lt_def.mp j.2⟩)) (by
        rintro ⟨e, π⟩ ⟨e', π'⟩ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have : π = π' := inj2 i h2
        simp only at h1
        rw [h1, this])
  have e4 : ∀ i : Fin m, shannon (pushLaw p.prob (fun w => ((key i w, eve w), previous key i w)))
      = b (i.val + 1) := fun i =>
    relabel p.prob (fun w => (eve w, Pk key (i.val + 1) w))
      (fun x : E × ((j : {j : Fin m // j.val < i.val + 1}) → A j.val) =>
        ((x.2 ⟨i, Nat.lt_succ_self _⟩, x.1),
          fun j : {j : Fin m // j < i} => x.2 ⟨j.val, Nat.lt_succ_of_lt (Fin.lt_def.mp j.2)⟩)) (by
        rintro ⟨e, π⟩ ⟨e', π'⟩ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h1
        have : π = π' := inj1 i (Prod.ext h3 h2)
        simp only at h4
        rw [h4, this])
  have a0 : a 0 = 0 := by
    have h1 : shannon (pushLaw p.prob (fun w => (fun _ => ()) (Pk key 0 w)))
        = shannon (pushLaw p.prob (Pk key 0)) :=
      relabel p.prob (Pk key 0) (fun _ => ()) (by
        intro π π' _
        funext j
        exact absurd j.2 (Nat.not_lt_zero _))
    rw [ha]
    simp only
    rw [← h1, shannon_eq]
    simp [pushLaw, p.total, phi]
  have b0 : b 0 = shannon (pushLaw p.prob eve) := by
    have h1 := relabel p.prob (fun w => (eve w, Pk key 0 w))
      (fun x : E × ((j : {j : Fin m // j.val < 0}) → A j.val) => x.1) (by
        rintro ⟨e, π⟩ ⟨e', π'⟩ h
        simp only at h
        refine Prod.ext h ?_
        funext j
        exact absurd j.2 (Nat.not_lt_zero _))
    exact h1.symm
  have injm : Function.Injective
      (fun π : (j : {j : Fin m // j.val < m}) → A j.val => fun j : Fin m => π ⟨j, j.2⟩) := by
    intro π π' h
    funext ⟨j, hj⟩
    exact congrFun h j
  have am : a m = shannon (pushLaw p.prob (fun w i => key i w)) :=
    (relabel p.prob (Pk key m) _ injm).symm
  have bm : b m = shannon (pushLaw p.prob (fun w => ((fun i => key i w), eve w))) := by
    have h1 := relabel p.prob (fun w => (eve w, Pk key m w))
      (fun x : E × ((j : {j : Fin m // j.val < m}) → A j.val) =>
        ((fun j : Fin m => x.2 ⟨j, j.2⟩), x.1)) (by
        rintro ⟨e, π⟩ ⟨e', π'⟩ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have : π = π' := injm h1
        simp only at h2
        rw [h2, this])
    exact h1.symm
  have hterm : ∀ i : Fin m, averagedConditionalInfo p.prob (key i) eve (previous key i)
      = (a (i.val + 1) - a i.val) - (b (i.val + 1) - b i.val) := by
    intro i
    rw [avg_formula p.prob p.nonneg, e1, e2, e3, e4]; ring
  simp only [hterm]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k => a (k + 1) - a k) m,
    Fin.sum_univ_eq_sum_range (fun k => b (k + 1) - b k) m, Finset.sum_range_sub,
    Finset.sum_range_sub, a0, b0, am, bm]
  unfold classicalMutualInfo
  ring

end H24

theorem solution {Omega E : Type}
    [Fintype Omega] [Fintype E] {m : ℕ} (hm : 1 ≤ m)
    {A : Fin m → Type} [∀ i, Fintype (A i)] (p : Law Omega)
    (key : (i : Fin m) → Omega → A i) (eve : Omega → E)
    (hind : JointIndependent p.prob key) :
    classicalMutualInfo p.prob (fun w i => key i w) eve ≤
      m * disclosureMaximum p.prob key eve := by
  rw [H24.chain p key eve]
  have h1 : ∀ i : Fin m, averagedConditionalInfo p.prob (key i) eve (previous key i)
      ≤ disclosureMaximum p.prob key eve := by
    intro i
    refine le_trans (H24.cond_indep p key eve hind i) ?_
    unfold averagedConditionalInfo
    have hs : ∑ z, pushLaw p.prob (others key i) z = 1 := by rw [H24.push_total, p.total]
    have : ∀ z, pushLaw p.prob (others key i) z * mutualAt p.prob (key i) eve (others key i) z
        ≤ pushLaw p.prob (others key i) z * disclosureMaximum p.prob key eve := by
      intro z
      rcases (H24.push_nonneg p.prob p.nonneg (others key i) z).eq_or_lt with h | h
      · rw [← h]; simp
      · refine mul_le_mul_of_nonneg_left ?_ h.le
        apply H24.le_finiteMax
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_image]
        exact ⟨z, by simp [h], rfl⟩
    refine le_trans (Finset.sum_le_sum fun z _ => this z) ?_
    rw [← Finset.sum_mul, hs, one_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => h1 i) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
