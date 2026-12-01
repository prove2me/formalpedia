-- Prove2me | solution 1 for Loeffen2008.Full.weibull_density_completely_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:58:10.877879+00:00
-- url     : https://prove2.me/submissions/076a7033-0ac6-4794-9aa1-3fa378108039

import Theorems.hex_5b.hex_e1.Thm_Loeffen2008_Full_negative_exponential_completely_monotone
import Theorems.hex_d9.hex_eb.Thm_Loeffen2008_Full_nonpositive_power_density_completely_monotone
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set
open scoped Topology BigOperators
noncomputable section

lemma weibull_survival_completely_monotone
    (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hr1 : r < 1) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => Real.exp (-c * Real.rpow x r)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n *
        iteratedDerivWithin n
          (fun x : ℝ => Real.exp (-c * Real.rpow x r)) (Ioi 0) x := by
  let f : ℝ → ℝ := fun x => x ^ r
  let g : ℝ → ℝ := fun y => Real.exp (-c*y)
  have hf : ContDiffOn ℝ ⊤ f (Ioi 0) := by
    apply ContDiffOn.rpow contDiffOn_id contDiffOn_const
    intro x hx
    exact ne_of_gt hx
  have hg : ContDiffOn ℝ ⊤ g (Ioi 0) :=
    (Loeffen2008.Full.negative_exponential_completely_monotone c hc).1
  have hmaps : MapsTo f (Ioi 0) (Ioi 0) := by
    intro x hx
    exact Real.rpow_pos_of_pos hx r
  have hcomp : ContDiffOn ℝ ⊤ (g ∘ f) (Ioi 0) :=
    hg.comp hf hmaps
  have hcompose : (g ∘ f) =
      (fun x : ℝ => Real.exp (-c * Real.rpow x r)) := by
    funext x
    simp [f, g]
  have hcont : ContDiffOn ℝ ⊤
      (fun x : ℝ => Real.exp (-c * Real.rpow x r)) (Ioi 0) := by
    simpa [hcompose] using hcomp
  have hcoef : ∀ k : ℕ,
      0 ≤ (-1 : ℝ)^k * (descPochhammer ℝ (k+1)).eval r := by
    intro k
    induction k with
    | zero =>
        simpa using hr.le
    | succ k ih =>
        rw [pow_succ, descPochhammer_succ_eval]
        have hfac : 0 ≤ - (r - ((k+1 : ℕ) : ℝ)) := by
          have hk : (1 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
          linarith
        have hprod : 0 ≤
            ((-1 : ℝ)^k * (descPochhammer ℝ (k+1)).eval r) *
              (-(r - ((k+1 : ℕ) : ℝ))) :=
          mul_nonneg ih hfac
        calc
          0 ≤ ((-1 : ℝ)^k * (descPochhammer ℝ (k+1)).eval r) *
              (-(r - ((k+1 : ℕ) : ℝ))) := hprod
          _ = (-1 : ℝ)^(k+1) *
              ((descPochhammer ℝ (k+1)).eval r *
                (r - ((k+1 : ℕ) : ℝ))) := by
                  rw [pow_succ]
                  ring
  have hpowerSign : ∀ (m : ℕ) (x : ℝ), 0 < m → 0 < x →
      0 ≤ (-1 : ℝ)^(m-1) * iteratedDeriv m f x := by
    intro m x hm hx
    have hm' : m = (m-1)+1 := by omega
    have hco := hcoef (m-1)
    have hpow : 0 < x ^ (r - (m : ℝ)) :=
      Real.rpow_pos_of_pos hx _
    have hformula : iteratedDeriv m f x =
        (descPochhammer ℝ m).eval r * x ^ (r - (m : ℝ)) := by
      dsimp [f]
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
    have hidx : (m-1)+1 = m :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm))
    have hco' : 0 ≤ (-1 : ℝ)^(m-1) *
        (descPochhammer ℝ m).eval r := by
      simpa only [hidx] using hco
    rw [hformula]
    calc
      0 ≤ ((-1 : ℝ)^(m-1) * (descPochhammer ℝ m).eval r) *
          x ^ (r - (m : ℝ)) :=
        mul_nonneg hco' (le_of_lt hpow)
      _ = (-1 : ℝ)^(m-1) *
          ((descPochhammer ℝ m).eval r * x ^ (r - (m : ℝ))) := by ring
  constructor
  · exact hcont
  · intro n x hx
    have hsurvFinite : ContDiffWithinAt ℝ n
        (fun z : ℝ => g (f z)) (Ioi 0) x := by
      simpa [f, g] using (hcont x hx).of_le (by simp)
    have hsurvAt : ContDiffAt ℝ n
        (fun z : ℝ => g (f z)) x :=
      hsurvFinite.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hfAt : ContDiffAt ℝ n f x :=
      ((hf x hx).of_le (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hfx : 0 < f x := by
      exact Real.rpow_pos_of_pos hx r
    have hgAt : ContDiffAt ℝ n g (f x) :=
      ((hg (f x) hfx).of_le (by simp)).contDiffAt
        (isOpen_Ioi.mem_nhds hfx)
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hsurvAt hx
    have hEqOn : Set.EqOn (fun z : ℝ => g (f z))
        (fun z : ℝ => Real.exp (-c * Real.rpow z r)) (Ioi 0) := by
      intro z hz
      exact congrFun hcompose z
    have hwithinCongr := iteratedDerivWithin_congr (n := n) hEqOn
    have hwithinTarget :
        iteratedDerivWithin n
          (fun z : ℝ => Real.exp (-c * Real.rpow z r)) (Ioi 0) x =
        iteratedDeriv n (g ∘ f) x := by
      calc
        _ = iteratedDerivWithin n (fun z : ℝ => g (f z)) (Ioi 0) x :=
          (hwithinCongr hx).symm
        _ = iteratedDeriv n (g ∘ f) x := by
          simpa [Function.comp_def] using hwithin
    have hFaa :
        iteratedDeriv n (g ∘ f) x =
          ∑ q : OrderedFinpartition n,
            iteratedDeriv q.length g (f x) *
              ∏ j : Fin q.length, iteratedDeriv (q.partSize j) f x := by
      exact iteratedDeriv_comp_eq_sum_orderedFinpartition hgAt hfAt le_rfl
    have hsumParts (q : OrderedFinpartition n) :
        (∑ j : Fin q.length, q.partSize j) = n := by
      have hcard := Fintype.card_congr q.equivSigma
      simpa using hcard
    have hpartPos (q : OrderedFinpartition n) (j : Fin q.length) :
        0 < q.partSize j :=
      Nat.pos_iff_ne_zero.mpr
        (OrderedFinpartition.neZero_partSize q j).out
    have hsumPartMinus (q : OrderedFinpartition n) :
        (∑ j : Fin q.length, (q.partSize j - 1)) + q.length = n := by
      calc
        (∑ j : Fin q.length, (q.partSize j - 1)) + q.length =
            ∑ j : Fin q.length, ((q.partSize j - 1) + 1) := by
              simp [Finset.sum_add_distrib]
        _ = ∑ j : Fin q.length, q.partSize j := by
              apply Finset.sum_congr rfl
              intro j hj
              exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
                (Nat.ne_of_gt (hpartPos q j)))
        _ = n := hsumParts q
    have hlen (q : OrderedFinpartition n) : q.length ≤ n := by
      calc
        q.length = ∑ j : Fin q.length, (1 : ℕ) := by simp
        _ ≤ ∑ j : Fin q.length, q.partSize j := by
          apply Finset.sum_le_sum
          intro j hj
          exact Nat.succ_le_of_lt (hpartPos q j)
        _ = n := hsumParts q
    have hsumExponent (q : OrderedFinpartition n) :
        ∑ j : Fin q.length, (q.partSize j - 1) = n - q.length := by
      calc
        ∑ j : Fin q.length, (q.partSize j - 1) =
            ((∑ j : Fin q.length, (q.partSize j - 1)) + q.length) - q.length := by
              simp
        _ = n - q.length := by rw [hsumPartMinus q]
    have hsignPower (q : OrderedFinpartition n) :
        (-1 : ℝ)^n =
          (-1 : ℝ)^q.length *
            ∏ j : Fin q.length, (-1 : ℝ)^(q.partSize j - 1) := by
      have hprod := Finset.prod_pow_eq_pow_sum
        (Finset.univ : Finset (Fin q.length))
        (fun j : Fin q.length => q.partSize j - 1) (-1 : ℝ)
      have hprod' :
          (∏ j : Fin q.length, (-1 : ℝ)^(q.partSize j - 1)) =
            (-1 : ℝ)^(n - q.length) := by
        simpa [hsumExponent q] using hprod
      rw [hprod']
      have hsum : q.length + (n - q.length) = n := by
        calc
          q.length + (n - q.length) = (n - q.length) + q.length := by omega
          _ = n := Nat.sub_add_cancel (hlen q)
      rw [← pow_add, hsum]
    have htermSign (q : OrderedFinpartition n) :
        0 ≤ (-1 : ℝ)^n *
          (iteratedDeriv q.length g (f x) *
            ∏ j : Fin q.length, iteratedDeriv (q.partSize j) f x) := by
      have houterAt : ContDiffAt ℝ q.length g (f x) :=
        hgAt.of_le (by exact_mod_cast hlen q)
      have houterWithin := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioi (0 : ℝ)) houterAt hfx
      have houter := (Loeffen2008.Full.negative_exponential_completely_monotone
        c hc).2 q.length (f x) hfx
      rw [houterWithin] at houter
      have hinner : ∀ j : Fin q.length,
          0 ≤ (-1 : ℝ)^(q.partSize j - 1) *
            iteratedDeriv (q.partSize j) f x := by
        intro j
        exact hpowerSign (q.partSize j) x (hpartPos q j) hx
      have hinnerProd : 0 ≤
          ∏ j : Fin q.length,
            ((-1 : ℝ)^(q.partSize j - 1) *
              iteratedDeriv (q.partSize j) f x) := by
        apply Finset.prod_nonneg
        intro j hj
        exact hinner j
      have hcombined := mul_nonneg houter hinnerProd
      have heq :
          (-1 : ℝ)^n *
              (iteratedDeriv q.length g (f x) *
                ∏ j : Fin q.length, iteratedDeriv (q.partSize j) f x) =
            ((-1 : ℝ)^q.length * iteratedDeriv q.length g (f x)) *
              ∏ j : Fin q.length,
                ((-1 : ℝ)^(q.partSize j - 1) *
                  iteratedDeriv (q.partSize j) f x) := by
        rw [hsignPower q, Finset.prod_mul_distrib]
        ring
      rw [heq]
      exact hcombined
    have hsumSign : 0 ≤
        ∑ q : OrderedFinpartition n,
          (-1 : ℝ)^n *
            (iteratedDeriv q.length g (f x) *
              ∏ j : Fin q.length, iteratedDeriv (q.partSize j) f x) := by
      apply Finset.sum_nonneg
      intro q hq
      exact htermSign q
    rw [hwithinTarget]
    rw [hFaa, Finset.mul_sum]
    exact hsumSign

theorem solution (c r : ℝ) (hc : 0 < c) (hr : 0 < r) (hr1 : r < 1) :
    ContDiffOn ℝ ⊤
      (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) x := by
  let f : ℝ → ℝ := fun x => (c*r) * Real.rpow x (r-1)
  let g : ℝ → ℝ := fun x => Real.exp (-c*Real.rpow x r)
  have hp : r - 1 ≤ 0 := by linarith
  have hf : ContDiffOn ℝ ⊤ f (Ioi 0) :=
    (Loeffen2008.Full.nonpositive_power_density_completely_monotone
      (c*r) (r-1) (mul_pos hc hr) hp).1
  have hg : ContDiffOn ℝ ⊤ g (Ioi 0) :=
    (weibull_survival_completely_monotone c r hc hr hr1).1
  have hcont : ContDiffOn ℝ ⊤
      (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) := by
    simpa [f, g, mul_assoc] using hf.mul hg
  constructor
  · exact hcont
  · intro n x hx
    have hcontAt : ContDiffAt ℝ n (fun z : ℝ => f z * g z) x :=
      ((hcont x hx).of_le (by simp)).contDiffAt
        (isOpen_Ioi.mem_nhds hx)
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hcontAt hx
    have hfSign : ∀ i : ℕ, 0 ≤ (-1 : ℝ)^i * iteratedDeriv i f x := by
      intro i
      have hfi : ContDiffAt ℝ i f x :=
        ((hf x hx).of_le (by simp)).contDiffAt
          (isOpen_Ioi.mem_nhds hx)
      have hfw := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioi (0 : ℝ)) hfi hx
      have h := (Loeffen2008.Full.nonpositive_power_density_completely_monotone
        (c*r) (r-1) (mul_pos hc hr) hp).2 i x hx
      rw [hfw] at h
      simpa [f, mul_assoc] using h
    have hgSign : ∀ j : ℕ, 0 ≤ (-1 : ℝ)^j * iteratedDeriv j g x := by
      intro j
      have hgj : ContDiffAt ℝ j g x :=
        ((hg x hx).of_le (by simp)).contDiffAt
          (isOpen_Ioi.mem_nhds hx)
      have hgw := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioi (0 : ℝ)) hgj hx
      have h := (weibull_survival_completely_monotone c r hc hr hr1).2 j x hx
      rw [hgw] at h
      simpa [g] using h
    have hleib :
        iteratedDeriv n (fun z : ℝ => f z * g z) x =
          ∑ i ∈ Finset.range (n+1),
            (n.choose i : ℝ) * iteratedDeriv i f x *
              iteratedDeriv (n-i) g x := by
      exact iteratedDeriv_mul
        ((hf x hx).of_le (by simp) |>.contDiffAt (isOpen_Ioi.mem_nhds hx))
        ((hg x hx).of_le (by simp) |>.contDiffAt (isOpen_Ioi.mem_nhds hx))
    have hsum : 0 ≤
        ∑ i ∈ Finset.range (n+1),
          (-1 : ℝ)^n *
            ((n.choose i : ℝ) * iteratedDeriv i f x *
              iteratedDeriv (n-i) g x) := by
      apply Finset.sum_nonneg
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpi := hfSign i
      have hgj := hgSign (n-i)
      have hchoose : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
      have hterm : 0 ≤
          ((-1 : ℝ)^i * iteratedDeriv i f x) *
          ((-1 : ℝ)^(n-i) * iteratedDeriv (n-i) g x) :=
        mul_nonneg hpi hgj
      have hpow : (-1 : ℝ)^n = (-1 : ℝ)^i * (-1 : ℝ)^(n-i) := by
        rw [← pow_add]
        congr 1
        omega
      have hsignprod : 0 ≤ (-1 : ℝ)^n *
          (iteratedDeriv i f x * iteratedDeriv (n-i) g x) := by
        rw [hpow]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
      have hweighted := mul_nonneg hchoose hsignprod
      simpa [mul_assoc, mul_left_comm, mul_comm] using hweighted
    rw [hwithin, hleib, Finset.mul_sum]
    exact hsum
