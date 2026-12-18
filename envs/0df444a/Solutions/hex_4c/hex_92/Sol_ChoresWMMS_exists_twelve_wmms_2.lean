-- Prove2me | solution 2 for ChoresWMMS.exists_twelve_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:08:43.446669+00:00
-- url     : https://prove2.me/submissions/7cd540c0-d13b-458b-b182-af8702df8a34

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Theorems.hex_c7.hex_ea.Thm_ShmoysTardos_lp_rounding

set_option linter.unusedSectionVars false

noncomputable section




namespace ChoresWMMS.Dual

open Finset

variable {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M]

/-- `ω(t)`: the largest weight among agents with multiplier `≤ t` (`0` if none). -/
def om (w lam : N → ℝ) (t : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => if lam i ≤ t then w i else 0)

/-- `R(t)`: total weight of agents with multiplier `> t`. -/
def RR (w lam : N → ℝ) (t : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => t < lam i), w i

theorem le_om (w lam : N → ℝ) (t : ℝ) (i : N) (hi : lam i ≤ t) : w i ≤ om w lam t := by
  have := Finset.le_sup' (fun i => if lam i ≤ t then w i else 0) (Finset.mem_univ i)
  simp only [hi, if_true] at this
  exact this

theorem om_nonneg (w lam : N → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) : 0 ≤ om w lam t := by
  obtain ⟨i⟩ := ‹Nonempty N›
  have := Finset.le_sup' (fun i => if lam i ≤ t then w i else 0) (Finset.mem_univ i)
  refine le_trans ?_ this
  split_ifs; exacts [(hw i).le, le_refl 0]

theorem om_mono (w lam : N → ℝ) {s t : ℝ} (hst : s ≤ t) (hw : ∀ i, 0 < w i) :
    om w lam s ≤ om w lam t := by
  unfold om
  apply Finset.sup'_le
  intro i _
  split_ifs with h
  · exact le_om w lam t i (le_trans h hst)
  · exact om_nonneg w lam hw t

theorem om_le_wmax (w lam : N → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    om w lam t ≤ univ.sup' univ_nonempty w := by
  unfold om
  apply Finset.sup'_le
  intro i _
  split_ifs
  · exact Finset.le_sup' w (Finset.mem_univ i)
  · obtain ⟨j⟩ := ‹Nonempty N›
    exact le_trans (hw j).le (Finset.le_sup' w (Finset.mem_univ j))

/-- The pointwise packing inequality (discrete form of (13) in Nguyen–Elbassioni–Rothe). -/
theorem pointwise (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (lam : N → ℝ) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ 2 * w i → p h ≤ lam i * c i h) (t : ℝ) (ht : 0 < t) :
    ∑ h ∈ univ.filter (fun h => 2 * t * om w lam t < p h), min (p h) (4 * t * om w lam (2 * t))
      ≤ 2 * t * RR w lam t := by
  have hRR : 0 ≤ RR w lam t := Finset.sum_nonneg (fun i _ => (hw i).le)
  rcases (om_nonneg w lam hw (2 * t)).lt_or_eq with hpos | hzero
  · -- the maximizer `a`
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N))
      (fun i => if lam i ≤ 2 * t then w i else 0)
    have ha' : om w lam (2 * t) = if lam a ≤ 2 * t then w a else 0 := ha
    have hla : lam a ≤ 2 * t := by
      by_contra hcon; rw [if_neg hcon] at ha'; linarith
    rw [if_pos hla] at ha'
    obtain ⟨B, hB⟩ := hpack a
    set z : M → ℝ := fun h => min (p h) (4 * t * om w lam (2 * t)) with hzdef
    have hz0 : ∀ h, 0 ≤ z h := fun h => le_min (hp h) (by positivity)
    have hzc : ∀ h, z h ≤ 2 * t * c a h := by
      intro h
      by_cases hel : c a h ≤ 2 * w a
      · calc z h ≤ p h := min_le_left _ _
          _ ≤ lam a * c a h := hdual a h hel
          _ ≤ 2 * t * c a h := mul_le_mul_of_nonneg_right hla (hc a h)
      · push Not at hel
        calc z h ≤ 4 * t * om w lam (2 * t) := min_le_right _ _
          _ = 2 * t * (2 * w a) := by rw [ha']; ring
          _ ≤ 2 * t * c a h := by
              apply mul_le_mul_of_nonneg_left hel.le (by positivity)
    have hbin : ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), z h ≤ 2 * t * w j := by
      intro j
      calc ∑ h ∈ univ.filter (fun h => B h = j), z h
          ≤ ∑ h ∈ univ.filter (fun h => B h = j), 2 * t * c a h := sum_le_sum (fun h _ => hzc h)
        _ = 2 * t * ∑ h ∈ univ.filter (fun h => B h = j), c a h := by rw [mul_sum]
        _ ≤ 2 * t * w j := mul_le_mul_of_nonneg_left (hB j) (by positivity)
    set F := univ.filter (fun h => 2 * t * om w lam t < p h)
    have hcap : 2 * t * om w lam t < 4 * t * om w lam (2 * t) := by
      have := om_mono w lam (show t ≤ 2 * t by linarith) hw
      nlinarith
    -- split by bins
    have hsplit : ∑ h ∈ F, z h = ∑ j, ∑ h ∈ F.filter (fun h => B h = j), z h := by
      rw [Finset.sum_fiberwise_of_maps_to (g := B) (t := univ) (fun _ _ => mem_univ _)]
    show ∑ h ∈ F, z h ≤ _
    rw [hsplit]
    calc ∑ j, ∑ h ∈ F.filter (fun h => B h = j), z h
        ≤ ∑ j, if t < lam j then 2 * t * w j else 0 := by
          apply sum_le_sum
          intro j _
          split_ifs with hj
          · calc ∑ h ∈ F.filter (fun h => B h = j), z h
                ≤ ∑ h ∈ univ.filter (fun h => B h = j), z h := by
                  apply sum_le_sum_of_subset_of_nonneg
                  · intro h; simp only [mem_filter, mem_univ, true_and]; exact fun hh => hh.2
                  · intro h _ _; exact hz0 h
              _ ≤ 2 * t * w j := hbin j
          · push Not at hj
            apply le_of_eq
            apply sum_eq_zero
            intro h hh
            exfalso
            simp only [F, mem_filter, mem_univ, true_and] at hh
            have h1 : 2 * t * om w lam t < z h := lt_min hh.1 hcap
            have h2 : z h ≤ 2 * t * w j := by
              calc z h ≤ ∑ h' ∈ univ.filter (fun h' => B h' = j), z h' := by
                    apply single_le_sum (f := z) (fun h' _ => hz0 h')
                    simp [hh.2]
                _ ≤ 2 * t * w j := hbin j
            have h3 : 2 * t * w j ≤ 2 * t * om w lam t :=
              mul_le_mul_of_nonneg_left (le_om w lam t j hj) (by positivity)
            linarith
      _ = 2 * t * RR w lam t := by
          unfold RR; rw [mul_sum, sum_filter]
  · -- `ω(2t) = 0`: every capped price is `0`
    rw [← hzero]
    apply le_trans _ (mul_nonneg (by positivity) hRR)
    apply le_of_eq
    apply sum_eq_zero
    intro h _
    simp [min_eq_right (hp h)]

/-- Geometric sum: `∑_{k<K, τ 2^k < λ} τ 2^k ≤ 2λ`. -/
theorem geom_bound (τ l : ℝ) (hτ : 0 < τ) (hl : 0 ≤ l) (K : ℕ) :
    ∑ k ∈ (range K).filter (fun k => τ * 2 ^ k < l), τ * 2 ^ k ≤ 2 * l := by
  set S := (range K).filter (fun k => τ * 2 ^ k < l)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sum_empty]; linarith
  · set kmax := S.max' hS
    have hk : τ * 2 ^ kmax < l := (mem_filter.mp (S.max'_mem hS)).2
    calc ∑ k ∈ S, τ * 2 ^ k ≤ ∑ k ∈ range (kmax + 1), τ * 2 ^ k := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hkS
            rw [mem_range]
            exact Nat.lt_succ_of_le (S.le_max' k hkS)
          · intro k _ _; positivity
      _ = τ * (2 ^ (kmax + 1) - 1) := by
          rw [← mul_sum]
          congr 1
          have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (kmax + 1)
          rw [this]; ring
      _ ≤ 2 * l := by
          have : τ * 2 ^ (kmax + 1) = 2 * (τ * 2 ^ kmax) := by ring
          nlinarith

/-- **Dual inequality** (discretized multiscale bound): with eligibility threshold `2w_i`, every
dual pair satisfies `∑ p ≤ 4 ∑ λ_i w_i`. -/
theorem dual_ineq (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ 2 * w i → p h ≤ lam i * c i h) :
    ∑ h, p h ≤ 4 * ∑ i, lam i * w i := by
  have hW0 : 0 ≤ ∑ i, lam i * w i := sum_nonneg (fun i _ => mul_nonneg (hlam i) (hw i).le)
  by_cases hP : ∀ h, p h = 0
  · simp only [hP, sum_const_zero]; linarith
  push Not at hP
  obtain ⟨h0, hh0⟩ := hP
  set Ppos := univ.filter (fun h => 0 < p h)
  have hne : Ppos.Nonempty := ⟨h0, by simp [Ppos]; exact lt_of_le_of_ne (hp h0) (Ne.symm hh0)⟩
  set δ := Ppos.inf' hne p
  have hδ : 0 < δ := by
    obtain ⟨h1, h1m, h1e⟩ := Finset.exists_mem_eq_inf' hne p
    rw [show δ = p h1 from h1e]; exact (mem_filter.mp h1m).2
  have hδle : ∀ h, 0 < p h → δ ≤ p h := fun h hh => Finset.inf'_le p (by simp [Ppos, hh])
  set wmax := univ.sup' univ_nonempty w
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N)) w
  have hwmax : 0 < wmax := by rw [show wmax = w imax from himax]; exact hw imax
  set τ := δ / (4 * wmax)
  have hτ : 0 < τ := by positivity
  set lmax := univ.sup' univ_nonempty lam
  set pmax := univ.sup' (univ_nonempty_iff.mpr ⟨h0⟩) p
  set X := max lmax (pmax / (2 * wmax))
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (X / τ) (one_lt_two : (1 : ℝ) < 2)
  have hXK : X < τ * 2 ^ K := by rw [div_lt_iff₀ hτ] at hK; linarith
  set t : ℕ → ℝ := fun k => τ * 2 ^ k
  have ht : ∀ k, 0 < t k := fun k => by positivity
  have ht2 : ∀ k, t (k + 1) = 2 * t k := fun k => by simp only [t]; ring
  set term : ℕ → M → ℝ := fun k h =>
    if 2 * t k * om w lam (t k) < p h then min (p h) (4 * t k * om w lam (2 * t k)) else 0
  have hterm0 : ∀ k h, 0 ≤ term k h := by
    intro k h; simp only [term]; split_ifs
    · exact le_min (hp h) (mul_nonneg (by linarith [ht k]) (om_nonneg w lam hw _))
    · exact le_refl 0
  -- every price is captured at its crossing scale
  have hkey : ∀ h, p h ≤ ∑ k ∈ range K, term k h := by
    intro h
    rcases (hp h).lt_or_eq with hph | hph
    · set S := (range (K + 1)).filter (fun k => 2 * t k * om w lam (t k) < p h)
      have h0S : 0 ∈ S := by
        simp only [S, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have h1 := om_le_wmax w lam hw (t 0)
        have h2 : t 0 = τ := by simp [t]
        rw [h2]
        calc 2 * τ * om w lam τ ≤ 2 * τ * wmax := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← h2]; exact h1
          _ = δ / 2 := by simp only [τ]; field_simp; ring
          _ < δ := by linarith
          _ ≤ p h := hδle h hph
      have hKS : K ∉ S := by
        simp only [S, mem_filter, mem_range, not_and, not_lt]
        intro _
        have hlm : lam imax ≤ t K := by
          have : lam imax ≤ lmax := Finset.le_sup' lam (mem_univ imax)
          have : lmax ≤ X := le_max_left _ _
          simp only [t]; linarith
        have hom : wmax ≤ om w lam (t K) := by
          rw [show wmax = w imax from himax]; exact le_om w lam _ imax hlm
        have hpm : p h ≤ pmax := Finset.le_sup' p (mem_univ h)
        have hpX : pmax / (2 * wmax) ≤ X := le_max_right _ _
        have : pmax ≤ 2 * wmax * t K := by
          rw [div_le_iff₀ (by positivity)] at hpX
          simp only [t]; nlinarith
        nlinarith [ht K]
      set k0 := S.max' ⟨0, h0S⟩
      have hk0S : k0 ∈ S := S.max'_mem _
      have hk0K : k0 < K := by
        have h1 : k0 < K + 1 := mem_range.mp (mem_filter.mp hk0S).1
        have h2 : k0 ≠ K := fun he => hKS (he ▸ hk0S)
        omega
      have hk1 : k0 + 1 ∉ S := by
        intro hm
        have := S.le_max' (k0 + 1) hm
        omega
      have hcross : p h ≤ 4 * t k0 * om w lam (2 * t k0) := by
        simp only [S, mem_filter, mem_range, not_and, not_lt] at hk1
        have := hk1 (by omega)
        rw [ht2 k0] at this
        linarith
      have hterm : term k0 h = p h := by
        simp only [term]
        rw [if_pos (mem_filter.mp hk0S).2, min_eq_left hcross]
      calc p h = term k0 h := hterm.symm
        _ ≤ ∑ k ∈ range K, term k h :=
          single_le_sum (f := fun k => term k h) (fun k _ => hterm0 k h) (mem_range.mpr hk0K)
    · rw [← hph]; exact sum_nonneg (fun k _ => hterm0 k h)
  calc ∑ h, p h ≤ ∑ h, ∑ k ∈ range K, term k h := sum_le_sum (fun h _ => hkey h)
    _ = ∑ k ∈ range K, ∑ h, term k h := sum_comm
    _ ≤ ∑ k ∈ range K, 2 * t k * RR w lam (t k) := by
        apply sum_le_sum
        intro k _
        have := pointwise w hw c hc hpack lam p hp hdual (t k) (ht k)
        simp only [term]
        rw [← sum_filter]
        exact this
    _ = ∑ i, w i * ∑ k ∈ (range K).filter (fun k => t k < lam i), 2 * t k := by
        simp only [RR, mul_sum, sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro k _
        split_ifs <;> ring
    _ ≤ ∑ i, w i * (4 * lam i) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i).le
        have := geom_bound τ (lam i) hτ (hlam i) K
        rw [← mul_sum] at *
        simp only [t] at *
        rw [← mul_sum]
        linarith
    _ = 4 * ∑ i, lam i * w i := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring

end ChoresWMMS.Dual





namespace ChoresWMMS.Frac

open Finset

variable {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M] [DecidableEq M]

/-- The load vector of an integral assignment. -/
def load (c : N → M → ℝ) (A : M → N) : N → ℝ := fun i => ∑ h, if A h = i then c i h else 0

/-- **Fractional assignment from the dual inequality** (LP duality via Hahn–Banach). -/
theorem frac_exists (w : N → ℝ) (c : N → M → ℝ) (elig : N → M → Prop)
    [∀ i h, Decidable (elig i h)] (hel : ∀ h, ∃ i, elig i h) (β : ℝ)
    (hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, elig i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i)
    (hc : ∀ i h, 0 ≤ c i h) :
    ∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ¬ elig i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧ ∀ i, ∑ h, c i h * x i h ≤ β * w i := by
  classical
  let EA := {A : M → N // ∀ h, elig (A h) h}
  let ld : EA → (N → ℝ) := fun A => load c A.1
  let Φ := Fintype.linearCombination ℝ ld
  let L : Set (N → ℝ) := Φ '' stdSimplex ℝ EA
  let D : Set (N → ℝ) := {y | ∀ i, y i ≤ β * w i}
  by_cases hLD : (L ∩ D).Nonempty
  · obtain ⟨y, ⟨θ, hθ, rfl⟩, hyD⟩ := hLD
    refine ⟨fun i h => ∑ A : EA, θ A * (if A.1 h = i then 1 else 0), ?_, ?_, ?_, ?_⟩
    · intro i h
      exact sum_nonneg (fun A _ => mul_nonneg (hθ.1 A) (by split_ifs <;> norm_num))
    · intro i h hne
      apply sum_eq_zero
      intro A _
      have : A.1 h ≠ i := fun he => hne (he ▸ A.2 h)
      simp [this]
    · intro h
      rw [sum_comm]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      exact hθ.2
    · intro i
      have hy := hyD i
      simp only [Φ, Fintype.linearCombination_apply, ld] at hy
      rw [Finset.sum_apply] at hy
      simp only [Pi.smul_apply, smul_eq_mul] at hy
      calc ∑ h, c i h * ∑ A : EA, θ A * (if A.1 h = i then 1 else 0)
          = ∑ A : EA, θ A * ∑ h, (if A.1 h = i then c i h else 0) := by
            simp only [mul_sum]
            rw [sum_comm]
            apply sum_congr rfl; intro A _; apply sum_congr rfl; intro h _
            split_ifs <;> ring
        _ ≤ β * w i := hy
  · exfalso
    have hdisj : Disjoint L D := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hLD)
    have hLconv : Convex ℝ L := (convex_stdSimplex ℝ EA).linear_image Φ
    have hLcomp : IsCompact L := (isCompact_stdSimplex ℝ EA).image (LinearMap.continuous_on_pi Φ)
    have hDconv : Convex ℝ D := by
      intro y hy z hz a b ha hb hab i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * y i + b * z i ≤ a * (β * w i) + b * (β * w i) :=
            add_le_add (mul_le_mul_of_nonneg_left (hy i) ha) (mul_le_mul_of_nonneg_left (hz i) hb)
        _ = β * w i := by rw [← add_mul, hab, one_mul]
    have hDclosed : IsClosed D := by
      have : D = ⋂ i, {y : N → ℝ | y i ≤ β * w i} := by ext y; simp [D]
      rw [this]
      exact isClosed_iInter (fun i => isClosed_le (continuous_apply i) continuous_const)
    obtain ⟨f, u, v, hfL, huv, hfD⟩ := geometric_hahn_banach_compact_closed hLconv hLcomp hDconv
      hDclosed hdisj
    set μ : N → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ y : N → ℝ, f y = ∑ i, y i * μ i := by
      intro y
      conv_lhs => rw [show y = ∑ i, y i • (Pi.single i (1 : ℝ) : N → ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      simp [μ]
    have hbw : (fun i => β * w i) ∈ D := fun i => le_refl _
    have hμ : ∀ i, μ i ≤ 0 := by
      intro i
      by_contra hpos
      push Not at hpos
      set s := (f (fun i => β * w i) - v) / μ i + 1
      have hs : 0 ≤ s := by
        have := hfD _ hbw
        have : 0 ≤ (f (fun i => β * w i) - v) / μ i := div_nonneg (by linarith) hpos.le
        linarith
      have hmem : (fun j => β * w j - s * (if j = i then 1 else 0)) ∈ D := by
        intro j; simp only; split_ifs <;> try nlinarith
      have h1 := hfD _ hmem
      rw [hf] at h1
      have h2 : ∑ j, (β * w j - s * (if j = i then 1 else 0)) * μ j =
          f (fun i => β * w i) - s * μ i := by
        rw [hf]
        simp only [sub_mul, sum_sub_distrib, mul_assoc]
        congr 1
        simp [mul_ite]
      rw [h2] at h1
      have : s * μ i = f (fun i => β * w i) - v + μ i := by
        simp only [s]; field_simp
      linarith
    set lam : N → ℝ := fun i => - μ i
    have hlam : ∀ i, 0 ≤ lam i := fun i => by simp only [lam]; linarith [hμ i]
    -- the cheapest eligible agent for every item
    have hsel : ∀ h, ∃ i, elig i h ∧ ∀ i', elig i' h → lam i * c i h ≤ lam i' * c i' h := by
      intro h
      obtain ⟨i0, hi0⟩ := hel h
      set S := univ.filter (fun i => elig i h)
      have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
      obtain ⟨i, hiS, hi⟩ := Finset.exists_mem_eq_inf' hS (fun i => lam i * c i h)
      refine ⟨i, (mem_filter.mp hiS).2, fun i' hi' => ?_⟩
      rw [← hi]
      exact Finset.inf'_le _ (by simp [S, hi'])
    choose Astar hAel hAmin using hsel
    let A0 : EA := ⟨Astar, hAel⟩
    set p : M → ℝ := fun h => lam (Astar h) * c (Astar h) h
    have hp : ∀ h, 0 ≤ p h := fun h => mul_nonneg (hlam _) (hc _ _)
    have hP := hdual lam hlam p hp (fun i h hi => hAmin h i hi)
    have hmemL : ld A0 ∈ L := ⟨Pi.single A0 1, ⟨fun A => by
        simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩, by simp [Φ]⟩
    have h1 := hfL _ hmemL
    have h2 := hfD _ hbw
    rw [hf] at h1 h2
    have e1 : ∑ i, ld A0 i * μ i = - ∑ h, p h := by
      simp only [ld, load, A0, sum_mul, p, lam]
      rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro h _
      rw [Finset.sum_eq_single (Astar h)]
      · simp; ring
      · intro i _ hi; simp [Ne.symm hi]
      · simp
    have e2 : ∑ i, β * w i * μ i = - (β * ∑ i, lam i * w i) := by
      simp only [lam, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [e1] at h1
    rw [e2] at h2
    linarith

end ChoresWMMS.Frac





namespace ChoresWMMS.Six

open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem exists_opt (I : Instance N M) (i : N) :
    ∃ B : M → N, WMMS I i = I.w i * unfairness I i B := by
  obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  exact ⟨B, by unfold WMMS; rw [hB]⟩

theorem cost_bundle_eq (I : Instance N M) (i : N) (A : M → N) (j : N) :
    I.cost i (bundle A j) = ∑ h ∈ univ.filter (fun h => A h = j), I.v i h := rfl

theorem wmms_nonneg (I : Instance N M) (hI : I.Valid) (i : N) : 0 ≤ WMMS I i := by
  obtain ⟨B, hB⟩ := exists_opt I i
  rw [hB]
  apply mul_nonneg (hI.1 i).le
  obtain ⟨j⟩ := ‹Nonempty N›
  exact le_trans (div_nonneg (Finset.sum_nonneg (fun e _ => hI.2 i e)) (hI.1 j).le)
    (Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j))

/-- Main theorem: every instance has a `6`-WMMS allocation. -/
theorem exists_six_wmms (I : Instance N M) (hI : I.Valid) : ∃ A : M → N, IsApproxWMMS I 6 A := by
  classical
  by_cases hzero : ∃ i0, ∀ e, I.v i0 e = 0
  · obtain ⟨i0, hi0⟩ := hzero
    refine ⟨fun _ => i0, fun i => ?_⟩
    have : I.cost i (bundle (fun _ => i0) i) = 0 := by
      unfold Instance.cost bundle
      by_cases hi : i0 = i
      · subst hi; simp [hi0]
      · simp [hi]
    rw [this]
    exact mul_nonneg (by norm_num) (wmms_nonneg I hI i)
  push Not at hzero
  have hw := hI.1
  -- every agent has a positive WMMS
  have hpos : ∀ i, 0 < WMMS I i := by
    intro i
    obtain ⟨e, he⟩ := hzero i
    have he' : 0 < I.v i e := lt_of_le_of_ne (hI.2 i e) (Ne.symm he)
    obtain ⟨B, hB⟩ := exists_opt I i
    rw [hB]
    apply mul_pos (hw i)
    have h1 : I.v i e ≤ I.cost i (bundle B (B e)) := by
      unfold Instance.cost bundle
      exact single_le_sum (f := fun e => I.v i e) (fun e _ => hI.2 i e) (by simp)
    have h2 := Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ (B e))
    have h3 : 0 < I.cost i (bundle B (B e)) / I.w (B e) := div_pos (by linarith) (hw _)
    exact lt_of_lt_of_le h3 h2
  -- normalized costs
  set c : N → M → ℝ := fun i h => I.w i * I.v i h / WMMS I i with hcdef
  have hc : ∀ i h, 0 ≤ c i h := fun i h =>
    div_nonneg (mul_nonneg (hw i).le (hI.2 i h)) (hpos i).le
  have hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ I.w j := by
    intro i
    obtain ⟨B, hB⟩ := exists_opt I i
    refine ⟨B, fun j => ?_⟩
    have hunf : I.cost i (bundle B j) / I.w j ≤ unfairness I i B :=
      Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j)
    have hu : unfairness I i B = WMMS I i / I.w i := by
      rw [hB]; field_simp [(hw i).ne']
    rw [hu, div_le_div_iff₀ (hw j) (hw i)] at hunf
    have : ∑ h ∈ univ.filter (fun h => B h = j), c i h =
        I.w i * I.cost i (bundle B j) / WMMS I i := by
      simp only [c, cost_bundle_eq, mul_sum, sum_div]
    rw [this, div_le_iff₀ (hpos i)]
    linarith
  -- eligibility and the dual inequality
  set elig : N → M → Prop := fun i h => c i h ≤ 2 * I.w i
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N)) I.w
  have hel : ∀ h, ∃ i, elig i h := by
    intro h
    refine ⟨imax, ?_⟩
    obtain ⟨B, hB⟩ := hpack imax
    have h1 : c imax h ≤ ∑ h' ∈ univ.filter (fun h' => B h' = B h), c imax h' :=
      single_le_sum (f := fun h => c imax h) (fun h _ => hc imax h) (by simp)
    have h2 : I.w (B h) ≤ I.w imax := by
      rw [← himax]; exact Finset.le_sup' I.w (Finset.mem_univ _)
    show c imax h ≤ 2 * I.w imax
    linarith [hB (B h), hw imax]
  have hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, elig i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ 4 * ∑ i, lam i * I.w i :=
    fun lam hlam p hp hd => Dual.dual_ineq I.w hw c hc hpack lam hlam p hp hd
  obtain ⟨x, hx0, hxel, hx1, hxload⟩ := Frac.frac_exists I.w c elig hel 4 hdual hc
  -- rounding
  set m := Fintype.card N
  set n := Fintype.card M
  set eN := Fintype.equivFin N
  set eM := Fintype.equivFin M
  set p' : Fin m → Fin n → ℝ := fun i j => c (eN.symm i) (eM.symm j) / I.w (eN.symm i)
  set y : Fin m → Fin n → ℝ := fun i j => x (eN.symm i) (eM.symm j)
  have hp' : ∀ i j, 0 ≤ p' i j := fun i j => div_nonneg (hc _ _) (hw _).le
  have hy0 : ∀ i j, 0 ≤ y i j := fun i j => hx0 _ _
  have hy1 : ∀ j, ∑ i, y i j = 1 := by
    intro j
    rw [show (∑ i, y i j) = ∑ i : N, x i (eM.symm j) from
      Equiv.sum_comp eN.symm (fun i => x i (eM.symm j))]
    exact hx1 _
  have hload : ∀ i, ∑ j, p' i j * y i j ≤ 4 := by
    intro i
    have h1 : ∑ j, p' i j * y i j = (∑ h, c (eN.symm i) h * x (eN.symm i) h) / I.w (eN.symm i) := by
      rw [sum_div]
      exact Equiv.sum_comp eM.symm (fun h => c (eN.symm i) h / I.w (eN.symm i) * x (eN.symm i) h)
        |>.trans (by apply sum_congr rfl; intro h _; ring)
    rw [h1, div_le_iff₀ (hw _)]
    exact hxload _
  have hpmax : ∀ i j, 0 < y i j → p' i j ≤ 2 := by
    intro i j hyij
    have hel' : elig (eN.symm i) (eM.symm j) := by
      by_contra hne
      have := hxel _ _ hne
      simp only [y] at hyij
      linarith
    simp only [p']
    rw [div_le_iff₀ (hw _)]
    exact hel'
  obtain ⟨σ, -, -, hσ⟩ := ShmoysTardos.lp_rounding p' (fun _ _ => 0) 4 2 hp' y hy0 hy1 hload
    (by norm_num) hpmax
  refine ⟨fun h => eN.symm (σ (eM h)), fun i => ?_⟩
  have hb := hσ (eN i)
  have hsum : ∑ j ∈ univ.filter (fun j => σ j = eN i), p' (eN i) j =
      (∑ h ∈ univ.filter (fun h => eN.symm (σ (eM h)) = i), I.v i h) / WMMS I i := by
    rw [sum_filter, sum_filter, sum_div]
    rw [← Equiv.sum_comp eM]
    apply sum_congr rfl
    intro h _
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, p', c]
    have : (σ (eM h) = eN i) ↔ (eN.symm (σ (eM h)) = i) := by
      constructor
      · intro hh; rw [hh]; simp
      · intro hh; rw [← hh]; simp
    by_cases hh : σ (eM h) = eN i
    · rw [if_pos hh, if_pos (this.mp hh)]
      field_simp [(hw i).ne']
    · rw [if_neg hh, if_neg (fun h' => hh (this.mpr h'))]
      simp
  rw [hsum, div_le_iff₀ (hpos i)] at hb
  show I.cost i (bundle (fun h => eN.symm (σ (eM h))) i) ≤ 6 * WMMS I i
  rw [cost_bundle_eq]
  linarith

end ChoresWMMS.Six


open ChoresWMMS

theorem solution (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I 12 A := by
  obtain ⟨A, hA⟩ := Six.exists_six_wmms I hI
  refine ⟨A, fun i => le_trans (hA i) ?_⟩
  have := Six.wmms_nonneg I hI i
  linarith
