-- Prove2me | solution 1 for Avram2004.EX.S_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:02.931599+00:00
-- url     : https://prove2.me/submissions/01fe78fe-006d-4a15-b5fa-c99c14a46b66

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.DUAL

open Avram2004.Markov92562e40

noncomputable def gp (t : ℝ≥0) (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * (t / 2 ^ n)

lemma gp_zero (t : ℝ≥0) (n : ℕ) : gp t n 0 = 0 := by simp [gp]

lemma gp_last (t : ℝ≥0) (n : ℕ) : gp t n (2 ^ n) = t := by
  unfold gp
  push_cast
  field_simp

lemma gp_le (t : ℝ≥0) (n k : ℕ) (hk : k ≤ 2 ^ n) : gp t n k ≤ t := by
  calc gp t n k ≤ gp t n (2 ^ n) := by
        unfold gp; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) zero_le
    _ = t := gp_last t n

lemma gp_succ (t : ℝ≥0) (n k : ℕ) : gp t n (k + 1) = gp t n k + t / 2 ^ n := by
  unfold gp; push_cast; ring

lemma exists_gp (t s : ℝ≥0) (hs : s ≤ t) (ht : 0 < t) (n : ℕ) :
    ∃ k ≤ 2 ^ n, s ≤ gp t n k ∧ ((gp t n k : ℝ≥0) : ℝ) < (s : ℝ) + (t : ℝ) / 2 ^ n := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hsr : (s : ℝ) ≤ t := by exact_mod_cast hs
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set k := ⌈(s : ℝ) * 2 ^ n / t⌉₊ with hk
  have h1 : (s : ℝ) * 2 ^ n / t ≤ k := Nat.le_ceil _
  have h1' : (k : ℝ) < (s : ℝ) * 2 ^ n / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkey : ((gp t n k : ℝ≥0) : ℝ) = (k : ℝ) * t / 2 ^ n := by
    unfold gp; push_cast; ring
  refine ⟨k, ?_, ?_, ?_⟩
  · apply Nat.ceil_le.2
    rw [div_le_iff₀ htr]
    push_cast
    nlinarith
  · rw [← NNReal.coe_le_coe, hkey, le_div_iff₀ h2]
    rw [div_le_iff₀ htr] at h1
    linarith
  · rw [hkey, div_lt_iff₀ h2]
    have : (k : ℝ) * t < ((s : ℝ) * 2 ^ n / t + 1) * t := by
      exact mul_lt_mul_of_pos_right h1' htr
    have e : ((s : ℝ) * 2 ^ n / t + 1) * t = (s : ℝ) * 2 ^ n + t := by
      field_simp
    have e2 : ((s : ℝ) + t / 2 ^ n) * 2 ^ n = (s : ℝ) * 2 ^ n + t := by
      field_simp
    linarith

lemma tendsto_small (t : ℝ≥0) : Tendsto (fun n : ℕ => (t : ℝ) / 2 ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

lemma tendsto_gmax (f : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt f (Ici s) s) (t : ℝ≥0)
    (hb : BddAbove (f '' Icc 0 t)) :
    Tendsto (fun n : ℕ => Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (2 ^ n + 1) => f (gp t n k))) atTop (𝓝 (sSup (f '' Icc 0 t))) := by
  have hup : ∀ n : ℕ, Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (2 ^ n + 1) => f (gp t n k)) ≤ sSup (f '' Icc 0 t) := fun n =>
    Finset.sup'_le _ _ fun k _ =>
      le_csSup hb ⟨gp t n k, ⟨zero_le, gp_le t n k (Nat.lt_succ_iff.1 k.2)⟩, rfl⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (hup n).trans_lt ha⟩
  have hne : (f '' Icc 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, has⟩ := exists_lt_of_lt_csSup hne ha
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
  · have hs0 : s = 0 := le_antisymm (ht ▸ hs.2) zero_le
    refine Eventually.of_forall fun n => ?_
    have := Finset.le_sup' (fun k : Fin (2 ^ n + 1) => f (gp t n k))
      (Finset.mem_univ (0 : Fin (2 ^ n + 1)))
    simp only [Fin.val_zero, gp_zero] at this
    rw [hs0] at has
    exact has.trans_le this
  · have hev : ∀ᶠ r in 𝓝[≥] s, a < f r := (hr s).eventually_const_lt has
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    have hu' : (0 : ℝ) < (u : ℝ) - s := by
      have : (s : ℝ) < u := by exact_mod_cast hu
      linarith
    filter_upwards [(tendsto_small t).eventually (gt_mem_nhds hu')] with n hn
    obtain ⟨k, hk, h1, h2⟩ := exists_gp t s hs.2 ht n
    have hmem : gp t n k ∈ Ico s u := by
      refine ⟨h1, ?_⟩
      have : ((gp t n k : ℝ≥0) : ℝ) < u := by linarith
      exact_mod_cast this
    have := Finset.le_sup' (fun k : Fin (2 ^ n + 1) => f (gp t n k))
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 ^ n + 1)))
    exact (hsub hmem).trans_le this

lemma tendsto_gmin (f : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt f (Ici s) s) (t : ℝ≥0)
    (hb : BddBelow (f '' Icc 0 t)) :
    Tendsto (fun n : ℕ => Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin (2 ^ n + 1) => f (gp t n k))) atTop (𝓝 (sInf (f '' Icc 0 t))) := by
  have hlo : ∀ n : ℕ, sInf (f '' Icc 0 t) ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin (2 ^ n + 1) => f (gp t n k)) := fun n =>
    Finset.le_inf' _ _ fun k _ =>
      csInf_le hb ⟨gp t n k, ⟨zero_le, gp_le t n k (Nat.lt_succ_iff.1 k.2)⟩, rfl⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hlo n), fun a ha => ?_⟩
  have hne : (f '' Icc 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, has⟩ := exists_lt_of_csInf_lt hne ha
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
  · have hs0 : s = 0 := le_antisymm (ht ▸ hs.2) zero_le
    refine Eventually.of_forall fun n => ?_
    have := Finset.inf'_le (fun k : Fin (2 ^ n + 1) => f (gp t n k))
      (Finset.mem_univ (0 : Fin (2 ^ n + 1)))
    simp only [Fin.val_zero, gp_zero] at this
    rw [hs0] at has
    exact this.trans_lt has
  · have hev : ∀ᶠ r in 𝓝[≥] s, f r < a := (hr s).eventually_lt_const has
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    have hu' : (0 : ℝ) < (u : ℝ) - s := by
      have : (s : ℝ) < u := by exact_mod_cast hu
      linarith
    filter_upwards [(tendsto_small t).eventually (gt_mem_nhds hu')] with n hn
    obtain ⟨k, hk, h1, h2⟩ := exists_gp t s hs.2 ht n
    have hmem : gp t n k ∈ Ico s u := by
      refine ⟨h1, ?_⟩
      have : ((gp t n k : ℝ≥0) : ℝ) < u := by linarith
      exact_mod_cast this
    have := Finset.inf'_le (fun k : Fin (2 ^ n + 1) => f (gp t n k))
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 ^ n + 1)))
    exact this.trans_lt (hsub hmem)

section grid

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def Yv (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : Fin (2 ^ n + 1) → ℝ :=
  fun k => X (gp t n k) ω

noncomputable def Yr (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : Fin (2 ^ n + 1) → ℝ :=
  fun k => X (gp t n (2 ^ n)) ω - X (gp t n (Fin.rev k : ℕ)) ω

noncomputable def xi (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : Fin (2 ^ n) → ℝ :=
  fun i => X (gp t n (i.succ : ℕ)) ω - X (gp t n (i.castSucc : ℕ)) ω

noncomputable def Acc (N : ℕ) (z : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  fun k => ∑ i : Fin N, if (i : ℕ) < (k : ℕ) then z i else 0

lemma continuous_Acc (N : ℕ) : Continuous (Acc N) := by
  refine continuous_pi fun k => continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

lemma sum_ite_lt (N k : ℕ) (hk : k ≤ N) (d : ℕ → ℝ) :
    ∑ i ∈ Finset.range N, (if i < k then d i else 0) = ∑ i ∈ Finset.range k, d i := by
  rw [← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi)),
    Finset.sum_eq_zero (fun i hi => if_neg (not_lt.2 (Finset.mem_Ico.1 hi).1)), add_zero]

lemma Yv_eq (X : ℝ≥0 → Ω → ℝ) (hX0 : ∀ ω, X 0 ω = 0) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    Yv X t n ω = Acc (2 ^ n) (xi X t n ω) := by
  funext k
  set g : ℕ → ℝ := fun j => X (gp t n j) ω with hg
  have hk : (k : ℕ) ≤ 2 ^ n := Nat.lt_succ_iff.1 k.2
  have e : (∑ i : Fin (2 ^ n), if (i : ℕ) < (k : ℕ) then xi X t n ω i else 0) =
      ∑ i ∈ Finset.range (2 ^ n), (if i < (k : ℕ) then g (i + 1) - g i else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < (k : ℕ) then g (i + 1) - g i else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [xi, hg, Fin.val_succ]
  show g k = _
  unfold Acc
  rw [e, sum_ite_lt _ _ hk, Finset.sum_range_sub g]
  simp [hg, gp_zero, hX0]

lemma Yr_eq (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    Yr X t n ω = Acc (2 ^ n) (fun i => xi X t n ω (Fin.rev i)) := by
  funext k
  have hk : (k : ℕ) ≤ 2 ^ n := Nat.lt_succ_iff.1 k.2
  have e : (∑ i : Fin (2 ^ n), if (i : ℕ) < (k : ℕ) then xi X t n ω (Fin.rev i) else 0) =
      ∑ i ∈ Finset.range (2 ^ n), (if i < (k : ℕ) then
        X (gp t n (2 ^ n - (i + 1) + 1)) ω - X (gp t n (2 ^ n - (i + 1))) ω else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < (k : ℕ) then
        X (gp t n (2 ^ n - (i + 1) + 1)) ω - X (gp t n (2 ^ n - (i + 1))) ω else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [xi, Fin.val_succ, Fin.val_rev]
  have e2 : ∑ i ∈ Finset.range (k : ℕ),
      (X (gp t n (2 ^ n - (i + 1) + 1)) ω - X (gp t n (2 ^ n - (i + 1))) ω) =
      ∑ i ∈ Finset.range (k : ℕ),
        ((fun j => X (gp t n (2 ^ n - j)) ω) i - (fun j => X (gp t n (2 ^ n - j)) ω) (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : 2 ^ n - (i + 1) + 1 = 2 ^ n - i := by
      have := Finset.mem_range.1 hi
      omega
    rw [this]
  unfold Acc Yr
  rw [e, sum_ite_lt _ _ hk, e2, Finset.sum_range_sub' (fun j => X (gp t n (2 ^ n - j)) ω)]
  simp only [Nat.sub_zero, Fin.val_rev]
  congr 3
  omega

variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma xi_measurable (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n)) :
    Measurable (fun ω => xi X t n ω i) :=
  (hX.measurable _).sub (hX.measurable _)

lemma xi_iIndep (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (n : ℕ) :
    iIndepFun (fun i ω => xi X t n ω i) P := by
  have hmono : Monotone (fun k : Fin (2 ^ n + 1) => gp t n k) := by
    intro a b hab
    show gp t n a ≤ gp t n b
    unfold gp
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) zero_le
  exact hX.indep_increments (2 ^ n) _ hmono

lemma xi_law (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (n : ℕ) (i : Fin (2 ^ n)) :
    P.map (fun ω => xi X t n ω i) = P.map (X (t / 2 ^ n)) := by
  have h := (hX.stationary_increments (gp t n i) (t / 2 ^ n)).map_eq
  rw [← gp_succ] at h
  simpa [xi, Fin.val_succ] using h

lemma map_xi (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (n : ℕ) :
    P.map (xi X t n) = Measure.pi (fun _ : Fin (2 ^ n) => P.map (X (t / 2 ^ n))) := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (xi_measurable hX t n i).aemeasurable)).1 (xi_iIndep hX t n)
  have e : (fun ω i => xi X t n ω i) = xi X t n := rfl
  rw [e] at h
  rw [h]
  congr 1
  funext i
  exact xi_law hX t n i

lemma map_xi_rev (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (n : ℕ) :
    P.map (fun ω i => xi X t n ω (Fin.rev i)) =
      Measure.pi (fun _ : Fin (2 ^ n) => P.map (X (t / 2 ^ n))) := by
  have hind := (xi_iIndep hX t n).precomp (Fin.rev_injective)
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (xi_measurable hX t n (Fin.rev i)).aemeasurable)).1 hind
  rw [h]
  congr 1
  funext i
  exact xi_law hX t n (Fin.rev i)

lemma map_Yv_eq_Yr (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (n : ℕ) :
    P.map (Yv X t n) = P.map (Yr X t n) := by
  have e1 : Yv X t n = Acc (2 ^ n) ∘ xi X t n := funext fun ω => Yv_eq X hX.start_zero t n ω
  have e2 : Yr X t n = Acc (2 ^ n) ∘ (fun ω i => xi X t n ω (Fin.rev i)) :=
    funext fun ω => Yr_eq X t n ω
  have hA : Measurable (Acc (2 ^ n)) := (continuous_Acc _).measurable
  have hm1 : Measurable (xi X t n) := measurable_pi_lambda _ (xi_measurable hX t n)
  have hm2 : Measurable (fun ω i => xi X t n ω (Fin.rev i)) :=
    measurable_pi_lambda _ (fun i => xi_measurable hX t n (Fin.rev i))
  rw [e1, e2, ← Measure.map_map hA hm1, ← Measure.map_map hA hm2, map_xi hX, map_xi_rev hX]

end grid

noncomputable def Phi (N : ℕ) (y : Fin (N + 1) → ℝ) : ℝ × ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty y,
    Finset.univ.sup' Finset.univ_nonempty y - y (Fin.last N))

noncomputable def Psi (N : ℕ) (y : Fin (N + 1) → ℝ) : ℝ × ℝ :=
  (y (Fin.last N) - Finset.univ.inf' Finset.univ_nonempty y,
    -Finset.univ.inf' Finset.univ_nonempty y)

lemma measurable_sup'_vec (N : ℕ) :
    Measurable (fun y : Fin (N + 1) → ℝ => Finset.univ.sup' Finset.univ_nonempty y) :=
  (Continuous.finset_sup'_apply (f := fun (k : Fin (N + 1)) (y : Fin (N + 1) → ℝ) => y k)
    Finset.univ_nonempty fun k _ => continuous_apply k).measurable

lemma measurable_inf'_vec (N : ℕ) :
    Measurable (fun y : Fin (N + 1) → ℝ => Finset.univ.inf' Finset.univ_nonempty y) :=
  (Continuous.finset_inf'_apply (f := fun (k : Fin (N + 1)) (y : Fin (N + 1) → ℝ) => y k)
    Finset.univ_nonempty fun k _ => continuous_apply k).measurable

lemma measurable_Phi (N : ℕ) : Measurable (Phi N) :=
  (measurable_sup'_vec N).prodMk ((measurable_sup'_vec N).sub (measurable_pi_apply _))

lemma measurable_Psi (N : ℕ) : Measurable (Psi N) :=
  ((measurable_pi_apply _).sub (measurable_inf'_vec N)).prodMk (measurable_inf'_vec N).neg

lemma sup'_rev (N : ℕ) (c : ℝ) (y : Fin (N + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k => c - y (Fin.rev k)) =
      c - Finset.univ.inf' Finset.univ_nonempty y := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun k _ =>
      sub_le_sub_left (Finset.inf'_le _ (Finset.mem_univ _)) c
  · obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (N + 1))) y
    rw [hk0]
    have := Finset.le_sup' (fun k => c - y (Fin.rev k)) (Finset.mem_univ (Fin.rev k0))
    simp only [Fin.rev_rev] at this
    exact this

section main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

lemma Phi_Yr (hX0 : ∀ ω, X 0 ω = 0) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    Phi (2 ^ n) (Yr X t n ω) = Psi (2 ^ n) (Yv X t n ω) := by
  have hlast : Yr X t n ω (Fin.last (2 ^ n)) = X (gp t n (2 ^ n)) ω := by
    simp [Yr, gp_zero, hX0]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (Yr X t n ω) =
      X (gp t n (2 ^ n)) ω - Finset.univ.inf' Finset.univ_nonempty (Yv X t n ω) :=
    sup'_rev (2 ^ n) _ (Yv X t n ω)
  simp only [Phi, Psi, hlast, hsup]
  have : Yv X t n ω (Fin.last (2 ^ n)) = X (gp t n (2 ^ n)) ω := rfl
  rw [this]
  ext <;> simp

lemma grid_law (hX : Shared.IsSNLevy P X) (t : ℝ≥0) (n : ℕ) :
    P.map (fun ω => Phi (2 ^ n) (Yv X t n ω)) = P.map (fun ω => Psi (2 ^ n) (Yv X t n ω)) := by
  have hYv : Measurable (Yv X t n) := measurable_pi_lambda _ fun k => hX.measurable _
  have hYr : Measurable (Yr X t n) :=
    measurable_pi_lambda _ fun k => (hX.measurable _).sub (hX.measurable _)
  have e : (fun ω => Psi (2 ^ n) (Yv X t n ω)) = fun ω => Phi (2 ^ n) (Yr X t n ω) :=
    funext fun ω => (Phi_Yr hX.start_zero t n ω).symm
  rw [e]
  have h1 := Measure.map_map (μ := P) (measurable_Phi (2 ^ n)) hYv
  have h2 := Measure.map_map (μ := P) (measurable_Phi (2 ^ n)) hYr
  rw [map_Yv_eq_Yr hX] at h1
  exact h1.symm.trans h2

theorem duality (hX : Shared.IsSNLevy P X) (t : ℝ≥0) :
    P.map (fun ω => (sSup ((fun u => X u ω) '' Icc 0 t),
        sSup ((fun u => X u ω) '' Icc 0 t) - X t ω)) =
      P.map (fun ω => (X t ω - sInf ((fun u => X u ω) '' Icc 0 t),
        -sInf ((fun u => X u ω) '' Icc 0 t))) := by
  set F : Ω → ℝ × ℝ := fun ω => (sSup ((fun u => X u ω) '' Icc 0 t),
        sSup ((fun u => X u ω) '' Icc 0 t) - X t ω) with hFdef
  set G : Ω → ℝ × ℝ := fun ω => (X t ω - sInf ((fun u => X u ω) '' Icc 0 t),
        -sInf ((fun u => X u ω) '' Icc 0 t)) with hGdef
  have hYv : ∀ n, Measurable (Yv X t n) := fun n => measurable_pi_lambda _ fun k => hX.measurable _
  have hFn_m : ∀ n, Measurable (fun ω => Phi (2 ^ n) (Yv X t n ω)) :=
    fun n => (measurable_Phi _).comp (hYv n)
  have hGn_m : ∀ n, Measurable (fun ω => Psi (2 ^ n) (Yv X t n ω)) :=
    fun n => (measurable_Psi _).comp (hYv n)
  have hlast : ∀ n ω, Yv X t n ω (Fin.last (2 ^ n)) = X t ω := by
    intro n ω
    show X (gp t n (2 ^ n)) ω = X t ω
    rw [gp_last]
  have hbdd : ∀ ω, ∃ B, ∀ u ∈ Icc (0 : ℝ≥0) t, |X u ω| ≤ B := fun ω =>
    Avram2004.Canadized.PathCR.cadlag_bdd (fun r => X r ω) (hX.right_continuous ω) (hX.left_limits ω) isCompact_Icc
  have hFn : ∀ ω, Tendsto (fun n => Phi (2 ^ n) (Yv X t n ω)) atTop (𝓝 (F ω)) := by
    intro ω
    obtain ⟨B, hB⟩ := hbdd ω
    have hba : BddAbove ((fun u => X u ω) '' Icc 0 t) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (le_abs_self _).trans (hB u hu)
    have h1 := tendsto_gmax (fun r => X r ω) (hX.right_continuous ω) t hba
    have e : (fun n => Phi (2 ^ n) (Yv X t n ω)) = fun n =>
        (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (2 ^ n + 1) => X (gp t n k) ω),
          Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (2 ^ n + 1) => X (gp t n k) ω)
            - X t ω) := by
      funext n
      simp only [Phi, hlast]
      rfl
    rw [e]
    exact h1.prodMk_nhds (h1.sub_const _)
  have hGn : ∀ ω, Tendsto (fun n => Psi (2 ^ n) (Yv X t n ω)) atTop (𝓝 (G ω)) := by
    intro ω
    obtain ⟨B, hB⟩ := hbdd ω
    have hbb : BddBelow ((fun u => X u ω) '' Icc 0 t) := by
      refine ⟨-B, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (neg_le_of_abs_le (hB u hu))
    have h1 := tendsto_gmin (fun r => X r ω) (hX.right_continuous ω) t hbb
    have e : (fun n => Psi (2 ^ n) (Yv X t n ω)) = fun n =>
        (X t ω - Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (2 ^ n + 1) => X (gp t n k) ω),
          -Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (2 ^ n + 1) => X (gp t n k) ω)) := by
      funext n
      simp only [Psi, hlast]
      rfl
    rw [e]
    exact (h1.const_sub _).prodMk_nhds h1.neg
  have hF : Measurable F := measurable_of_tendsto_metrizable hFn_m (tendsto_pi_nhds.2 hFn)
  have hG : Measurable G := measurable_of_tendsto_metrizable hGn_m (tendsto_pi_nhds.2 hGn)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hF.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map hG.aemeasurable φ.continuous.aestronglyMeasurable]
  have h1 : Tendsto (fun n => ∫ ω, φ (Phi (2 ^ n) (Yv X t n ω)) ∂P) atTop
      (𝓝 (∫ ω, φ (F ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun n => (φ.continuous.measurable.comp (hFn_m n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => φ.norm_coe_le_norm _)
      (Eventually.of_forall fun ω => (φ.continuous.tendsto _).comp (hFn ω))
  have h2 : Tendsto (fun n => ∫ ω, φ (Psi (2 ^ n) (Yv X t n ω)) ∂P) atTop
      (𝓝 (∫ ω, φ (G ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun n => (φ.continuous.measurable.comp (hGn_m n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => φ.norm_coe_le_norm _)
      (Eventually.of_forall fun ω => (φ.continuous.tendsto _).comp (hGn ω))
  have heq : ∀ n, ∫ ω, φ (Phi (2 ^ n) (Yv X t n ω)) ∂P = ∫ ω, φ (Psi (2 ^ n) (Yv X t n ω)) ∂P := by
    intro n
    rw [← integral_map (hFn_m n).aemeasurable φ.continuous.aestronglyMeasurable,
      ← integral_map (hGn_m n).aemeasurable φ.continuous.aestronglyMeasurable, grid_law hX]
  exact tendsto_nhds_unique (h1.congr heq) h2

end main

theorem S_duality_pf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (t : ℝ≥0) :
    P.map (fun ω => (sSup ((fun u => X u ω) '' Icc 0 t),
        sSup ((fun u => X u ω) '' Icc 0 t) - X t ω)) =
      P.map (fun ω => (X t ω - sInf ((fun u => X u ω) '' Icc 0 t),
        -sInf ((fun u => X u ω) '' Icc 0 t))) :=
  duality hX t


end Avram2004.EX.DUAL

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (t : ℝ≥0) :
    P.map (fun ω => (sSup ((fun u => X u ω) '' Icc 0 t),
        sSup ((fun u => X u ω) '' Icc 0 t) - X t ω)) =
      P.map (fun ω => (X t ω - sInf ((fun u => X u ω) '' Icc 0 t),
        -sInf ((fun u => X u ω) '' Icc 0 t))) :=
  @Avram2004.EX.DUAL.S_duality_pf Ω _ P _ X hX t
