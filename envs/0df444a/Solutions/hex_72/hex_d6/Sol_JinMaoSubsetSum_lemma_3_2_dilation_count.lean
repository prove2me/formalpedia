-- Prove2me | solution 1 for JinMaoSubsetSum.lemma_3_2_dilation_count
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:48:46.930658+00:00
-- url     : https://prove2.me/submissions/09cdb65d-3586-4787-bd9d-83e836c46b96

import Mathlib
import Definitions.hex_00.hex_3b.Def_JinMaoSubsetSum_zonotope
import Definitions.hex_f6.hex_69.Def_JinMaoSubsetSum_qvol

set_option autoImplicit false

open scoped Pointwise

open JinMaoSubsetSum

namespace P2M_72d60394

open MeasureTheory

/-- A compact set meets a discrete subgroup in finitely many points. -/
lemma finite_inter {d : ℕ} (Γ : AddSubgroup (Fin d → ℝ)) [DiscreteTopology Γ]
    {C : Set (Fin d → ℝ)} (hC : IsCompact C) :
    (C ∩ (Γ : Set (Fin d → ℝ))).Finite :=
  Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hC.isBounded
    AddSubgroup.isClosed_of_discrete

/-- Volume packing: a `K'`-separated subset of `s • K'` has at most `(2s+1)^d` points. -/
lemma packing {d : ℕ} (K' : Set (Fin d → ℝ)) (hconv : Convex ℝ K')
    (hsymm : ∀ x ∈ K', -x ∈ K') (hcomp : IsCompact K') (hpos : volume K' ≠ 0) (s : ℝ)
    (hs : 0 ≤ s) (X : Finset (Fin d → ℝ)) (hX : ∀ x ∈ X, x ∈ s • K')
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x - y ∉ K') :
    (X.card : ℝ) ≤ (2 * s + 1) ^ d := by
  set H : Set (Fin d → ℝ) := (1 / 2 : ℝ) • K' with hH
  have hdisj : (X : Set (Fin d → ℝ)).PairwiseDisjoint (fun x => x +ᵥ H) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, hzy⟩
    apply hsep x hx y hy hxy
    have hxy' : x - y = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (-a) := by
      simp only [vadd_eq_add] at hzy
      rw [smul_neg, ← sub_eq_add_neg]
      calc x - y = x + (1 / 2 : ℝ) • a - y - (1 / 2 : ℝ) • a := by abel
        _ = y + (1 / 2 : ℝ) • b - y - (1 / 2 : ℝ) • a := by rw [← hzy]
        _ = (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • a := by abel
    rw [hxy']
    exact hconv hb (hsymm a ha) (by norm_num) (by norm_num) (by norm_num)
  have hsub : (⋃ x ∈ X, x +ᵥ H) ⊆ (s + 1 / 2 : ℝ) • K' := by
    rw [hconv.add_smul hs (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨h, hh, rfl⟩ := hz
    exact Set.add_mem_add (hX x hx) hh
  have hmeas : ∀ x ∈ X, MeasurableSet (x +ᵥ H) := fun x _ =>
    (hcomp.smul (1 / 2 : ℝ)).measurableSet.const_vadd x
  have h1 : volume (⋃ x ∈ X, x +ᵥ H) = ∑ x ∈ X, volume (x +ᵥ H) :=
    measure_biUnion_finset hdisj hmeas
  have hvolH : ∀ x : Fin d → ℝ, volume (x +ᵥ H) = ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume K' := by
    intro x
    rw [measure_vadd, hH, Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ d)]
  have hvolS : volume ((s + 1 / 2 : ℝ) • K') =
      ENNReal.ofReal ((s + 1 / 2) ^ d) * volume K' := by
    rw [Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s + 1 / 2) ^ d)]
  have hfin : volume K' ≠ ⊤ := hcomp.measure_lt_top.ne
  have key : (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume K' ≤
      ENNReal.ofReal ((s + 1 / 2) ^ d) * volume K' := by
    calc (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume K'
        = ∑ x ∈ X, volume (x +ᵥ H) := by
          simp only [hvolH, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = volume (⋃ x ∈ X, x +ᵥ H) := h1.symm
      _ ≤ volume ((s + 1 / 2 : ℝ) • K') := measure_mono hsub
      _ = _ := hvolS
  have key2 := (ENNReal.mul_le_mul_iff_left hpos hfin).1 key
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key2
  have e1 : (2 * s + 1) ^ d = 2 ^ d * (s + 1 / 2) ^ d := by
    rw [← mul_pow]; ring_nf
  have e2 : (X.card : ℝ) = 2 ^ d * ((X.card : ℝ) * (1 / 2 : ℝ) ^ d) := by
    rw [one_div, inv_pow]; field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key2 (by positivity)

end P2M_72d60394

open P2M_72d60394 MeasureTheory in
theorem solution {d : ℕ} (Λ Γ : AddSubgroup (Fin d → ℝ))
    [DiscreteTopology Λ] [DiscreteTopology Γ] (K : Set (Fin d → ℝ)) (hKs : IsOriginSymm K)
    (hKc : IsCompact K) (hKv : Convex ℝ K) (s : ℝ) (hs : 1 ≤ s) :
    ((qcount Λ ((s • K) ∩ (Γ : Set (Fin d → ℝ))) : ℝ) ≤
        (2 * s + 1) ^ d * (qcount Λ (K ∩ (Γ : Set (Fin d → ℝ))) : ℝ)) ∧
      ((((s • K) ∩ (Γ : Set (Fin d → ℝ))).ncard : ℝ) ≤
        (2 * s + 1) ^ d * ((K ∩ (Γ : Set (Fin d → ℝ))).ncard : ℝ)) := by
  classical
  rcases K.eq_empty_or_nonempty with hK | ⟨k0, hk0⟩
  · subst hK
    simp [qcount]
  have h0K : (0 : Fin d → ℝ) ∈ K := by
    have h := hKv hk0 (hKs k0 hk0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using h
  set S := (s • K) ∩ (Γ : Set (Fin d → ℝ)) with hS
  set A := K ∩ (Γ : Set (Fin d → ℝ)) with hA
  have hSfin : S.Finite := finite_inter Γ (hKc.smul s)
  have hAfin : A.Finite := finite_inter Γ hKc
  -- a maximal `K`-separated subset `X` of `S`
  obtain ⟨X, hXS, hXsep, hXcov⟩ : ∃ X : Finset (Fin d → ℝ), (∀ x ∈ X, x ∈ S) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x - y ∉ K) ∧ (∀ y ∈ S, ∃ x ∈ X, y - x ∈ K) := by
    let P := hSfin.toFinset.powerset.filter (fun X => ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x - y ∉ K)
    have hP : P.Nonempty := ⟨∅, by simp [P]⟩
    obtain ⟨X, hXP, hXmax⟩ := P.exists_max_image Finset.card hP
    simp only [P, Finset.mem_filter, Finset.mem_powerset] at hXP
    refine ⟨X, fun x hx => (hSfin.mem_toFinset).1 (hXP.1 hx), hXP.2, ?_⟩
    intro y hy
    by_contra hno
    push Not at hno
    have hyX : y ∉ X := by
      intro hyX
      exact hno y hyX (by simpa using h0K)
    have hins : insert y X ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset ((hSfin.mem_toFinset).2 hy) hXP.1, ?_⟩
      intro x hx x' hx' hne
      rw [Finset.mem_insert] at hx hx'
      rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
      · exact absurd rfl hne
      · exact hno x' hx'
      · intro hmem
        apply hno x hx
        have := hKs _ hmem
        simpa using this
      · exact hXP.2 x hx x' hx' hne
    have := hXmax _ hins
    rw [Finset.card_insert_of_notMem hyX] at this
    omega
  -- the packing bound `|X| ≤ (2s+1)^d`
  have hXbound : (X.card : ℝ) ≤ (2 * s + 1) ^ d := by
    let D : Finset (Fin d → ℝ) :=
      ((X ×ˢ X).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)
    have hDK : ∀ z ∈ D, z ∉ K := by
      intro z hz
      simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hz
      obtain ⟨⟨x, x'⟩, ⟨⟨hx, hx'⟩, hne⟩, rfl⟩ := hz
      exact hXsep x hx x' hx' hne
    obtain ⟨δ, hδ, hδsub⟩ := hKc.exists_cthickening_subset_open
      (isOpen_compl_iff.2 D.finite_toSet.isClosed) (fun k hk hkD => hDK k hkD hk)
    set K' := K + Metric.closedBall (0 : Fin d → ℝ) δ with hK'
    have hKK' : K ⊆ K' := fun k hk => by
      have := Set.add_mem_add hk (Metric.mem_closedBall_self (x := (0 : Fin d → ℝ)) hδ.le)
      rwa [add_zero] at this
    apply packing K' (hKv.add (convex_closedBall 0 δ)) _ (hKc.add (isCompact_closedBall 0 δ))
      _ s (by linarith) X
    · intro x hx
      exact Set.smul_set_mono hKK' (hXS x hx).1
    · intro x hx y hy hne hmem
      obtain ⟨k, hk, b, hb, hkb⟩ := hmem
      have hD : x - y ∈ D := by
        simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
        exact ⟨(x, y), ⟨⟨hx, hy⟩, hne⟩, rfl⟩
      have hcth : x - y ∈ Metric.cthickening δ K := by
        rw [← hkb]
        apply Metric.mem_cthickening_of_dist_le _ k _ _ hk
        rw [dist_eq_norm]
        simpa using hb
      exact hδsub hcth hD
    · rintro _ ⟨k, hk, b, hb, rfl⟩
      refine ⟨-k, hKs k hk, -b, ?_, (neg_add k b).symm⟩
      simpa using hb
    · intro h0
      have hball : Metric.closedBall k0 δ ⊆ K' := by
        intro z hz
        refine ⟨k0, hk0, z - k0, ?_, add_sub_cancel k0 z⟩
        simpa [dist_eq_norm] using hz
      exact (Metric.measure_closedBall_pos volume k0 hδ).ne'
        (MeasureTheory.measure_mono_null hball h0)
  -- covering
  have hcover : ∀ y ∈ S, ∃ x ∈ X, ∃ a ∈ A, y = x + a := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := hXcov y hy
    exact ⟨x, hx, y - x, ⟨hyx, Γ.sub_mem hy.2 (hXS x hx).2⟩, by abel⟩
  have hcardS : S.ncard ≤ X.card * A.ncard := by
    rw [Set.ncard_eq_toFinset_card S hSfin, Set.ncard_eq_toFinset_card A hAfin]
    have hsub : hSfin.toFinset ⊆ X.biUnion (fun x => hAfin.toFinset.image (x + ·)) := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      obtain ⟨x, hx, a, ha, rfl⟩ := hcover y hy
      rw [Finset.mem_biUnion]
      exact ⟨x, hx, Finset.mem_image.2 ⟨a, (hAfin.mem_toFinset).2 ha, rfl⟩⟩
    calc hSfin.toFinset.card ≤ (X.biUnion (fun x => hAfin.toFinset.image (x + ·))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ X, (hAfin.toFinset.image (x + ·)).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ X, hAfin.toFinset.card := Finset.sum_le_sum fun x _ => Finset.card_image_le
      _ = X.card * hAfin.toFinset.card := by rw [Finset.sum_const, smul_eq_mul]
  have hcardQ : qcount Λ S ≤ X.card * qcount Λ A := by
    let π : (Fin d → ℝ) → (Fin d → ℝ) ⧸ Λ := QuotientAddGroup.mk
    have hqS : qcount Λ S = (hSfin.toFinset.image π).card := by
      unfold qcount
      rw [← Set.ncard_coe_finset, Finset.coe_image, Set.Finite.coe_toFinset]
    have hqA : qcount Λ A = (hAfin.toFinset.image π).card := by
      unfold qcount
      rw [← Set.ncard_coe_finset, Finset.coe_image, Set.Finite.coe_toFinset]
    rw [hqS, hqA]
    have hsub : hSfin.toFinset.image π ⊆
        X.biUnion (fun x => (hAfin.toFinset.image π).image (π x + ·)) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [Set.Finite.mem_toFinset] at hy
      obtain ⟨x, hx, a, ha, rfl⟩ := hcover y hy
      rw [Finset.mem_biUnion]
      refine ⟨x, hx, Finset.mem_image.2 ⟨π a, Finset.mem_image.2
        ⟨a, (hAfin.mem_toFinset).2 ha, rfl⟩, ?_⟩⟩
      simp [π]
    calc (hSfin.toFinset.image π).card
        ≤ (X.biUnion (fun x => (hAfin.toFinset.image π).image (π x + ·))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ X, ((hAfin.toFinset.image π).image (π x + ·)).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ X, (hAfin.toFinset.image π).card :=
          Finset.sum_le_sum fun x _ => Finset.card_image_le
      _ = X.card * (hAfin.toFinset.image π).card := by rw [Finset.sum_const, smul_eq_mul]
  constructor
  · calc (qcount Λ S : ℝ) ≤ (X.card : ℝ) * (qcount Λ A : ℝ) := by exact_mod_cast hcardQ
      _ ≤ (2 * s + 1) ^ d * (qcount Λ A : ℝ) :=
          mul_le_mul_of_nonneg_right hXbound (Nat.cast_nonneg _)
  · calc (S.ncard : ℝ) ≤ (X.card : ℝ) * (A.ncard : ℝ) := by exact_mod_cast hcardS
      _ ≤ (2 * s + 1) ^ d * (A.ncard : ℝ) :=
          mul_le_mul_of_nonneg_right hXbound (Nat.cast_nonneg _)
