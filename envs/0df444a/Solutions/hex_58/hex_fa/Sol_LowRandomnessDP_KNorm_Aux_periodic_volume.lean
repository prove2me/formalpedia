-- Prove2me | solution 1 for LowRandomnessDP.KNorm.Aux.periodic_volume
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:03.783154+00:00
-- url     : https://prove2.me/submissions/e1e755e9-c0c3-487a-8d52-e2940db21911

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_TIL

def tau (d : ℕ) (L : ℝ) (z : Fin d → ℤ) : Vec d := L • (fun i => (z i : ℝ))

def cube (d : ℕ) (L : ℝ) : Set (Vec d) := {u | ∀ i, 0 ≤ u i ∧ u i < L}

theorem cube_meas (d : ℕ) (L : ℝ) : MeasurableSet (cube d L) := by
  have : cube d L = Set.pi Set.univ (fun _ => Set.Ico 0 L) := by
    ext u; simp [cube, Set.mem_pi]
  rw [this]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem floor_unique (L : ℝ) (hL : 0 < L) (x : ℝ) (z : ℤ)
    (h0 : 0 ≤ x - L * z) (h1 : x - L * z < L) : z = ⌊x / L⌋ := by
  symm
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hL]; linarith
  · rw [div_lt_iff₀ hL]; linarith

/-- the slab of points whose shift by -tau z lies in the cube -/
def slab (d : ℕ) (L : ℝ) (A : Set (Vec d)) (z : Fin d → ℤ) : Set (Vec d) :=
  (fun x => x + (-tau d L z)) ⁻¹' cube d L ∩ A

theorem slab_disj (d : ℕ) (L : ℝ) (hL : 0 < L) (A : Set (Vec d)) :
    Pairwise (Function.onFun Disjoint (slab d L A)) := by
  intro z z' hzz'
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  apply hzz'
  funext i
  have h1 := hx.1 i
  have h2 := hx'.1 i
  simp only [tau, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [floor_unique L hL (x i) (z i) (by linarith [h1.1]) (by linarith [h1.2]),
    floor_unique L hL (x i) (z' i) (by linarith [h2.1]) (by linarith [h2.2])]

theorem slab_union (d : ℕ) (L : ℝ) (hL : 0 < L) (A : Set (Vec d)) :
    (⋃ z, slab d L A z) = A := by
  ext x
  simp only [Set.mem_iUnion, slab, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨z, _, hx⟩; exact hx
  · intro hx
    refine ⟨fun i => ⌊x i / L⌋, ?_, hx⟩
    intro i
    simp only [tau, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have a1 := Int.floor_le (x i / L)
    have a2 := Int.lt_floor_add_one (x i / L)
    have b1 : L * (⌊x i / L⌋ : ℝ) ≤ x i := by
      have := mul_le_mul_of_nonneg_left a1 hL.le
      rwa [mul_div_cancel₀ _ hL.ne'] at this
    have b2 : x i < L * ((⌊x i / L⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left a2 hL
      rwa [mul_div_cancel₀ _ hL.ne'] at this
    constructor <;> nlinarith

/-- pieces of W -/
def piece (d : ℕ) (L : ℝ) (A : Set (Vec d)) (z : Fin d → ℤ) : Set (Vec d) :=
  cube d L ∩ (fun u => u + tau d L z) ⁻¹' A

theorem piece_vol (d : ℕ) (L : ℝ) (A : Set (Vec d)) (z : Fin d → ℤ) :
    volume (piece d L A z) = volume (slab d L A z) := by
  have : piece d L A z = (fun u => u + tau d L z) ⁻¹' slab d L A z := by
    ext u
    simp only [piece, slab, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; simpa using h1
    · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; simpa using h1
  rw [this, measure_preimage_add_right]

theorem W_eq (d : ℕ) (L : ℝ) (A : Set (Vec d)) :
    {u : Vec d | (∀ i, 0 ≤ u i ∧ u i < L) ∧
        ∃ z : Fin d → ℤ, u + L • (fun i => (z i : ℝ)) ∈ A} = ⋃ z, piece d L A z := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, piece, cube, Set.mem_inter_iff,
    Set.mem_preimage, tau]
  constructor
  · rintro ⟨h1, z, hz⟩; exact ⟨z, h1, hz⟩
  · rintro ⟨z, h1, hz⟩; exact ⟨h1, z, hz⟩

theorem slab_meas (d : ℕ) (L : ℝ) (A : Set (Vec d)) (hA : MeasurableSet A) (z : Fin d → ℤ) :
    MeasurableSet (slab d L A z) :=
  ((cube_meas d L).preimage (measurable_add_const _)).inter hA

theorem sum_slab (d : ℕ) (L : ℝ) (hL : 0 < L) (A : Set (Vec d)) (hA : MeasurableSet A) :
    ∑' z, volume (slab d L A z) = volume A := by
  rw [← measure_iUnion (slab_disj d L hL A) (slab_meas d L A hA), slab_union d L hL A]

end LRDP_TIL

open LRDP_TIL in
theorem solution (d : ℕ) (L : ℝ) (hL : 0 < L)
    (A : Set (Vec d)) (hA : MeasurableSet A) :
    volume {u : Vec d | (∀ i, 0 ≤ u i ∧ u i < L) ∧
        ∃ z : Fin d → ℤ, u + L • (fun i => (z i : ℝ)) ∈ A} ≤ volume A ∧
    ((∀ a ∈ A, ∀ z : Fin d → ℤ, a + L • (fun i => (z i : ℝ)) ∈ A → z = 0) →
      volume {u : Vec d | (∀ i, 0 ≤ u i ∧ u i < L) ∧
        ∃ z : Fin d → ℤ, u + L • (fun i => (z i : ℝ)) ∈ A} = volume A) := by
  rw [W_eq]
  constructor
  · calc volume (⋃ z, piece d L A z) ≤ ∑' z, volume (piece d L A z) := measure_iUnion_le _
      _ = ∑' z, volume (slab d L A z) := by simp_rw [piece_vol]
      _ = volume A := sum_slab d L hL A hA
  · intro hdisj
    have hmeas : ∀ z, MeasurableSet (piece d L A z) := fun z =>
      (cube_meas d L).inter (hA.preimage (measurable_add_const _))
    have hpd : Pairwise (Function.onFun Disjoint (piece d L A)) := by
      intro z z' hzz'
      rw [Function.onFun, Set.disjoint_left]
      intro u hu hu'
      apply hzz'
      have ha : u + tau d L z ∈ A := hu.2
      have ha' : u + tau d L z' ∈ A := hu'.2
      have key := hdisj _ ha (z' - z) (by
        convert ha' using 1
        funext i
        simp only [tau, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub]
        ring)
      funext i
      have := congrFun key i
      simp only [Pi.sub_apply, Pi.zero_apply] at this
      omega
    rw [measure_iUnion hpd hmeas]
    simp_rw [piece_vol]
    exact sum_slab d L hL A hA
