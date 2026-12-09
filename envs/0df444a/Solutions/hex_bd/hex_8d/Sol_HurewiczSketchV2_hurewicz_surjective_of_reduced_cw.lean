-- Prove2me | solution 1 for HurewiczSketchV2.hurewicz_surjective_of_reduced_cw
-- status  : ACCEPTED   (disprove)
-- author  : @mathandai2026
-- created : 2026-12-09T18:35:16.453466+00:00
-- url     : https://prove2.me/submissions/0ddf3233-2518-4960-ac16-1095f4be658d

import Mathlib
import Definitions.hex_dc.hex_98.Def_HurewiczSketchV2
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Definitions.hex_10.hex_aa.Def_SP4HomologyMap
import Theorems.hex_14.hex_69.Thm_Hatcher_Singular_sphere_homology
import Theorems.hex_91.hex_94.Thm_SP4Mission_sphere_simplyConnected

/-!
# `HurewiczSketchV2.hurewicz_surjective_of_reduced_cw` is false

The statement asks that *every* additive map `h : π_{n+2}(Y, y) → H_{n+2}(Y; ℤ)` be surjective.
For `n = 0`, `Y = S²` (with its CW structure `e⁰ ∪ e²`, simply connected, `H₁(S²) = 0`) and `h = 0`
this would force `H₂(S²; ℤ) = 0`. But `H₂(S²; ℤ) ≅ ℤ` (`Hatcher.Singular.sphere_homology`).

* `q : [-1, 1]² → S²`, `q v = F v / ‖F v‖` with `F v = ((1 - ‖v‖) v, 2‖v‖ - 1)` (sup norm), sends
  the boundary of the square to the north pole and the open square bijectively onto the rest.
* `q` is the characteristic map of the `2`-cell of a CW structure on `S²` (`cwS2`).
* `S²` is simply connected (`SP4Mission.sphere_simplyConnected`) and `H₁(S²; ℤ) = 0`, so `S²`
  satisfies the hypotheses of the target with `n = 0`.
-/

set_option autoImplicit false
set_option warn.classDefReducibility false

open Metric CategoryTheory

namespace S2Counterexample


variable {m : ℕ}

/-- `F v = ((1 - ‖v‖) v, 2‖v‖ - 1) ∈ ℝ^{m+1}` (sup norm on `ℝ^m`). -/
noncomputable def F (v : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) ((1 - ‖v‖) • v) (2 * ‖v‖ - 1))

@[simp] lemma F_castSucc (v : Fin m → ℝ) (i : Fin m) :
    F v (Fin.castSucc i) = (1 - ‖v‖) * v i := by
  simp [F]

@[simp] lemma F_last (v : Fin m → ℝ) : F v (Fin.last m) = 2 * ‖v‖ - 1 := by
  simp [F]

lemma continuous_F : Continuous (F (m := m)) := by
  unfold F
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact Continuous.finSnoc ((continuous_const.sub continuous_norm).smul continuous_id)
    ((continuous_const.mul continuous_norm).sub continuous_const)

lemma F_ne_zero (v : Fin m → ℝ) : F v ≠ 0 := by
  intro h0
  have hl : 2 * ‖v‖ - 1 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.last m)) h0
  have hv : v = 0 := by
    funext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.castSucc i)) h0
    have h1 : (1 - ‖v‖) ≠ 0 := by intro h; linarith
    simpa [h1] using this
  rw [hv, norm_zero] at hl
  norm_num at hl

/-- `q v = F v / ‖F v‖ ∈ Sᵐ`. -/
noncomputable def q (v : Fin m → ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨‖F v‖⁻¹ • F v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (F_ne_zero v))]⟩

lemma q_coe (v : Fin m → ℝ) :
    (q v : EuclideanSpace ℝ (Fin (m + 1))) = ‖F v‖⁻¹ • F v := rfl

lemma continuous_q : Continuous (q (m := m)) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_F.norm).inv₀ fun v => norm_ne_zero_iff.2 (F_ne_zero v)).smul continuous_F

/-- The north pole `(0, …, 0, 1)`. -/
noncomputable def north : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩

lemma q_eq_north_of_norm_eq_one {v : Fin m → ℝ} (hv : ‖v‖ = 1) : q v = north := by
  have hF : F v = EuclideanSpace.single (Fin.last m) 1 := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [hv]; norm_num
    | cast j => simp [hv, Fin.castSucc_ne_last]
  apply Subtype.ext
  rw [q_coe, hF]
  simp [north]

lemma q_ne_north_of_norm_lt_one {v : Fin m → ℝ} (hv : ‖v‖ < 1) : q v ≠ north := by
  intro h
  have hc := congrArg Subtype.val h
  rw [q_coe] at hc
  have hcpos : 0 < ‖F v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (F_ne_zero v))
  have hv0 : v = 0 := by
    funext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.castSucc i)) hc
    simp [north, Fin.castSucc_ne_last] at this
    rcases this with h1 | h1 | h1
    · exact absurd h1 (F_ne_zero v)
    · exfalso; linarith
    · simpa using h1
  have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.last m)) hc
  simp [north, hv0] at this
  have h0pos : 0 < ‖F (0 : Fin m → ℝ)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (F_ne_zero 0))
  linarith

lemma exists_pos_smul_of_q_eq {v v' : Fin m → ℝ} (h : q v = q v') :
    ∃ c : ℝ, 0 < c ∧ F v = c • F v' := by
  have hc := congrArg Subtype.val h
  rw [q_coe, q_coe] at hc
  have h1 : ‖F v‖ ≠ 0 := norm_ne_zero_iff.2 (F_ne_zero v)
  refine ⟨‖F v‖ / ‖F v'‖, div_pos (norm_pos_iff.2 (F_ne_zero v)) (norm_pos_iff.2 (F_ne_zero v')), ?_⟩
  calc F v = ‖F v‖ • (‖F v‖⁻¹ • F v) := by rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
    _ = ‖F v‖ • (‖F v'‖⁻¹ • F v') := by rw [hc]
    _ = (‖F v‖ / ‖F v'‖) • F v' := by rw [smul_smul, div_eq_mul_inv]

lemma injOn_q : Set.InjOn (q (m := m)) (ball 0 1) := by
  intro v hv v' hv' hq
  rw [mem_ball_zero_iff] at hv hv'
  obtain ⟨c, hc, hcF⟩ := exists_pos_smul_of_q_eq hq
  have hlast : 2 * ‖v‖ - 1 = c * (2 * ‖v'‖ - 1) := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.last m)) hcF
  have hvec : (1 - ‖v‖) • v = (c * (1 - ‖v'‖)) • v' := by
    funext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.castSucc i)) hcF
    simp only [F_castSucc, PiLp.smul_apply, smul_eq_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [this]
    ring
  have hnorm : (1 - ‖v‖) * ‖v‖ = c * (1 - ‖v'‖) * ‖v'‖ := by
    have := congrArg norm hvec
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (mul_nonneg hc.le (by linarith))] at this
  have hρ : ‖v‖ = ‖v'‖ := by
    have key : (‖v‖ - ‖v'‖) * ((1 - ‖v‖) * (1 - ‖v'‖) + ‖v‖ * ‖v'‖) = 0 := by
      linear_combination (1 - ‖v'‖) * ‖v'‖ * hlast - (2 * ‖v'‖ - 1) * hnorm
    have hpos : 0 < (1 - ‖v‖) * (1 - ‖v'‖) + ‖v‖ * ‖v'‖ := by
      have := mul_pos (sub_pos.2 hv) (sub_pos.2 hv')
      nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg v')]
    have := (mul_eq_zero.1 key).resolve_right hpos.ne'
    linarith
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · have hv0 : v = 0 := norm_eq_zero.1 h0.symm
    have hv0' : v' = 0 := norm_eq_zero.1 (by rw [← hρ]; exact h0.symm)
    rw [hv0, hv0']
  · have hc1 : c = 1 := by
      rw [← hρ] at hnorm
      have hne : (1 - ‖v‖) * ‖v‖ ≠ 0 := mul_ne_zero (sub_pos.2 hv).ne' h0.ne'
      have : (1 - ‖v‖) * ‖v‖ * (c - 1) = 0 := by linear_combination -hnorm
      have := (mul_eq_zero.1 this).resolve_left hne
      linarith
    rw [hc1, ← hρ, one_mul] at hvec
    exact smul_right_injective (Fin m → ℝ) (sub_pos.2 hv).ne' hvec

/-- Every point of `Sᵐ` is `q v` for some `‖v‖ ≤ 1`, with `‖v‖ < 1` unless it is the north pole. -/
lemma exists_q_eq (hm : 0 < m) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ v : Fin m → ℝ, ‖v‖ ≤ 1 ∧ q v = z ∧ (z ≠ north → ‖v‖ < 1) := by
  obtain ⟨z, hz⟩ := z
  have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hsum : ∑ i : Fin m, z (Fin.castSucc i) ^ 2 + z (Fin.last m) ^ 2 = 1 := by
    have h2 := hz'
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  by_cases hu0 : ∀ i : Fin m, z (Fin.castSucc i) = 0
  · have ha2 : z (Fin.last m) ^ 2 = 1 := by simpa [hu0] using hsum
    rcases mul_eq_zero.1 (show (z (Fin.last m) - 1) * (z (Fin.last m) + 1) = 0 by
      linear_combination ha2) with h1 | h1
    · -- the north pole
      have hzn : (⟨z, hz⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) = north := by
        apply Subtype.ext
        ext i
        induction i using Fin.lastCases with
        | last => simp [north]; linarith
        | cast j => simp [north, Fin.castSucc_ne_last, hu0 j]
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have h1n : ‖(fun _ : Fin m => (1 : ℝ))‖ = 1 := by rw [pi_norm_const, norm_one]
      exact ⟨fun _ => 1, h1n.le, by rw [hzn]; exact q_eq_north_of_norm_eq_one h1n,
        fun hne => absurd hzn hne⟩
    · -- the south pole
      have hF0 : F (0 : Fin m → ℝ) = z := by
        ext i
        induction i using Fin.lastCases with
        | last => simp; linarith
        | cast j => simp [hu0 j]
      refine ⟨0, by simp, ?_, fun _ => by simp⟩
      apply Subtype.ext
      rw [q_coe, hF0, hz', inv_one, one_smul]
  · -- the generic case: solve for `‖v‖ = r` with the intermediate value theorem
    set u : Fin m → ℝ := fun i => z (Fin.castSucc i) with hu
    have hσpos : 0 < ‖u‖ := norm_pos_iff.2 fun h => hu0 fun i => congrFun h i
    set σ := ‖u‖ with hσ
    set a := z (Fin.last m) with ha
    let φ : ℝ → ℝ := fun r => (2 * r - 1) * σ - a * (r * (1 - r))
    have hφc : Continuous φ := by fun_prop
    obtain ⟨r, ⟨hr0, hr1⟩, hφr⟩ : ∃ r ∈ Set.Icc (0 : ℝ) 1, φ r = 0 :=
      intermediate_value_Icc zero_le_one hφc.continuousOn
        ⟨by simp only [φ]; ring_nf; linarith, by simp only [φ]; ring_nf; linarith⟩
    simp only [φ] at hφr
    have hr0' : 0 < r := lt_of_le_of_ne hr0 (by rintro rfl; ring_nf at hφr; linarith)
    have hr1' : r < 1 := lt_of_le_of_ne hr1 (by rintro rfl; ring_nf at hφr; linarith)
    have hvn : ‖(r / σ) • u‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hσpos.le), div_mul_cancel₀ _ hσpos.ne']
    refine ⟨(r / σ) • u, hvn.le.trans hr1, ?_, fun _ => by rw [hvn]; exact hr1'⟩
    have hκ : 0 < r * (1 - r) / σ := div_pos (mul_pos hr0' (sub_pos.2 hr1')) hσpos
    have hFv : F ((r / σ) • u) = (r * (1 - r) / σ) • z := by
      ext i
      induction i using Fin.lastCases with
      | last =>
        simp only [F_last, hvn, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hσpos.ne']
        linear_combination hφr
      | cast j =>
        rw [F_castSucc, hvn]
        simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, hu]
        ring
    apply Subtype.ext
    rw [q_coe, hFv, norm_smul, hz', Real.norm_of_nonneg hκ.le, mul_one, smul_smul,
      inv_mul_cancel₀ hκ.ne', one_smul]


/-! ### A CW structure on `S²` with one `0`-cell and one `2`-cell -/

/-- The inverse of a map that is continuous on a compact set `K` and injective on `U ⊆ K`, whose
values on `K \ U` avoid `f '' U`, is continuous on `f '' U`. -/
lemma continuousOn_invFunOn_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {f : X → Y} {K U : Set X} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hUK : U ⊆ K) (hinj : Set.InjOn f U)
    (hdisj : ∀ x ∈ K, x ∉ U → ∀ u ∈ U, f x ≠ f u) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨x₀, hx₀, rfl⟩
  have hgx₀ : Function.invFunOn f U (f x₀) = x₀ := hinj.leftInvOn_invFunOn hx₀
  rw [ContinuousWithinAt, hgx₀, (nhds_basis_opens x₀).tendsto_right_iff]
  rintro N ⟨hx₀N, hN⟩
  have hfC : IsClosed (f '' (K \ N)) :=
    ((hK.diff hN).image_of_continuousOn (hf.mono Set.diff_subset)).isClosed
  have hnot : f x₀ ∉ f '' (K \ N) := by
    rintro ⟨c, ⟨hcK, hcN⟩, hc⟩
    by_cases hcU : c ∈ U
    · exact hcN (by rw [hinj hcU hx₀ hc]; exact hx₀N)
    · exact hdisj c hcK hcU x₀ hx₀ hc
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hfC.isOpen_compl.mem_nhds hnot),
    self_mem_nhdsWithin] with y hy hyU
  by_contra hgN
  exact hy ⟨_, ⟨hUK (Function.invFunOn_mem hyU), hgN⟩, Function.invFunOn_eq hyU⟩

/-- The unit sphere `S² ⊆ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

lemma image_q_closedBall : q '' closedBall (0 : Fin 2 → ℝ) 1 = (Set.univ : Set S2) := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨v, hv1, hvz, -⟩ := exists_q_eq (by norm_num) z
  exact ⟨v, mem_closedBall_zero_iff.2 hv1, hvz⟩

/-- Cells of `S²`: one in dimension `0` and one in dimension `2`. -/
def cell : ℕ → Type
  | 0 => Unit
  | 1 => Empty
  | 2 => Unit
  | _ + 3 => Empty

/-- The `0`-cell: the north pole. -/
noncomputable def map0 : PartialEquiv (Fin 0 → ℝ) S2 :=
  Set.InjOn.toPartialEquiv (fun _ => north) (ball 0 1) fun x _ y _ _ => Subsingleton.elim x y

/-- The `2`-cell: `q` on the square `[-1, 1]²`. -/
noncomputable def map2 : PartialEquiv (Fin 2 → ℝ) S2 :=
  Set.InjOn.toPartialEquiv q (ball 0 1) injOn_q

/-- The characteristic maps. -/
noncomputable def cellMap : (n : ℕ) → cell n → PartialEquiv (Fin n → ℝ) S2
  | 0, _ => map0
  | 1, i => Empty.elim i
  | 2, _ => map2
  | _ + 3, i => Empty.elim i

lemma cell_finite (n : ℕ) : Finite (cell n) := by
  match n with
  | 0 => exact inferInstanceAs (Finite Unit)
  | 1 => exact inferInstanceAs (Finite Empty)
  | 2 => exact inferInstanceAs (Finite Unit)
  | _ + 3 => exact inferInstanceAs (Finite Empty)

lemma cellMap_source (n : ℕ) (i : cell n) : (cellMap n i).source = ball 0 1 := by
  match n, i with
  | 0, _ => rfl
  | 1, i => exact Empty.elim i
  | 2, _ => rfl
  | _ + 3, i => exact Empty.elim i

lemma cellMap_continuousOn (n : ℕ) (i : cell n) :
    ContinuousOn (cellMap n i) (closedBall 0 1) := by
  match n, i with
  | 0, _ => exact continuousOn_const
  | 1, i => exact Empty.elim i
  | 2, _ => exact continuous_q.continuousOn
  | _ + 3, i => exact Empty.elim i

lemma cellMap_continuousOn_symm (n : ℕ) (i : cell n) :
    ContinuousOn (cellMap n i).symm (cellMap n i).target := by
  match n, i with
  | 0, _ => exact (continuous_of_const fun _ _ => Subsingleton.elim _ _).continuousOn
  | 1, i => exact Empty.elim i
  | 2, _ =>
    refine continuousOn_invFunOn_of_isCompact (isCompact_closedBall 0 1)
      continuous_q.continuousOn ball_subset_closedBall injOn_q ?_
    intro x hxK hxU u hu hxu
    have hx1 : ‖x‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 hxK) (not_lt.1 fun h => hxU (mem_ball_zero_iff.2 h))
    rw [q_eq_north_of_norm_eq_one hx1] at hxu
    exact q_ne_north_of_norm_lt_one (mem_ball_zero_iff.1 hu) hxu.symm
  | _ + 3, i => exact Empty.elim i

lemma disjoint_cell0_cell2 (j : cell 0) (j' : cell 2) :
    Disjoint (cellMap 0 j '' ball 0 1) (cellMap 2 j' '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v, -, rfl⟩ ⟨w, hw, hw'⟩
  exact q_ne_north_of_norm_lt_one (mem_ball_zero_iff.1 hw) hw'

lemma cellMap_pairwiseDisjoint :
    (Set.univ : Set (Σ n, cell n)).PairwiseDisjoint (fun ni => cellMap ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, i⟩ - ⟨n', i'⟩ - hne
  match n, i, n', i' with
  | 0, j, 0, j' => exact (hne (congrArg (Sigma.mk 0) (Subsingleton.elim (α := Unit) j j'))).elim
  | 2, j, 2, j' => exact (hne (congrArg (Sigma.mk 2) (Subsingleton.elim (α := Unit) j j'))).elim
  | 0, j, 2, j' => exact disjoint_cell0_cell2 j j'
  | 2, j, 0, j' => exact (disjoint_cell0_cell2 j' j).symm
  | 1, i, _, _ => exact Empty.elim i
  | _ + 3, i, _, _ => exact Empty.elim i
  | 0, _, 1, i => exact Empty.elim i
  | 2, _, 1, i => exact Empty.elim i
  | 0, _, _ + 3, i => exact Empty.elim i
  | 2, _, _ + 3, i => exact Empty.elim i

lemma cellMap_mapsTo (n : ℕ) (i : cell n) :
    Set.MapsTo (cellMap n i) (sphere 0 1)
      (⋃ (m < n) (j : cell m), cellMap m j '' closedBall 0 1) := by
  match n, i with
  | 0, _ =>
    intro v hv
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, mem_sphere_zero_iff_norm, norm_zero] at hv
    exact absurd hv zero_ne_one
  | 1, i => exact Empty.elim i
  | 2, _ =>
    intro v hv
    simp only [Set.mem_iUnion]
    refine ⟨0, by norm_num, (() : Unit), 0, by simp, ?_⟩
    exact (q_eq_north_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hv)).symm
  | _ + 3, i => exact Empty.elim i

lemma cellMap_closed (A : Set S2) (_ : A ⊆ Set.univ)
    (hA : ∀ n j, IsClosed (A ∩ cellMap n j '' closedBall 0 1)) : IsClosed A := by
  have h2 := hA 2 (() : Unit)
  have : cellMap 2 (() : Unit) '' closedBall 0 1 = Set.univ := image_q_closedBall
  rwa [this, Set.inter_univ] at h2

lemma cellMap_union :
    ⋃ (n : ℕ) (j : cell n), cellMap n j '' closedBall 0 1 = (Set.univ : Set S2) := by
  refine Set.eq_univ_of_forall fun z => ?_
  simp only [Set.mem_iUnion]
  obtain ⟨v, hv1, hvz, -⟩ := exists_q_eq (by norm_num) z
  exact ⟨2, (() : Unit), v, mem_closedBall_zero_iff.2 hv1, hvz⟩

/-- `S²` is a CW complex. -/
noncomputable def cwS2 : Topology.CWComplex (Set.univ : Set S2) :=
  Topology.CWComplex.mkFiniteType Set.univ cell cellMap cell_finite cellMap_source
    cellMap_continuousOn cellMap_continuousOn_symm cellMap_pairwiseDisjoint cellMap_mapsTo
    cellMap_closed cellMap_union

/-! ### The hypotheses of the target hold for `S²` -/

instance : SimplyConnectedSpace S2 := SP4Mission.sphere_simplyConnected 3 (by norm_num)

lemma subsingleton_pi_zero (y : S2) : Subsingleton (HomotopyGroup.Pi 0 S2 y) :=
  (HomotopyGroup.pi0EquivZerothHomotopy (X := S2) (x := y)).subsingleton

lemma subsingleton_pi_one (y : S2) : Subsingleton (HomotopyGroup.Pi 1 S2 y) :=
  (HomotopyGroup.pi1EquivFundamentalGroup (X := S2) (x := y)).subsingleton

lemma reducedCWModel : HurewiczSketchV2.ReducedCWModel (0 + 2) (TopCat.of S2) := by
  refine ⟨⟨cwS2⟩, fun k hk y => ?_⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact subsingleton_pi_zero y
  · exact subsingleton_pi_one y

lemma isZero_H_low (i : ℕ) (hi0 : 0 < i) (hi2 : i < 0 + 2) :
    Limits.IsZero (SP4Homology.H i (TopCat.of S2)) := by
  obtain rfl : i = 1 := by omega
  exact (Hatcher.Singular.sphere_homology ℤ 2).1 1 one_ne_zero (by norm_num)

/-! ### `H₂(S²; ℤ)` is not zero -/

/-- `H₂(S²; ℤ) ≅ ℤ` is not the zero module. -/
lemma not_isZero_H2 : ¬ Limits.IsZero (SP4Homology.H 2 S2) := by
  intro hZ
  obtain ⟨e⟩ : Nonempty (SP4Homology.H 2 S2 ≅ ModuleCat.of ℤ ℤ) :=
    (Hatcher.Singular.sphere_homology ℤ 2).2.1 (by norm_num)
  have h := congrArg (fun f => ModuleCat.Hom.hom f (1 : ℤ))
    ((hZ.of_iso e.symm).eq_of_src (𝟙 (ModuleCat.of ℤ ℤ)) 0)
  simp at h

end S2Counterexample

open S2Counterexample in
theorem solution : ¬ (∀ (n : ℕ) (Y : TopCat) (y : Y)
    (hY : HurewiczSketchV2.ReducedCWModel (n + 2) Y)
    (hH : ∀ i : ℕ, 0 < i → i < n + 2 → CategoryTheory.Limits.IsZero (SP4Homology.H i Y))
    (h : Additive (HomotopyGroup.Pi (n + 2) Y y) →+ SP4Homology.H (n + 2) Y),
    Function.Surjective h) := by
  intro H
  have hsurj := H 0 (TopCat.of S2) north reducedCWModel isZero_H_low 0
  apply not_isZero_H2
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨x', rfl⟩ := hsurj b
  rfl
