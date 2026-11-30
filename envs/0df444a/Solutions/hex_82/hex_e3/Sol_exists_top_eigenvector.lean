-- Prove2me | solution 1 for exists_top_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:45.321395+00:00
-- url     : https://prove2.me/submissions/0b97172a-6e54-4201-9d99-1818ceeb39a5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_6a.hex_60.Thm_IsHelmholtzOn_const_smul
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_9a.hex_fa.Thm_norm_apply_sq_le_of_psd

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]
theorem _root_.solution {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) {y₀ : H}
    (hy₀ : 0 < ⟪T y₀, y₀⟫_ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∃ x : H, ‖x‖ = 1 ∧ T x = M • x ∧ ∀ y, ⟪T y, y⟫_ℝ ≤ M * ‖y‖ ^ 2 := by
  have hscale : ∀ (c : ℝ) (k : H), ⟪T (c • k), c • k⟫_ℝ = c ^ 2 * ⟪T k, k⟫_ℝ := by
    intro c k
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hbd : ∀ y : H, ⟪T y, y⟫_ℝ ≤ ‖T‖ * ‖y‖ ^ 2 := fun y =>
    calc ⟪T y, y⟫_ℝ ≤ ‖T y‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖y‖ * ‖y‖ := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ * ‖y‖ ^ 2 := by ring
  set S := (fun y => ⟪T y, y⟫_ℝ) '' closedBall (0 : H) 1 with hSdef
  have hSne : S.Nonempty := ⟨_, 0, by simp, rfl⟩
  have hSbdd : BddAbove S := ⟨‖T‖, by
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa using hy
    calc ⟪T y, y⟫_ℝ ≤ ‖T‖ * ‖y‖ ^ 2 := hbd y
      _ ≤ ‖T‖ * 1 := by gcongr; nlinarith [norm_nonneg y]
      _ = ‖T‖ := mul_one _⟩
  set M := sSup S with hMdef
  have hle : ∀ z : H, ⟪T z, z⟫_ℝ ≤ M * ‖z‖ ^ 2 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hmem : ⟪T (‖z‖⁻¹ • z), ‖z‖⁻¹ • z⟫_ℝ ∈ S :=
      ⟨_, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hzn.ne'], rfl⟩
    have h1 := le_csSup hSbdd hmem
    rw [hscale, inv_pow, ← hMdef] at h1
    have := (inv_mul_le_iff₀ (by positivity : (0:ℝ) < ‖z‖ ^ 2)).1 h1
    linarith
  have hMpos : 0 < M := by
    have := hle y₀
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg ‖y₀‖]
  have hseq : ∀ n : ℕ, ∃ y ∈ closedBall (0 : H) 1, M - 1 / (n + 1) < ⟪T y, y⟫_ℝ := by
    intro n
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup hSne
      (show M - 1 / ((n : ℝ) + 1) < M by linarith [show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity])
    exact ⟨y, hy, h⟩
  choose y hy hyM using hseq
  set A : H →L[ℝ] H := M • 1 - T with hA
  have hAapp : ∀ x, A x = M • x - T x := fun x => rfl
  have hAre : ∀ x, ⟪A x, x⟫_ℝ = M * ‖x‖ ^ 2 - ⟪T x, x⟫_ℝ := by
    intro x
    rw [hAapp, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have hAs : ∀ x z, ⟪A x, z⟫_ℝ = ⟪x, A z⟫_ℝ := by
    intro x z
    rw [hAapp, hAapp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hs,
      RCLike.conj_to_real]
  have hAp : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ := fun x => by rw [hAre]; linarith [hle x]
  have hAy : ∀ n, ‖A (y n)‖ ^ 2 ≤ ‖A‖ * (1 / (n + 1)) := by
    intro n
    have hy1 : ‖y n‖ ≤ 1 := by simpa using hy n
    refine (norm_apply_sq_le_of_psd hAs hAp _).trans ?_
    gcongr
    rw [hAre]
    have : M * ‖y n‖ ^ 2 ≤ M := by
      have : ‖y n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y n)]
      nlinarith
    linarith [hyM n]
  have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hAy0 : Tendsto (fun n => A (y n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (‖A‖ * (1 / (n + 1)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => ‖A‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1n.const_mul ‖A‖
      have := (Real.continuous_sqrt.tendsto 0).comp h3
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm (fun n => ?_) h2
    exact Real.le_sqrt_of_sq_le (hAy n)
  obtain ⟨Sc, hSc, hCS⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (T : H →ₗ[ℝ] H)) hc 1
  have hGyS : ∀ n, T (y n) ∈ Sc := fun n => hCS ⟨y n, hy n, rfl⟩
  obtain ⟨z, -, ψ, hψ, hz⟩ := hSc.tendsto_subseq hGyS
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hid : ∀ n, y n = M⁻¹ • (A (y n) + T (y n)) := by
    intro n
    rw [hAapp, sub_add_cancel, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
  set x := M⁻¹ • z with hx
  have hyx : Tendsto (fun n => y (ψ n)) atTop (𝓝 x) := by
    have := ((hAy0.comp hψt).add hz).const_smul M⁻¹
    rw [zero_add] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    exact (hid _).symm
  have hAx : A x = 0 :=
    tendsto_nhds_unique ((A.continuous.tendsto x).comp hyx) (hAy0.comp hψt)
  have hTx : T x = M • x := by
    rw [hAapp, sub_eq_zero] at hAx; exact hAx.symm
  have hxM : M ≤ ⟪T x, x⟫_ℝ := by
    have hcont : Continuous fun w : H => ⟪T w, w⟫_ℝ := by fun_prop
    have hl : Tendsto (fun n => M - 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 M) := by
      have := (tendsto_const_nhds (x := M)).sub (h1n.comp hψt)
      rw [sub_zero] at this
      exact this
    refine le_of_tendsto_of_tendsto' hl ((hcont.tendsto x).comp hyx) (fun n => ?_)
    simp only [Function.comp_apply]
    exact (hyM (ψ n)).le
  have hx1 : ‖x‖ ≤ 1 := by
    have : x ∈ closedBall (0 : H) 1 :=
      isClosed_closedBall.mem_of_tendsto hyx (Eventually.of_forall fun n => hy (ψ n))
    simpa using this
  have hx1' : 1 ≤ ‖x‖ := by
    have := hxM.trans (hle x)
    have : 1 ≤ ‖x‖ ^ 2 := by
      by_contra h; push_neg at h; nlinarith
    nlinarith [norm_nonneg x]
  exact ⟨M, hMpos, x, le_antisymm hx1 hx1', hTx, hle⟩
