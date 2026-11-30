-- Prove2me | solution 1 for Gleason.IsFrameFunction.exists_forall_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:35:07.20109+00:00
-- url     : https://prove2.me/submissions/380e9049-beca-49af-8379-27ce457469c7

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot
public import Theorems.hex_87.hex_8c.Thm_Gleason_symmetrise_pole
public import Theorems.hex_80.hex_74.Thm_Gleason_symmetrise_le
public import Theorems.hex_27.hex_0b.Thm_Gleason_le_symmetrise
public import Theorems.hex_a4.hex_aa.Thm_Gleason_symmetrise_equator
public import Theorems.hex_2a.hex_8b.Thm_Gleason_motion_inner
public import Theorems.hex_20.hex_d4.Thm_Gleason_norm_motion
public import Theorems.hex_3a.hex_56.Thm_Gleason_motion_pole
public import Theorems.hex_ab.hex_43.Thm_Gleason_motion_meridian
public import Theorems.hex_c9.hex_31.Thm_Gleason_mem_of_clusterPt
public import Theorems.hex_d5.hex_10.Thm_Gleason_eq_of_clusterPt_of_tendsto
public import Theorems.hex_23.hex_54.Thm_Gleason_IsFrameFunction_descent_lt_add
public import Theorems.hex_7c.hex_17.Thm_Gleason_IsFrameFunction_eq_add_mul_latitude
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_82.hex_ce.Thm_Gleason_descent_step_ray
public import Theorems.hex_67.hex_89.Thm_Gleason_exists_sphereSup_sub_lt
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
public import Theorems.hex_ff.hex_25.Thm_Gleason_inner_pole_tangent
public import Theorems.hex_42.hex_c8.Thm_Gleason_latitude_lift
public import Theorems.hex_2f.hex_b2.Thm_Gleason_le_sphereSup
public import Theorems.hex_05.hex_17.Thm_Gleason_lift_tangent_mem
public import Theorems.hex_de.hex_91.Thm_Gleason_lift_tangent_mem_descent_iff
public import Theorems.hex_42.hex_78.Thm_Gleason_norm_tangent
public import Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {M m : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    ∃ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p := by
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = sphereSup f := ⟨_, rfl⟩
  have hM'le : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M' :=
    fun u hu => hM' ▸ le_sphereSup hM hu
  -- a maximising sequence and a convergent subsequence
  have hseq : ∀ n : ℕ, ∃ u : EuclideanSpace ℝ (Fin 3),
      ‖u‖ = 1 ∧ M' - 1 / ((n : ℝ) + 1) < f u := by
    intro n
    obtain ⟨u, hu, h⟩ := exists_sphereSup_sub_lt (f := f) (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, hM' ▸ h⟩
  choose v hv1 hv2 using hseq
  obtain ⟨p, hpS, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).tendsto_subseq (x := v)
      (fun n => mem_sphere_zero_iff_norm.mpr (hv1 n))
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hpS
  obtain ⟨u, hu⟩ : ∃ u : ℕ → EuclideanSpace ℝ (Fin 3), u = v ∘ φ := ⟨_, rfl⟩
  have hu1 : ∀ n, ‖u n‖ = 1 := fun n => by rw [hu]; exact hv1 (φ n)
  have hul : Tendsto u atTop (𝓝 p) := hu ▸ hlim
  have hfu : Tendsto (fun n => f (u n)) atTop (𝓝 M') := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => M' - 1 / ((φ n : ℝ) + 1)) (h := fun _ => M') ?_ tendsto_const_nhds ?_ ?_
    · have h1 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using h1.const_sub M'
    · intro n; rw [hu]; exact (hv2 (φ n)).le
    · intro n; exact hM'le _ (hu1 n)
  refine ⟨p, hp, fun w hw => ?_⟩
  suffices hfp : M' ≤ f p from (hM'le w hw).trans hfp
  by_contra hlt
  push Not at hlt
  -- eventually the sequence avoids the pole and lies in its open hemisphere
  have hev_ne : ∀ᶠ n in atTop, u n ≠ p :=
    (hfu.eventually_const_lt hlt).mono fun n hn hne => by rw [hne] at hn; exact lt_irrefl _ hn
  have hinner : Tendsto (fun n => ⟪p, u n⟫_ℝ) atTop (𝓝 ⟪p, p⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto p).comp hul
  rw [real_inner_self_eq_norm_sq, hp, one_pow] at hinner
  have hev_pos : ∀ᶠ n in atTop, 0 < ⟪p, u n⟫_ℝ := hinner.eventually_const_lt zero_lt_one
  -- Step 1: the frame at the pole and the moved frame functions
  obtain ⟨e₀, he₀, hpe₀⟩ := exists_unit_orthogonal p
  have he : Orthonormal ℝ ![p, e₀, cross p e₀] := orthonormal_cross hp he₀ hpe₀
  obtain ⟨g, hg⟩ : ∃ g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ,
      g = fun n x => f (motion p e₀ (cross p e₀) (u n) x) := ⟨_, rfl⟩
  have hgframe : ∀ n, IsFrameFunction ℝ (g n) W := fun n => by
    rw [hg]; exact hf.comp_inner (motion_inner p e₀ (cross p e₀) (u n))
  have hgle : ∀ n x, ‖x‖ = 1 → g n x ≤ M' := fun n x hx => by
    rw [hg]; exact hM'le _ (norm_motion _ _ _ _ hx)
  have hgge : ∀ n x, ‖x‖ = 1 → m ≤ g n x := fun n x hx => by
    rw [hg]; exact hm _ (norm_motion _ _ _ _ hx)
  -- Step 2: symmetrise
  have hsym : ∀ n, IsFrameFunction ℝ (Gleason.symmetrise p (g n)) (W + W) :=
    fun n => (hgframe n).symmetrise hp
  -- Step 3: a cluster point in the box `[2m, 2M']^{S²}`
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ({s : EuclideanSpace ℝ (Fin 3) // ‖s‖ = 1} → ℝ),
      H = fun n s => Gleason.symmetrise p (g n) s.1 := ⟨_, rfl⟩
  have hbox : ∀ n, H n ∈ Set.pi Set.univ
      (fun _ : {s : EuclideanSpace ℝ (Fin 3) // ‖s‖ = 1} => Set.Icc (2 * m) (2 * M')) := by
    intro n
    rw [Set.mem_univ_pi]
    intro s
    rw [hH]
    exact ⟨le_symmetrise hp (hgge n) s.2, symmetrise_le hp (hgle n) s.2⟩
  obtain ⟨h₀, hh₀box, hh₀⟩ :=
    (isCompact_univ_pi fun _ : {s : EuclideanSpace ℝ (Fin 3) // ‖s‖ = 1} =>
      isCompact_Icc (a := 2 * m) (b := 2 * M')).exists_clusterPt (f := map H atTop)
      (by rw [le_principal_iff, mem_map]; exact univ_mem' hbox)
  rw [Set.mem_univ_pi] at hh₀box
  have hcp : ∀ s : {s : EuclideanSpace ℝ (Fin 3) // ‖s‖ = 1},
      ClusterPt (h₀ s) (map (fun n => H n s) atTop) := fun s => by
    have := hh₀.map (continuous_apply s).continuousAt tendsto_map
    rwa [Filter.map_map] at this
  -- the cluster point, extended to a function on the space
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ,
      h = fun s => if hs : ‖s‖ = 1 then h₀ ⟨s, hs⟩ else 0 := ⟨_, rfl⟩
  have hhs : ∀ s (hs : ‖s‖ = 1), h s = h₀ ⟨s, hs⟩ := fun s hs => by rw [hh]; exact dif_pos hs
  have hhframe : IsFrameFunction ℝ h (W + W) := by
    intro b
    have hb : ∀ i, ‖b i‖ = 1 := b.orthonormal.norm_eq_one
    rw [Fin.sum_univ_three, hhs _ (hb 0), hhs _ (hb 1), hhs _ (hb 2)]
    refine mem_of_clusterPt (K := {x : {s : EuclideanSpace ℝ (Fin 3) // ‖s‖ = 1} → ℝ |
        x ⟨b 0, hb 0⟩ + x ⟨b 1, hb 1⟩ + x ⟨b 2, hb 2⟩ = W + W}) hh₀
      (isClosed_eq (by fun_prop) continuous_const) ?_
    rw [le_principal_iff, mem_map]
    refine univ_mem' fun n => ?_
    show H n ⟨b 0, hb 0⟩ + H n ⟨b 1, hb 1⟩ + H n ⟨b 2, hb 2⟩ = W + W
    have := (hsym n) b
    rw [Fin.sum_univ_three] at this
    rw [hH]
    exact this
  have hhle : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h s ≤ 2 * M' := fun s hs => by
    rw [hhs s hs]; exact (hh₀box ⟨s, hs⟩).2
  have hhge : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → 2 * m ≤ h s := fun s hs => by
    rw [hhs s hs]; exact (hh₀box ⟨s, hs⟩).1
  have hhp : h p = 2 * M' := by
    rw [hhs p hp]
    have hev : ∀ᶠ n in atTop, H n ⟨p, hp⟩ = 2 * f (u n) := by
      filter_upwards [hev_ne, hev_pos] with n hne hpos
      rw [hH]
      show Gleason.symmetrise p (g n) p = 2 * f (u n)
      rw [symmetrise_pole hp, hg]
      show 2 * f (motion p e₀ (cross p e₀) (u n) p) = 2 * f (u n)
      rw [motion_pole he (hu1 n) hpos hne]
    have ht : Tendsto (fun n => H n ⟨p, hp⟩) atTop (𝓝 (2 * M')) :=
      (hfu.const_mul 2).congr' (hev.mono fun n hn => hn.symm)
    exact eq_of_clusterPt_of_tendsto (hcp ⟨p, hp⟩) ht
  have hhE : ∀ e ∈ equator p, h e = h e₀ := by
    intro e he'
    rw [hhs e he'.1, hhs e₀ he₀]
    refine mem_of_clusterPt (K := {x : {s : EuclideanSpace ℝ (Fin 3) // ‖s‖ = 1} → ℝ |
        x ⟨e, he'.1⟩ = x ⟨e₀, he₀⟩}) hh₀ (isClosed_eq (continuous_apply _) (continuous_apply _)) ?_
    rw [le_principal_iff, mem_map]
    refine univ_mem' fun n => ?_
    show H n ⟨e, he'.1⟩ = H n ⟨e₀, he₀⟩
    rw [hH]
    exact symmetrise_equator (hgframe n) hp he' ⟨he₀, hpe₀⟩
  -- the simple-frame-function theorem for the cluster point
  have hkey := hhframe.eq_add_mul_latitude hp (fun w hw => (hhle w hw).trans_eq hhp.symm) hhE
  -- Step 4: the fixed point `c` on the meridian of `e₀`, close to the pole
  have hmM : m ≤ M' := (hm p hp).trans (hM'le p hp)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (M' - f p) / 8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * (M' - m) + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (ε / D) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr (div_pos hε0 (by linarith))
  have hr2 : r ^ 2 = ε / D := by rw [hr]; exact Real.sq_sqrt (div_pos hε0 (by linarith)).le
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin 3),
      c = lift p (tangent e₀ (cross p e₀) (r : ℂ)) := ⟨_, rfl⟩
  have hcN : c ∈ northern p ∧ c ≠ p := by rw [hc]; exact lift_tangent_mem he (r : ℂ) hrC
  have hlat : latitude p c = 1 / (1 + r ^ 2) := by
    rw [hc, latitude_lift hp (inner_pole_tangent he _), norm_tangent he, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
  have hhc : 2 * M' - ε < h c := by
    have h1 := hkey c hcN.1.1
    rw [hlat, hhp] at h1
    have hm' : 2 * m ≤ h e₀ := hhge e₀ he₀
    have h1r : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
    have h2 : h c = 2 * M' - (2 * M' - h e₀) * (r ^ 2 / (1 + r ^ 2)) := by
      rw [h1]; field_simp; ring
    rw [h2]
    have h3 : (2 * M' - h e₀) * (r ^ 2 / (1 + r ^ 2)) ≤ (D - 1) * r ^ 2 := by
      have hq : r ^ 2 / (1 + r ^ 2) ≤ r ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
      have : 2 * M' - h e₀ ≤ D - 1 := by rw [hD]; linarith
      exact mul_le_mul this hq (by positivity) (by rw [hD]; linarith)
    have h4 : (D - 1) * r ^ 2 < ε := by
      rw [hr2, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  -- frequently the moved frame function is close to the cluster point at `c`
  have hfreq : ∃ᶠ n in atTop, h₀ ⟨c, hcN.1.1⟩ - ε < H n ⟨c, hcN.1.1⟩ := by
    have := (clusterPt_iff_frequently.mp (hcp ⟨c, hcN.1.1⟩)) (Set.Ioi (h₀ ⟨c, hcN.1.1⟩ - ε))
      (Ioi_mem_nhds (by linarith))
    rwa [frequently_map] at this
  -- eventually the moved pole is higher than `c` on the same meridian
  have hev_r : ∀ᶠ n in atTop, meridianParam p (u n) < r := by
    have hsq : Tendsto (fun n => ⟪p, u n⟫_ℝ ^ 2) atTop (𝓝 ((1 : ℝ) ^ 2)) := hinner.pow 2
    rw [one_pow] at hsq
    have hlt1 : 1 / (1 + r ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg r]
    filter_upwards [hsq.eventually_const_lt hlt1, hev_pos] with n hn hpos
    rw [meridianParam, div_lt_iff₀ hpos, Real.sqrt_lt' (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  have hev_f : ∀ᶠ n in atTop, M' - ε < f (u n) := hfu.eventually_const_lt (by linarith)
  obtain ⟨n, hn1, hne, hpos, hnr, hnf⟩ :=
    (hfreq.and_eventually (hev_ne.and (hev_pos.and (hev_r.and hev_f)))).exists
  -- the two-step descent from the moved pole `cₙ` down to `c`
  obtain ⟨rn, hrn⟩ : ∃ rn : ℝ, rn = meridianParam p (u n) := ⟨_, rfl⟩
  have hrn0 : 0 < rn := by
    rw [hrn, meridianParam]
    refine div_pos (Real.sqrt_pos.mpr ?_) hpos
    have := inner_lt_one_of_ne hp ⟨hu1 n, hpos.le⟩ hne
    nlinarith
  have hrnC : (rn : ℂ) ≠ 0 := by exact_mod_cast hrn0.ne'
  obtain ⟨cn, hcn⟩ : ∃ cn : EuclideanSpace ℝ (Fin 3),
      cn = lift p (tangent e₀ (cross p e₀) (rn : ℂ)) := ⟨_, rfl⟩
  have hcnN : cn ∈ northern p ∧ cn ≠ p := by rw [hcn]; exact lift_tangent_mem he (rn : ℂ) hrnC
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = rn / r := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hrn0 hr0
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hr0, hrn]; exact hnr.le
  obtain ⟨hst1, hst2⟩ := descent_step_ray (r : ℂ) hρ0 hρ1
  have hρr : (ρ : ℂ) * (r : ℂ) = (rn : ℂ) := by
    rw [← Complex.ofReal_mul, hρ, div_mul_cancel₀ _ hr0.ne']
  obtain ⟨z', hz'⟩ : ∃ z' : ℂ,
      z' = (ρ : ℂ) * (r : ℂ) * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hz'0 : z' ≠ 0 := by
    rw [hz']
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hρ0.ne') hrC) ?_
    intro h0
    have := congrArg Complex.re h0
    simp at this
  rw [← hz'] at hst1 hst2
  obtain ⟨zp, hzp⟩ : ∃ zp : EuclideanSpace ℝ (Fin 3),
      zp = lift p (tangent e₀ (cross p e₀) z') := ⟨_, rfl⟩
  have hzpN : zp ∈ northern p ∧ zp ≠ p := by rw [hzp]; exact lift_tangent_mem he z' hz'0
  have hstep1 : zp ∈ descent p cn := by
    rw [hzp, hcn, ← hρr, lift_tangent_mem_descent_iff he
      (mul_ne_zero (by exact_mod_cast hρ0.ne') hrC)]
    exact hst1
  have hstep2 : c ∈ descent p zp := by
    rw [hc, hzp, lift_tangent_mem_descent_iff he hz'0]
    exact hst2
  -- the approximate basic lemma for the symmetrised moved frame function, twice
  have hsle : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 → Gleason.symmetrise p (g n) w ≤ 2 * M' :=
    fun w hw => symmetrise_le hp (hgle n) hw
  have hspole : 2 * M' - 3 * ε < Gleason.symmetrise p (g n) p := by
    rw [symmetrise_pole hp, hg]
    show 2 * M' - 3 * ε < 2 * f (motion p e₀ (cross p e₀) (u n) p)
    rw [motion_pole he (hu1 n) hpos hne]
    linarith
  have hsE : ∀ e ∈ equator p, Gleason.symmetrise p (g n) e = Gleason.symmetrise p (g n) e₀ :=
    fun e he' => symmetrise_equator (hgframe n) hp he' ⟨he₀, hpe₀⟩
  have hA := (hsym n).descent_lt_add hp hsle hspole hsE hzpN.1 hzpN.2 hstep2
  have hB := (hsym n).descent_lt_add hp hsle hspole hsE hcnN.1 hcnN.2 hstep1
  -- the value at the moved pole is at most `f p + M'`
  have hcn_le : Gleason.symmetrise p (g n) cn ≤ f p + M' := by
    rw [Gleason.symmetrise, hg]
    show f (motion p e₀ (cross p e₀) (u n) cn)
      + f (motion p e₀ (cross p e₀) (u n) (rot p cn)) ≤ f p + M'
    rw [hcn, hrn, motion_meridian he (hu1 n) hpos hne, ← hrn, ← hcn]
    have := hM'le _ (norm_motion p e₀ (cross p e₀) (u n) (norm_rot hp hcnN.1.1))
    linarith
  have hHc : H n ⟨c, hcN.1.1⟩ = Gleason.symmetrise p (g n) c := by rw [hH]
  rw [hHc, ← hhs c hcN.1.1] at hn1
  linarith
end Gleason.IsFrameFunction
