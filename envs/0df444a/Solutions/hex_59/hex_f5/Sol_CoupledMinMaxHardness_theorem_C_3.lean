-- Prove2me | solution 1 for CoupledMinMaxHardness.theorem_C_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:01:31.509049+00:00
-- url     : https://prove2.me/submissions/8f516532-74d4-465f-8607-8dbde204e431

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
import Definitions.hex_17.hex_34.Def_CoupledMinMaxHardness_GDA

set_option autoImplicit false


open scoped Matrix

namespace CoupledMinMaxHardness.MSC2

theorem nrm_sq {d : ℕ} (u : Fin d → ℝ) : nrm u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem nrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem continuous_nrm_sub {d : ℕ} (v : Fin d → ℝ) : Continuous fun q : Fin d → ℝ => nrm (v - q) := by
  unfold nrm
  simp only [Pi.sub_apply]
  fun_prop

/-- On a nonempty compact convex set, `proj` is a nearest point and satisfies the obtuse-angle
criterion. -/
theorem proj_spec {d : ℕ} (S : Set (Fin d → ℝ)) (hS : IsCompact S) (hc : Convex ℝ S)
    (hne : S.Nonempty) (v : Fin d → ℝ) :
    proj S v ∈ S ∧ ∀ q ∈ S, dot (v - proj S v) (q - proj S v) ≤ 0 := by
  classical
  have hex : ∃ p, IsProj S v p := by
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne (continuous_nrm_sub v).continuousOn
    exact ⟨p, hp, fun q hq => hmin hq⟩
  have hP : IsProj S v (proj S v) := by
    unfold proj; rw [dif_pos hex]; exact hex.choose_spec
  refine ⟨hP.1, fun q hq => ?_⟩
  set p := proj S v
  set a : Fin d → ℝ := v - p
  set b : Fin d → ℝ := q - p
  set D := dot a b
  set B := ∑ i, b i ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * t * D ≤ t ^ 2 * B := by
    intro t ht0 ht1
    have hmem : p + t • (q - p) ∈ S := by
      have := hc hP.1 hq (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      convert this using 1
      ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hle := hP.2 _ hmem
    have hsq : nrm (v - p) ^ 2 ≤ nrm (v - (p + t • (q - p))) ^ 2 :=
      pow_le_pow_left₀ (nrm_nonneg _) hle 2
    rw [nrm_sq, nrm_sq] at hsq
    have e : ∑ i, (v - (p + t • (q - p))) i ^ 2 = ∑ i, (v - p) i ^ 2 - 2 * t * D + t ^ 2 * B := by
      simp only [D, B, dot, a, b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  by_contra hD
  push Not at hD
  set t := min 1 (D / (B + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos hD (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htD : t ≤ D / (B + 1) := min_le_right _ _
  have h := key t ht0 ht1
  have h2 : 2 * D ≤ t * B := by nlinarith
  have h3 : t * B < D := by
    have : t * (B + 1) ≤ D := by rwa [le_div_iff₀ (by linarith)] at htD
    nlinarith
  linarith

/-! Pieces and constraint slices. -/

theorem foldl_max_le_iff {d : ℕ} (x y : Fin d → ℝ) (ν : ℝ) :
    ∀ (hs : List (BPiece d)) (a : ℝ),
      hs.foldl (fun acc h' => max acc (h'.eval x y)) a ≤ ν ↔ a ≤ ν ∧ ∀ h ∈ hs, h.eval x y ≤ ν
  | [], a => by simp
  | h :: hs, a => by
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [foldl_max_le_iff x y ν hs, max_le_iff]
    tauto

theorem gval_le_iff {d : ℕ} (g : List (BPiece d)) (hg : g ≠ []) (x y : Fin d → ℝ) (ν : ℝ) :
    gval g x y ≤ ν ↔ ∀ h ∈ g, h.eval x y ≤ ν := by
  cases g with
  | nil => exact absurd rfl hg
  | cons h hs =>
    simp only [gval, List.mem_cons, forall_eq_or_imp]
    exact foldl_max_le_iff x y ν hs _

theorem continuous_eval {d : ℕ} (h : BPiece d) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => h.eval p.1 p.2 := by
  unfold BPiece.eval dot
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem continuous_foldl {d : ℕ} :
    ∀ (hs : List (BPiece d)) (a : (Fin d → ℝ) × (Fin d → ℝ) → ℝ), Continuous a →
      Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        hs.foldl (fun acc h' => max acc (h'.eval p.1 p.2)) (a p)
  | [], a, ha => by simpa using ha
  | h :: hs, a, ha => by
    simp only [List.foldl_cons]
    exact continuous_foldl hs (fun p => max (a p) (h.eval p.1 p.2))
      (ha.max (continuous_eval h))

theorem continuous_gval {d : ℕ} (g : List (BPiece d)) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => gval g p.1 p.2 := by
  cases g with
  | nil => simp only [gval]; exact continuous_const
  | cons h hs =>
    simp only [gval]
    exact continuous_foldl hs (fun p => h.eval p.1 p.2) (continuous_eval h)

theorem eval_comb_x {d : ℕ} (h : BPiece d) (x1 x2 y : Fin d → ℝ) (a b : ℝ) (hab : a + b = 1) :
    h.eval (a • x1 + b • x2) y = a * h.eval x1 y + b * h.eval x2 y := by
  unfold BPiece.eval dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ i, (a * x1 i + b * x2 i) * (h.B *ᵥ y) i =
      a * ∑ i, x1 i * (h.B *ᵥ y) i + b * ∑ i, x2 i * (h.B *ᵥ y) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, h.b1 i * (a * x1 i + b * x2 i) =
      a * ∑ i, h.b1 i * x1 i + b * ∑ i, h.b1 i * x2 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  have : b = 1 - a := by linarith
  subst this
  ring

theorem eval_comb_y {d : ℕ} (h : BPiece d) (x y1 y2 : Fin d → ℝ) (a b : ℝ) (hab : a + b = 1) :
    h.eval x (a • y1 + b • y2) = a * h.eval x y1 + b * h.eval x y2 := by
  unfold BPiece.eval dot
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ i, x i * (a * (h.B *ᵥ y1) i + b * (h.B *ᵥ y2) i) =
      a * ∑ i, x i * (h.B *ᵥ y1) i + b * ∑ i, x i * (h.B *ᵥ y2) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, h.b2 i * (a * y1 i + b * y2 i) =
      a * ∑ i, h.b2 i * y1 i + b * ∑ i, h.b2 i * y2 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  have : b = 1 - a := by linarith
  subst this
  ring

theorem gval_comb_x {d : ℕ} (g : List (BPiece d)) (x1 x2 y : Fin d → ℝ) (a b ν : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h1 : gval g x1 y ≤ ν) (h2 : gval g x2 y ≤ ν) :
    gval g (a • x1 + b • x2) y ≤ ν := by
  rcases eq_or_ne g [] with rfl | hg
  · simpa [gval] using h1
  rw [gval_le_iff g hg] at h1 h2 ⊢
  intro h hh
  rw [eval_comb_x h x1 x2 y a b hab]
  have e1 := mul_le_mul_of_nonneg_left (h1 h hh) ha
  have e2 := mul_le_mul_of_nonneg_left (h2 h hh) hb
  have e3 : a * ν + b * ν = ν := by rw [← add_mul, hab, one_mul]
  linarith

theorem gval_comb_y {d : ℕ} (g : List (BPiece d)) (x y1 y2 : Fin d → ℝ) (a b ν : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h1 : gval g x y1 ≤ ν) (h2 : gval g x y2 ≤ ν) :
    gval g x (a • y1 + b • y2) ≤ ν := by
  rcases eq_or_ne g [] with rfl | hg
  · simpa [gval] using h1
  rw [gval_le_iff g hg] at h1 h2 ⊢
  intro h hh
  rw [eval_comb_y h x y1 y2 a b hab]
  have e1 := mul_le_mul_of_nonneg_left (h1 h hh) ha
  have e2 := mul_le_mul_of_nonneg_left (h2 h hh) hb
  have e3 : a * ν + b * ν = ν := by rw [← add_mul, hab, one_mul]
  linarith

theorem isCompact_cube (d : ℕ) : IsCompact (cube d) := isCompact_Icc

theorem convex_cube (d : ℕ) : Convex ℝ (cube d) := convex_Icc 0 1

theorem K1_compact {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (y : Fin d → ℝ) :
    IsCompact (K1 g ν y) := by
  have hcl : IsClosed {x : Fin d → ℝ | gval g x y ≤ ν} :=
    isClosed_le ((continuous_gval g).comp (Continuous.prodMk continuous_id continuous_const))
      continuous_const
  exact (isCompact_cube d).inter_right hcl

theorem K2_compact {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (x : Fin d → ℝ) :
    IsCompact (K2 g ν x) := by
  have hcl : IsClosed {y : Fin d → ℝ | gval g x y ≤ ν} :=
    isClosed_le ((continuous_gval g).comp (Continuous.prodMk continuous_const continuous_id))
      continuous_const
  exact (isCompact_cube d).inter_right hcl

theorem K1_convex {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (y : Fin d → ℝ) :
    Convex ℝ (K1 g ν y) := by
  intro x1 h1 x2 h2 a b ha hb hab
  exact ⟨convex_cube d h1.1 h2.1 ha hb hab, gval_comb_x g x1 x2 y a b ν ha hb hab h1.2 h2.2⟩

theorem K2_convex {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (x : Fin d → ℝ) :
    Convex ℝ (K2 g ν x) := by
  intro y1 h1 y2 h2 a b ha hb hab
  exact ⟨convex_cube d h1.1 h2.1 ha hb hab, gval_comb_y g x y1 y2 a b ν ha hb hab h1.2 h2.2⟩

/-- Core of Lemma C.2: if `z ∈ S` and `gᵀ(z′ − z) ≥ −β` on `S`, then `∥z − Π_S(z − g)∥² ≤ β`. -/
theorem proj_residual {d : ℕ} (S : Set (Fin d → ℝ)) (hS : IsCompact S) (hc : Convex ℝ S)
    (z g : Fin d → ℝ) (hz : z ∈ S) (β : ℝ) (hβ : ∀ z' ∈ S, dot g (z' - z) ≥ -β) :
    nrm (z - proj S (z - g)) ^ 2 ≤ β := by
  obtain ⟨hp, hvi⟩ := proj_spec S hS hc ⟨z, hz⟩ (z - g)
  set p := proj S (z - g)
  have h1 := hvi z hz
  have h2 := hβ p hp
  rw [nrm_sq]
  have e : ∑ i, (z - p) i ^ 2 = dot (z - g - p) (z - p) - dot g (p - z) := by
    simp only [dot, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end CoupledMinMaxHardness.MSC2


open scoped Matrix

open CoupledMinMaxHardness CoupledMinMaxHardness.MSC2 in
theorem solution {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g : List (BPiece d)) (hg : ConstraintOK g) (hJC : IsJointlyConvex g g)
    (β : ℝ) (hβ : 0 ≤ β) (x y : Fin d → ℝ) (hxy : (x, y) ∈ JointSet g)
    (hVI : ∀ p ∈ JointSet g, M.pseudoPair x y p.1 p.2 ≥ -(β ^ 2 / 2)) :
    gdaResidual M g g 0 x y ≤ β := by
  obtain ⟨hx, hy, hg0⟩ := hxy
  have hxK : x ∈ K1 g 0 y := ⟨hx, hg0⟩
  have hyK : y ∈ K2 g 0 x := ⟨hy, hg0⟩
  have h1 : nrm (x - proj (K1 g 0 y) (x - M.gx x y)) ^ 2 ≤ β ^ 2 / 2 := by
    refine proj_residual _ (K1_compact g 0 y) (K1_convex g 0 y) x _ hxK _ fun x' hx' => ?_
    have := hVI (x', y) ⟨hx'.1, hy, hx'.2⟩
    simpa [MMFun.pseudoPair, dot] using this
  have h2 : nrm (y - proj (K2 g 0 x) (y + M.gy x y)) ^ 2 ≤ β ^ 2 / 2 := by
    have e : y + M.gy x y = y - (-M.gy x y) := by ext i; simp
    rw [e]
    refine proj_residual _ (K2_compact g 0 x) (K2_convex g 0 x) y _ hyK _ fun y' hy' => ?_
    have := hVI (x, y') ⟨hx, hy'.1, hy'.2⟩
    have e2 : dot (-M.gy x y) (y' - y) = -dot (M.gy x y) (y' - y) := by
      simp [dot, Finset.sum_neg_distrib]
    rw [e2]
    simpa [MMFun.pseudoPair, dot] using this
  unfold gdaResidual gdaMap nrm2
  simp only
  rw [nrm_sq] at h1 h2
  calc Real.sqrt (∑ i, (x - proj (K1 g 0 y) (x - M.gx x y)) i ^ 2 +
        ∑ i, (y - proj (K2 g 0 x) (y + M.gy x y)) i ^ 2) ≤ Real.sqrt (β ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = β := Real.sqrt_sq hβ
