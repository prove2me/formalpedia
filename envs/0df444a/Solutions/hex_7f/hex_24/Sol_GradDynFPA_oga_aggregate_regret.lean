-- Prove2me | solution 1 for GradDynFPA.oga_aggregate_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:42:34.739796+00:00
-- url     : https://prove2.me/submissions/15135650-5e0a-4b3f-94ec-3332f04e0b72

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun

open GradDynFPA Finset

namespace OGACore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- The norm induced by the bilinear form `B`. -/
noncomputable def nrm (v : E) : ℝ := Real.sqrt (B v v)

/-- `B` is a symmetric positive semidefinite bilinear form satisfying Cauchy–Schwarz. -/
structure Good : Prop where
  symm : ∀ v w, B v w = B w v
  pos : ∀ v, 0 ≤ B v v
  cs : ∀ v w, B v w ≤ nrm B v * nrm B w

variable {B}

lemma nrm_nonneg (v : E) : 0 ≤ nrm B v := Real.sqrt_nonneg _

lemma nrm_sq (hB : Good B) (v : E) : nrm B v ^ 2 = B v v := Real.sq_sqrt (hB.pos v)

lemma nrm_smul (hB : Good B) (c : ℝ) (v : E) : nrm B (c • v) = |c| * nrm B v := by
  unfold nrm
  have : B (c • v) (c • v) = c ^ 2 * B v v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma nrm_neg (hB : Good B) (v : E) : nrm B (-v) = nrm B v := by
  have := nrm_smul hB (-1) v
  simpa using this

lemma nrm_sub_comm (hB : Good B) (v w : E) : nrm B (v - w) = nrm B (w - v) := by
  rw [← nrm_neg hB, neg_sub]

/-- Variational inequality of a metric projection onto a convex set. -/
lemma proj_vi (hB : Good B) {C : Set E} (hC : Convex ℝ C) {y p : E} (hp : p ∈ C)
    (hmin : ∀ q ∈ C, nrm B (y - p) ≤ nrm B (y - q)) {q : E} (hq : q ∈ C) :
    B (y - p) (q - p) ≤ 0 := by
  set d := y - p with hd
  set e := q - p with he
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * B d e ≤ t * B e e := by
    intro t ht0 ht1
    have hqt : p + t • e ∈ C := by
      have := hC hp hq (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      convert this using 1
      simp only [he, smul_sub, sub_smul, one_smul]; abel
    have h1 := hmin _ hqt
    have h3 : y - (p + t • e) = d - t • e := by simp only [hd]; abel
    rw [h3] at h1
    have h2 : B d d ≤ B (d - t • e) (d - t • e) := by
      unfold nrm at h1
      exact (Real.sqrt_le_sqrt_iff (hB.pos _)).1 h1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    rw [hB.symm e d] at h2
    nlinarith
  by_contra hcon
  push Not at hcon
  have hee := hB.pos e
  set t := min 1 (B d e / (B e e + 1)) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos hcon (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have h := key t ht0 ht1
  have h4 : t * B e e ≤ B d e / (B e e + 1) * B e e :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hee
  have h5 : B d e / (B e e + 1) * B e e < B d e := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- A normal vector has non-positive pairing with every tangent vector. -/
lemma normal_tangent {C : Set E} {p n : E} (hn : ∀ q ∈ C, B n (q - p) ≤ 0) {z : E}
    (hz : z ∈ tangentCone C p) : B n z ≤ 0 := by
  have hcont : Continuous (B n) := LinearMap.continuous_of_finiteDimensional _
  have hclosed : IsClosed {z | B n z ≤ 0} := isClosed_le hcont continuous_const
  refine closure_minimal ?_ hclosed hz
  rintro _ ⟨q, hq, γ, hγ, rfl⟩
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hγ (hn q hq)

lemma seg_mem {C : Set E} (hC : Convex ℝ C) {x x' : E} (hx : x ∈ C) (hx' : x' ∈ C) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t • (x' - x) ∈ C := by
  have := hC hx hx' (by linarith : (0:ℝ) ≤ 1 - t) ht0 (by ring)
  convert this using 1
  simp only [smul_sub, sub_smul, one_smul]; abel

/-- Mean value theorem along a segment inside a convex set. -/
lemma mvt {h : E → ℝ} {C : Set E} (hC : Convex ℝ C) (hd : ∀ y ∈ C, DifferentiableAt ℝ h y)
    {x x' : E} (hx : x ∈ C) (hx' : x' ∈ C) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, h x' - h x = fderiv ℝ h (x + t • (x' - x)) (x' - x) := by
  let φ : ℝ → ℝ := fun t => h (x + t • (x' - x))
  have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt φ (fderiv ℝ h (x + t • (x' - x)) (x' - x)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => x + t • (x' - x)) (x' - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (x' - x)).const_add x
    exact (hd _ (seg_mem hC hx hx' ht.1 ht.2)).hasFDerivAt.comp_hasDerivAt t h1
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope φ
    (fun t => fderiv ℝ h (x + t • (x' - x)) (x' - x)) zero_lt_one hcont
    (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  refine ⟨t, ht, ?_⟩
  rw [heq]
  simp [φ]

/-- One step of projected gradient ascent against a tangential potential. -/
lemma step (hB : Good B) {C : Set E} (hC : Convex ℝ C) {h : E → ℝ} {grad : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hd : ∀ y ∈ C, DifferentiableAt ℝ h y)
    (hg : ∀ y ∈ C, ∀ z, fderiv ℝ h y z = B (grad y) z)
    (htan : ∀ y ∈ C, grad y ∈ tangentCone C y)
    (hlip : ∀ y ∈ C, ∀ z ∈ C, nrm B (grad y - grad z) ≤ L * nrm B (y - z))
    {x p g : E} {η : ℝ} (hη : 0 < η) (hx : x ∈ C) (hp : p ∈ C)
    (hmin : ∀ q ∈ C, nrm B (x + η • g - p) ≤ nrm B (x + η • g - q)) :
    η * B (grad x) g ≤ h p - h x + 2 * L * η ^ 2 * nrm B g ^ 2 := by
  set n := x + η • g - p with hn
  have hvi : ∀ q ∈ C, B n (q - p) ≤ 0 := fun q hq => proj_vi hB hC hp hmin hq
  have hnt : B n (grad p) ≤ 0 := normal_tangent hvi (htan p hp)
  have hng : nrm B (η • g) = η * nrm B g := by rw [nrm_smul hB, abs_of_pos hη]
  have hn_le : nrm B n ≤ η * nrm B g := by
    have := hmin x hx
    rw [show x + η • g - x = η • g by abel, hng] at this
    exact this
  have hpx : nrm B (p - x) ≤ η * nrm B g := by
    have h1 : B n (x - p) ≤ 0 := hvi x hx
    have hsplit : p - x = η • g - n := by simp only [hn]; abel
    have h2 : B (p - x) (p - x) ≤ B (η • g) (p - x) := by
      have : B (p - x) (p - x) = B (η • g) (p - x) - B n (p - x) := by
        nth_rewrite 1 [hsplit]; simp only [map_sub, LinearMap.sub_apply]; ring
      have h3 : B n (p - x) = - B n (x - p) := by
        rw [show p - x = -(x - p) by abel, map_neg]
      rw [this, h3]; linarith
    have h4 := hB.cs (η • g) (p - x)
    rw [hng] at h4
    have h5 : nrm B (p - x) ^ 2 ≤ η * nrm B g * nrm B (p - x) := by
      rw [nrm_sq hB]; linarith
    have hnn := nrm_nonneg (B := B) (p - x)
    by_contra hcon
    push Not at hcon
    have : η * nrm B g * nrm B (p - x) < nrm B (p - x) * nrm B (p - x) :=
      mul_lt_mul_of_pos_right hcon (by linarith [nrm_nonneg (B := B) g, mul_nonneg hη.le (nrm_nonneg (B := B) g)])
    nlinarith
  obtain ⟨t, ht, hmvt⟩ := mvt hC hd hx hp
  set z := x + t • (p - x) with hz
  have hzC : z ∈ C := seg_mem hC hx hp ht.1.le ht.2.le
  rw [hg z hzC] at hmvt
  have hxz : nrm B (x - z) ≤ nrm B (p - x) := by
    rw [show x - z = (-t) • (p - x) by simp only [hz]; rw [neg_smul]; abel, nrm_smul hB,
      abs_neg, abs_of_pos ht.1]
    have := nrm_nonneg (B := B) (p - x)
    nlinarith [ht.2]
  -- decomposition
  have hdecomp : η * B (grad x) g = B (grad x) (p - x) + B (grad x) n := by
    have : η • g = (p - x) + n := by simp only [hn]; abel
    rw [← smul_eq_mul, ← map_smul, this, map_add]
  have hA : B (grad x) (p - x) ≤ h p - h x + L * nrm B (p - x) * nrm B (p - x) := by
    have e1 : B (grad x) (p - x) = B (grad z) (p - x) + B (grad x - grad z) (p - x) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    have e2 := hB.cs (grad x - grad z) (p - x)
    have e3 := hlip x hx z hzC
    have e4 : nrm B (grad x - grad z) * nrm B (p - x) ≤ L * nrm B (x - z) * nrm B (p - x) :=
      mul_le_mul_of_nonneg_right e3 (nrm_nonneg _)
    have e5 : L * nrm B (x - z) * nrm B (p - x) ≤ L * nrm B (p - x) * nrm B (p - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxz hL) (nrm_nonneg _)
    rw [e1, ← hmvt]; linarith
  have hB2 : B (grad x) n ≤ L * nrm B (p - x) * nrm B n := by
    have e1 : B (grad x) n = B (grad p) n + B (grad x - grad p) n := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    have e2 := hB.cs (grad x - grad p) n
    have e3 := hlip x hx p hp
    rw [nrm_sub_comm hB x p] at e3
    have e4 : nrm B (grad x - grad p) * nrm B n ≤ L * nrm B (p - x) * nrm B n :=
      mul_le_mul_of_nonneg_right e3 (nrm_nonneg _)
    rw [e1, hB.symm (grad p) n]; linarith
  have hab := nrm_nonneg (B := B) (p - x)
  have hcn := nrm_nonneg (B := B) n
  have hgb : 0 ≤ η * nrm B g := mul_nonneg hη.le (nrm_nonneg _)
  have f1 : L * nrm B (p - x) * nrm B (p - x) ≤ L * (η * nrm B g) * (η * nrm B g) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpx hL) hpx hab (mul_nonneg hL hgb)
  have f2 : L * nrm B (p - x) * nrm B n ≤ L * (η * nrm B g) * (η * nrm B g) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpx hL) hn_le hcn (mul_nonneg hL hgb)
  rw [hdecomp]
  nlinarith

/-- Weighted telescoping (Abel summation) with non-increasing positive weights. -/
lemma abel_tel (H η : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T) (hH : ∀ t ∈ Icc 1 (T + 1), 0 ≤ H t)
    (hη : ∀ t ∈ Icc 1 T, 0 < η t) (hmono : ∀ s ∈ Icc 1 T, ∀ t ∈ Icc 1 T, s ≤ t → η t ≤ η s) :
    ∑ t ∈ Icc 1 T, (H (t + 1) - H t) / η t ≤ H (T + 1) / η T := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    have h1 := hH 1 (by simp)
    have h2 := hη 1 (by simp)
    rw [div_le_div_iff_of_pos_right h2]; linarith
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have ih' := ih (fun t ht => hH t (by simp at ht ⊢; omega))
      (fun t ht => hη t (by simp at ht ⊢; omega))
      (fun s hs t ht hst => hmono s (by simp at hs ⊢; omega) t (by simp at ht ⊢; omega) hst)
    have hpos1 := hη n (by simp; omega)
    have hpos2 := hη (n + 1) (by simp)
    have hle : η (n + 1) ≤ η n := hmono n (by simp; omega) (n + 1) (by simp) (by omega)
    have hHn := hH (n + 1) (by simp)
    have key : H (n + 1) / η n ≤ H (n + 1) / η (n + 1) :=
      div_le_div_of_nonneg_left hHn hpos2 hle
    have : H (n + 1) / η n + (H (n + 1 + 1) - H (n + 1)) / η (n + 1) ≤ H (n + 1 + 1) / η (n + 1) := by
      rw [sub_div]; linarith
    linarith

/-- Aggregate regret of projected gradient ascent against a tangential potential. -/
lemma regret (hB : Good B) {C : Set E} (hC : Convex ℝ C) {h : E → ℝ} {grad : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hd : ∀ y ∈ C, DifferentiableAt ℝ h y)
    (hg : ∀ y ∈ C, ∀ z, fderiv ℝ h y z = B (grad y) z)
    (htan : ∀ y ∈ C, grad y ∈ tangentCone C y)
    (hlip : ∀ y ∈ C, ∀ z ∈ C, nrm B (grad y - grad z) ≤ L * nrm B (y - z))
    (M G : ℝ) (hM : ∀ y ∈ C, ∀ z ∈ C, h y - h z ≤ M)
    (T : ℕ) (hT : 1 ≤ T) (η : ℕ → ℝ) (g x : ℕ → E) (hx1 : x 1 ∈ C)
    (hη : ∀ t ∈ Icc 1 T, 0 < η t) (hmono : ∀ s ∈ Icc 1 T, ∀ t ∈ Icc 1 T, s ≤ t → η t ≤ η s)
    (hG : ∀ t ∈ Icc 1 T, nrm B (g t) ≤ G)
    (hstep : ∀ t ∈ Icc 1 T, x (t + 1) ∈ C ∧
      ∀ q ∈ C, nrm B (x t + η t • g t - x (t + 1)) ≤ nrm B (x t + η t • g t - q)) :
    ∑ t ∈ Icc 1 T, B (grad (x t)) (g t) ≤ M / η T + 2 * L * G ^ 2 * ∑ t ∈ Icc 1 T, η t := by
  have hxC : ∀ t ∈ Icc 1 (T + 1), x t ∈ C := by
    intro t ht
    simp only [mem_Icc] at ht
    rcases Nat.eq_or_lt_of_le ht.1 with h1 | h1
    · rw [← h1]; exact hx1
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact (hstep s (by simp; omega)).1
  -- per-step bound
  have hterm : ∀ t ∈ Icc 1 T, B (grad (x t)) (g t) ≤
      (h (x (t + 1)) - h (x t)) / η t + 2 * L * G ^ 2 * η t := by
    intro t ht
    have hηt := hη t ht
    have hs := step hB hC hL hd hg htan hlip hηt (hxC t (by simp at ht ⊢; omega))
      (hstep t ht).1 (hstep t ht).2
    have hGt := hG t ht
    have hg2 : nrm B (g t) ^ 2 ≤ G ^ 2 := by
      have := nrm_nonneg (B := B) (g t)
      nlinarith
    have : B (grad (x t)) (g t) ≤ (h (x (t + 1)) - h (x t) + 2 * L * η t ^ 2 * G ^ 2) / η t := by
      rw [le_div_iff₀ hηt]
      have : 2 * L * η t ^ 2 * nrm B (g t) ^ 2 ≤ 2 * L * η t ^ 2 * G ^ 2 :=
        mul_le_mul_of_nonneg_left hg2 (by positivity)
      linarith
    rw [add_div] at this
    have e : 2 * L * η t ^ 2 * G ^ 2 / η t = 2 * L * G ^ 2 * η t := by
      field_simp
    linarith
  -- telescoping
  obtain ⟨t0, ht0, hmin⟩ := exists_min_image (Icc 1 (T + 1)) (fun t => h (x t))
    ⟨1, by simp⟩
  set c := h (x t0)
  have htel := abel_tel (fun t => h (x t) - c) η T hT
    (fun t ht => by show 0 ≤ h (x t) - c; linarith [hmin t ht]) hη hmono
  simp only [sub_sub_sub_cancel_right] at htel
  have hlast : (h (x (T + 1)) - c) / η T ≤ M / η T := by
    rw [div_le_div_iff_of_pos_right (hη T (by simp; omega))]
    exact hM _ (hxC _ (by simp)) _ (hxC _ ht0)
  calc ∑ t ∈ Icc 1 T, B (grad (x t)) (g t)
      ≤ ∑ t ∈ Icc 1 T, ((h (x (t + 1)) - h (x t)) / η t + 2 * L * G ^ 2 * η t) :=
        sum_le_sum hterm
    _ = ∑ t ∈ Icc 1 T, (h (x (t + 1)) - h (x t)) / η t + 2 * L * G ^ 2 * ∑ t ∈ Icc 1 T, η t := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ M / η T + 2 * L * G ^ 2 * ∑ t ∈ Icc 1 T, η t := by linarith

end OGACore

namespace OGAProfile

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- The Euclidean inner product on profiles, as a bilinear map. -/
noncomputable def pdot : Profile A →ₗ[ℝ] Profile A →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, ∑ a, x i a * y i a)
    (fun x y z => by simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring)
    (fun x y z => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring)

lemma pdot_apply (x y : Profile A) : pdot x y = ∑ i, ∑ a, x i a * y i a := rfl

lemma nrm_pdot (x : Profile A) : OGACore.nrm pdot x = pl2 x := by
  simp only [OGACore.nrm, pdot_apply, pl2, sq]

lemma pdot_cs (x y : Profile A) : pdot x y ≤ pl2 x * pl2 y := by
  rw [pdot_apply, pl2, pl2, ← Real.sqrt_mul (sum_nonneg fun i _ => sum_nonneg fun a _ => sq_nonneg _)]
  have h1 : ∑ i, ∑ a, x i a * y i a = ∑ p ∈ univ.sigma (fun _ => univ), x p.1 p.2 * y p.1 p.2 :=
    sum_sigma' _ _ (fun i a => x i a * y i a)
  have h2 : ∑ i, ∑ a, x i a ^ 2 = ∑ p ∈ univ.sigma (fun _ => univ), x p.1 p.2 ^ 2 :=
    sum_sigma' _ _ (fun i a => x i a ^ 2)
  have h3 : ∑ i, ∑ a, y i a ^ 2 = ∑ p ∈ univ.sigma (fun _ => univ), y p.1 p.2 ^ 2 :=
    sum_sigma' _ _ (fun i a => y i a ^ 2)
  rw [h1, h2, h3]
  apply Real.le_sqrt_of_sq_le
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma pdot_good : OGACore.Good (pdot (A := A)) where
  symm := fun v w => by simp only [pdot_apply, mul_comm]
  pos := fun v => sum_nonneg fun i _ => sum_nonneg fun a _ => mul_self_nonneg _
  cs := fun v w => by rw [nrm_pdot, nrm_pdot]; exact pdot_cs v w

lemma profile_decomp (z : Profile A) :
    z = ∑ i, ∑ a, z i a • (Pi.single i (Pi.single a (1:ℝ)) : Profile A) := by
  funext j b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [Pi.single_apply, hab.symm]
    · simp
  · intro i _ hij
    apply sum_eq_zero
    intro a _
    simp [Pi.single_apply, hij.symm]
  · simp

lemma fderiv_eq_pdot (h : Profile A → ℝ) (y z : Profile A) :
    fderiv ℝ h y z = pdot (pgrad h y) z := by
  conv_lhs => rw [profile_decomp z]
  simp only [map_sum, map_smul, smul_eq_mul, pdot_apply, pgrad]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  ring

lemma mixedProfiles_eq : mixedProfiles A = Set.univ.pi (fun i => stdSimplex ℝ (A i)) := by
  ext x; simp [mixedProfiles]

lemma convex_mixedProfiles : Convex ℝ (mixedProfiles A) := by
  rw [mixedProfiles_eq]
  exact convex_pi fun i _ => convex_stdSimplex ℝ (A i)

lemma l2_sq {α : Type*} [Fintype α] (v : α → ℝ) : l2 v ^ 2 = ∑ a, v a ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)

lemma pl2_sq (x : Profile A) : pl2 x ^ 2 = ∑ i, l2 (x i) ^ 2 := by
  rw [pl2, Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun a _ => sq_nonneg _)]
  simp only [l2_sq]

/-- A product of simplex projections is the projection onto the product of simplices. -/
lemma proj_prod (y p : Profile A) (hp : ∀ i, IsSimplexProj (y i) (p i)) :
    p ∈ mixedProfiles A ∧ ∀ q ∈ mixedProfiles A, pl2 (y - p) ≤ pl2 (y - q) := by
  refine ⟨fun i => (hp i).1, fun q hq => ?_⟩
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  have h := (hp i).2 (q i) (hq i)
  have h1 : l2 (y i - p i) ^ 2 ≤ l2 (y i - q i) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [l2_sq, l2_sq] at h1
  simpa using h1

end OGAProfile

open OGAProfile in
/-- **Aggregate regret of online gradient ascent against a tangential potential**
(Ahunbay, Theorem B.1, as quoted in arXiv:2606.05108v1, Proposition 2.1 and Appendix D.1). -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (h : Profile A → ℝ) (L M G : ℝ) (hL : 0 ≤ L) (htan : IsTangentialP h) (hlip : IsLipDiffP h L)
    (hM : ∀ y ∈ mixedProfiles A, ∀ z ∈ mixedProfiles A, h y - h z ≤ M)
    (T : ℕ) (hT : 1 ≤ T) (η : ℕ → ℝ) (p x : ℕ → Profile A)
    (hx1 : x 1 ∈ mixedProfiles A)
    (hη : ∀ t ∈ Icc 1 T, 0 < η t) (hmono : ∀ s ∈ Icc 1 T, ∀ t ∈ Icc 1 T, s ≤ t → η t ≤ η s)
    (hp : ∀ t ∈ Icc 1 T, pl2 (p t) ≤ G)
    (hproj : ∀ t ∈ Icc 1 T, ∀ i, IsSimplexProj (x t i + η t • p t i) (x (t + 1) i)) :
    ∑ t ∈ Icc 1 T, ∑ i, ∑ a, pgrad h (x t) i a * p t i a ≤
      M / η T + 2 * L * G ^ 2 * ∑ t ∈ Icc 1 T, η t := by
  have key := OGACore.regret (B := pdot (A := A)) pdot_good convex_mixedProfiles hL
    (fun y hy => (htan y hy).1) (fun y _ z => fderiv_eq_pdot h y z) (fun y hy => (htan y hy).2)
    (fun y hy z hz => by rw [nrm_pdot, nrm_pdot]; exact hlip.2 y hy z hz)
    M G hM T hT η p x hx1 hη hmono (fun t ht => by rw [nrm_pdot]; exact hp t ht)
    (fun t ht => by
      have := proj_prod (x t + η t • p t) (x (t + 1)) (hproj t ht)
      refine ⟨this.1, fun q hq => ?_⟩
      rw [nrm_pdot, nrm_pdot]
      exact this.2 q hq)
  simpa only [pdot_apply] using key
