-- Prove2me | solution 1 for ConstrSOSP.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T09:49:12.584909+00:00
-- url     : https://prove2.me/submissions/4a646592-6af0-4c6c-b4bf-00117d7c9706

import Mathlib
import Definitions.hex_02.hex_ad.Def_ApproxVI_euclNorm
import Definitions.hex_d1.hex_5b.Def_ConstrSOSP_Poly
import Definitions.hex_31.hex_bd.Def_ConstrSOSP_XRho
import Definitions.hex_1d.hex_47.Def_ConstrSOSP_IsSOSP
import Definitions.hex_c6.hex_48.Def_ConstrSOSP_IsSOSP1
import Definitions.hex_c9.hex_5b.Def_ConstrSOSP_IsSOSP2

open ConstrSOSP

private theorem b3_ball_geometry {m d : ℕ} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (x : Fin d → ℝ) (hx : x ∈ XRho A b ρ) :
    x ∈ interior (Poly A b) ∧
    ∀ s : Fin d → ℝ, ApproxVI.euclNorm s ≤ ρ → x + s ∈ Poly A b := by
  constructor
  · let U := {y : Fin d → ℝ | ApproxVI.euclNorm (y - x) < ρ}
    have hU : IsOpen U := by
      apply isOpen_lt _ continuous_const
      unfold ApproxVI.euclNorm
      fun_prop
    have hmem : x ∈ U := by simpa [U, ApproxVI.euclNorm] using hρ
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hmem) hx.2)
  · intro s hs
    let T := {t : ℝ | x + t • s ∈ Poly A b}
    have hT : IsClosed T := by
      change IsClosed {t : ℝ | ∀ j, A j ⬝ᵥ (x + t • s) ≤ b j}
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro j
      apply isClosed_le _ continuous_const
      unfold dotProduct
      fun_prop
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ T := by
      intro t ht
      apply hx.2
      rw [add_sub_cancel_left]
      have norm_scale : ApproxVI.euclNorm (t • s) = t * ApproxVI.euclNorm s := by
        unfold ApproxVI.euclNorm
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
      rw [norm_scale]
      exact (mul_le_mul_of_nonneg_left hs ht.1.le).trans_lt (by nlinarith [ht.2, hρ])
    have h1 : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨zero_le_one, le_rfl⟩
    have : (1 : ℝ) ∈ T := (closure_minimal hsub hT) h1
    simpa [T] using this

namespace ConstrSOSP

private theorem b3_normE {d : ℕ} (v : Fin d → ℝ) :
    ApproxVI.euclNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  simp [ApproxVI.euclNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs]

private theorem b3_prox_of_norm {m d : ℕ} {A : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    {x g : Fin d → ℝ} {L a : ℝ} (hx : x ∈ Poly A b) (hL : 0 < L)
    (hg : ApproxVI.euclNorm g ≤ a) : ProxGradLE (Poly A b) L g x a := by
  let E := EuclideanSpace ℝ (Fin d)
  let X : E := WithLp.toLp 2 x
  let G : E := WithLp.toLp 2 g
  let u := X - L⁻¹ • G
  let K : Set E := {v | ∀ j, A j ⬝ᵥ WithLp.ofLp v ≤ b j}
  have hxK : X ∈ K := hx
  have hcl : IsClosed K := by
    change IsClosed {v : EuclideanSpace ℝ (Fin d) | ∀ j, A j ⬝ᵥ WithLp.ofLp v ≤ b j}
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_le _ continuous_const
    unfold dotProduct
    fun_prop
  have hcv : Convex ℝ K := by
    intro v hv w hw c e hc he hce j
    change A j ⬝ᵥ (c • WithLp.ofLp v + e • WithLp.ofLp w) ≤ b j
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      _ ≤ c * b j + e * b j := add_le_add (mul_le_mul_of_nonneg_left (hv j) hc)
        (mul_le_mul_of_nonneg_left (hw j) he)
      _ = b j := by rw [← add_mul, hce, one_mul]
  obtain ⟨w, hw, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨X, hxK⟩ hcl.isComplete hcv u
  refine ⟨WithLp.ofLp w, ⟨hw, ?_⟩, ?_⟩
  · intro y hy
    let Y : E := WithLp.toLp 2 y
    have hyK : Y ∈ K := hy
    rw [b3_normE, b3_normE]
    change ‖w - u‖ ≤ ‖Y - u‖
    rw [norm_sub_rev w u, norm_sub_rev Y u, hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun i => norm_nonneg _⟩ (⟨Y, hyK⟩ : K)
  · have hangle := (norm_eq_iInf_iff_real_inner_le_zero hcv hw).mp hmin X hxK
    have heq : (u - w) - (X - w) = u - X := by abel
    have hsq := norm_sub_sq_real (u - w) (X - w)
    rw [heq] at hsq
    have hle : ‖X - w‖ ≤ ‖u - X‖ := by
      nlinarith [sq_nonneg ‖u - w‖, norm_nonneg (u - X), norm_nonneg (X - w)]
    rw [norm_sub_rev X w] at hle
    have hux : u - X = -(L⁻¹ • G) := by dsimp [u]; abel
    rw [hux, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at hle
    rw [b3_normE] at hg ⊢
    change L * ‖w - X‖ ≤ a
    calc
      _ ≤ L * (L⁻¹ * ‖G‖) := mul_le_mul_of_nonneg_left hle hL.le
      _ = ‖G‖ := by rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
      _ ≤ a := hg

private theorem b3_third {m d : ℕ} {A : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    {x g : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ} {L a h : ℝ}
    (hL : 0 < L) (_ha : 0 < a) (hh : 0 < h) (hs : IsSOSP A b a h x g H) :
    IsSOSP1 A b L a h x g H ∧ IsSOSP2 A b a h x g H := by
  obtain ⟨hi, hg, hH⟩ := hs
  have hx := interior_subset hi
  refine ⟨⟨hx, b3_prox_of_norm hx hL hg, fun y _ hy => hH y hy⟩, hx, ?_⟩
  intro s _ hs
  let S : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s
  let G : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 g
  have hs' : ‖S‖ ≤ 1 := (b3_normE s).symm ▸ hs
  have hg' : ‖G‖ ≤ a := (b3_normE g).symm ▸ hg
  constructor
  · have hab := abs_real_inner_le_norm S G
    have hid : inner ℝ S G = g ⬝ᵥ s := by simp [S, G, EuclideanSpace.inner_toLp_toLp]
    rw [hid] at hab
    have hb : ‖S‖ * ‖G‖ ≤ 1 * a := mul_le_mul hs' hg' (norm_nonneg _) zero_le_one
    linarith [(abs_le.mp (hab.trans hb)).1]
  · intro _
    by_cases hz : S = 0
    · have hsz : s = 0 := congrArg WithLp.ofLp hz
      simp [hsz, hh.le]
    have hn := norm_pos_iff.mpr hz
    have hunit : ApproxVI.euclNorm (‖S‖⁻¹ • s) = 1 := by
      rw [b3_normE, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
      exact inv_mul_cancel₀ hn.ne'
    have hq := hH _ hunit
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hq
    have hq' := mul_le_mul_of_nonneg_left hq (sq_nonneg ‖S‖)
    field_simp [hn.ne'] at hq'
    nlinarith [mul_nonneg hh.le (mul_nonneg (sub_nonneg.mpr hs') (by positivity : 0 ≤ 1 + ‖S‖))]

end ConstrSOSP

namespace ConstrSOSP

private theorem b3first_norm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    ApproxVI.euclNorm (c • v) = |c| * ApproxVI.euclNorm v := by
  simp only [ApproxVI.euclNorm, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem b3first_dot_self {d : ℕ} (g : Fin d → ℝ) :
    g ⬝ᵥ g = ApproxVI.euclNorm g ^ 2 := by
  rw [ApproxVI.euclNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (g i))]
  simp [dotProduct, pow_two]

private theorem b3first {m d : ℕ} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1)
    (x g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (hxi : x ∈ interior (Poly A b))
    (hball : ∀ s : Fin d → ℝ, ApproxVI.euclNorm s ≤ ρ → x + s ∈ Poly A b)
    (hthird : ∀ L1 αG αH : ℝ, 0 < L1 → 0 < αG → 0 < αH → IsSOSP A b αG αH x g H →
      IsSOSP1 A b L1 αG αH x g H ∧ IsSOSP2 A b αG αH x g H) :
    ∀ ηG ηH : ℝ, 0 < ηG → 0 < ηH → IsSOSP2 A b ηG ηH x g H →
      (ApproxVI.euclNorm g ≤ ηG / ρ ∧ ∀ v : Fin d → ℝ, ApproxVI.euclNorm v = 1 →
        -(ηH / ρ ^ 2) ≤ v ⬝ᵥ Matrix.mulVec H v) ∧
      IsSOSP A b (ηG / ρ) (ηH / ρ ^ 2) x g H ∧
      ∀ L1 : ℝ, 0 < L1 → IsSOSP1 A b L1 (ηG / ρ) (ηH / ρ ^ 2) x g H := by
  intro ηG ηH hG hH h2
  have hr := hρ.1
  have hs (s : Fin d → ℝ) (hn : ApproxVI.euclNorm s ≤ ρ) :=
    h2.2 s (hball s hn) (hn.trans hρ.2)
  have hgrad : ApproxVI.euclNorm g ≤ ηG / ρ := by
    by_cases hg : 0 < ApproxVI.euclNorm g
    · have hn : ApproxVI.euclNorm ((-(ρ / ApproxVI.euclNorm g)) • g) = ρ := by
        rw [b3first_norm_smul, abs_neg, abs_of_pos (div_pos hr hg), div_mul_cancel₀ _ hg.ne']
      have ht := (hs _ hn.le).1
      rw [dotProduct_smul, smul_eq_mul, b3first_dot_self] at ht
      have he : (-(ρ / ApproxVI.euclNorm g)) * ApproxVI.euclNorm g ^ 2 =
          -(ρ * ApproxVI.euclNorm g) := by field_simp
      rw [he] at ht
      exact (le_div_iff₀ hr).2 (by linarith [mul_comm ρ (ApproxVI.euclNorm g)])
    · exact (le_of_not_gt hg).trans (div_pos hG hr).le
  have hcurv (v : Fin d → ℝ) (hv : ApproxVI.euclNorm v = 1) :
      -(ηH / ρ ^ 2) ≤ v ⬝ᵥ Matrix.mulVec H v := by
    have hscale (c : ℝ) (hc : |c| = ρ) (hcg : c * (g ⬝ᵥ v) ≤ 0) :
        -ηH ≤ c ^ 2 * (v ⬝ᵥ Matrix.mulVec H v) := by
      have hn : ApproxVI.euclNorm (c • v) = ρ := by
        rw [b3first_norm_smul, hv, hc, mul_one]
      have ht := (hs _ hn.le).2 (by simpa [dotProduct_smul, smul_eq_mul] using hcg)
      simpa [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        pow_two, mul_assoc] using ht
    have hquad : -ηH ≤ ρ ^ 2 * (v ⬝ᵥ Matrix.mulVec H v) := by
      by_cases hsign : g ⬝ᵥ v ≤ 0
      · exact hscale ρ (abs_of_pos hr) (mul_nonpos_of_nonneg_of_nonpos hr.le hsign)
      · simpa using hscale (-ρ) (by rw [abs_neg, abs_of_pos hr])
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_not_ge hsign))
    rw [← neg_div, div_le_iff₀ (sq_pos_of_pos hr)]
    simpa [mul_comm] using hquad
  have hstat : IsSOSP A b (ηG / ρ) (ηH / ρ ^ 2) x g H := ⟨hxi, hgrad, hcurv⟩
  exact ⟨⟨hgrad, hcurv⟩, hstat, fun L hL =>
    (hthird L _ _ hL (div_pos hG hr) (div_pos hH (sq_pos_of_pos hr)) hstat).1⟩

end ConstrSOSP

namespace ConstrSOSP

open scoped Topology

private lemma b3s_norm {d : ℕ} (z : Fin d → ℝ) :
    ApproxVI.euclNorm z = ‖WithLp.toLp 2 z‖ := by
  simp [ApproxVI.euclNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs]

private lemma b3s_smul {d : ℕ} (t : ℝ) (z : Fin d → ℝ) :
    ApproxVI.euclNorm (t • z) = |t| * ApproxVI.euclNorm z := by
  rw [b3s_norm, b3s_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private lemma b3s_proj {m d : ℕ} {A : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    {ρ : ℝ} {x v w : Fin d → ℝ} (hx : x ∈ XRho A b ρ)
    (hw : ApproxVI.euclNorm (w - x) < ρ) (hp : IsProj (Poly A b) v w) :
    w = v := by
  have hcont : Continuous (fun t : ℝ => ApproxVI.euclNorm ((w + t • (v - w)) - x)) := by
    unfold ApproxVI.euclNorm
    fun_prop
  have hbase : ApproxVI.euclNorm ((w + (0 : ℝ) • (v - w)) - x) < ρ := by simpa using hw
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ApproxVI.euclNorm ((w + t • (v - w)) - x) < ρ :=
    hcont.continuousAt.continuousWithinAt (Iio_mem_nhds hbase)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hfeas⟩ := (hsmall.and hnear).exists
  have hopt := hp.2 _ (hx.2 _ hfeas)
  have hid : w + t • (v - w) - v = (1 - t) • (w - v) := by module
  rw [hid, b3s_smul, abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hopt
  have hnonneg : 0 ≤ ApproxVI.euclNorm (w - v) := Real.sqrt_nonneg _
  have heq : ApproxVI.euclNorm (w - v) = 0 := by
    by_contra! hne
    have hpos := lt_of_le_of_ne hnonneg (Ne.symm hne)
    nlinarith [mul_pos ht.1 hpos]
  rw [b3s_norm, norm_eq_zero] at heq
  exact sub_eq_zero.mp (congrArg WithLp.ofLp heq)

private theorem b3_second {m d : ℕ} {A : Fin m → Fin d → ℝ} {b : Fin m → ℝ}
    {ρ : ℝ} (hr : 0 < ρ) {x g : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hx : x ∈ XRho A b ρ) (hxi : x ∈ interior (Poly A b))
    (L1 αG αH : ℝ) (hL : 0 < L1) (_hG : 0 < αG) (_hH : 0 < αH)
    (hsmall : αG < L1 * ρ) (hs : IsSOSP1 A b L1 αG αH x g H) :
    IsSOSP A b αG αH x g H := by
  obtain ⟨_, ⟨w, hp, hw⟩, hH⟩ := hs
  have hdist : ApproxVI.euclNorm (w - x) < ρ := (mul_lt_mul_iff_right₀ hL).mp (hw.trans_lt hsmall)
  have heq := b3s_proj hx hdist hp
  rw [heq, sub_sub_cancel_left] at hw
  have hneg : - (L1⁻¹ • g) = (- L1⁻¹) • g := (neg_smul _ _).symm
  rw [hneg, b3s_smul, abs_neg, abs_of_pos (inv_pos.mpr hL), ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hw
  refine ⟨hxi, hw, fun y hy => hH y (fun j hj => ?_) hy⟩
  have hstep (t : ℝ) (ht : |t| < ρ) : A j ⬝ᵥ x + t * (A j ⬝ᵥ y) ≤ b j := by
    have hz : x + t • y ∈ Poly A b := hx.2 _ (by simpa [b3s_smul, hy] using ht)
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using hz j
  have hpos : 0 < ρ / 2 := by linarith
  have hlt : |ρ / 2| < ρ := by rw [abs_of_pos hpos]; linarith
  have h₁ := hstep (ρ / 2) hlt
  have h₂ := hstep (-(ρ / 2)) (by simpa using hlt)
  rcases lt_trichotomy (A j ⬝ᵥ y) 0 with h | h | h
  · nlinarith [mul_neg_of_pos_of_neg hpos h]
  · exact h
  · nlinarith [mul_pos hpos h]

end ConstrSOSP

open ConstrSOSP

theorem solution {m d : ℕ} (A : Fin m → Fin d → ℝ) (b : Fin m → ℝ)
    (hfull : (interior (Poly A b)).Nonempty) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1)
    (x g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (hx : x ∈ XRho A b ρ) :
    (∀ ηG ηH : ℝ, 0 < ηG → 0 < ηH → IsSOSP2 A b ηG ηH x g H →
      (ApproxVI.euclNorm g ≤ ηG / ρ ∧ ∀ v : Fin d → ℝ, ApproxVI.euclNorm v = 1 → -(ηH / ρ ^ 2) ≤ v ⬝ᵥ Matrix.mulVec H v) ∧
      IsSOSP A b (ηG / ρ) (ηH / ρ ^ 2) x g H ∧
      ∀ L1 : ℝ, 0 < L1 → IsSOSP1 A b L1 (ηG / ρ) (ηH / ρ ^ 2) x g H) ∧
    (∀ L1 αG αH : ℝ, 0 < L1 → 0 < αG → 0 < αH → αG < L1 * ρ →
      IsSOSP1 A b L1 αG αH x g H → IsSOSP A b αG αH x g H) ∧
    (∀ L1 αG αH : ℝ, 0 < L1 → 0 < αG → 0 < αH → IsSOSP A b αG αH x g H →
      IsSOSP1 A b L1 αG αH x g H ∧ IsSOSP2 A b αG αH x g H) := by
  -- The radius assumption already provides an interior point.
  clear hfull
  obtain ⟨hxi, hball⟩ := b3_ball_geometry A b ρ hρ.1 x hx
  have transfer : ∀ L a h : ℝ, 0 < L → 0 < a → 0 < h → IsSOSP A b a h x g H →
      IsSOSP1 A b L a h x g H ∧ IsSOSP2 A b a h x g H :=
    fun _ _ _ hL ha hh hs => b3_third hL ha hh hs
  exact ⟨b3first A b ρ hρ x g H hxi hball transfer, b3_second hρ.1 hx hxi, transfer⟩
