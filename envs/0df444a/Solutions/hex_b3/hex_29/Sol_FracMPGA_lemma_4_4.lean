-- Prove2me | solution 1 for FracMPGA.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:43:14.624183+00:00
-- url     : https://prove2.me/submissions/7ebe743d-9e8b-4a12-9b4c-fc421a047cdb

import Mathlib
import Definitions.hex_b4.hex_f3.Def_fenchelConjugate
import Definitions.hex_59.hex_7c.Def_FracMPGA_proxSet
import Definitions.hex_f9.hex_57.Def_ProxAlg_FixedPoint_Basic
import Definitions.hex_03.hex_da.Def_FracMPGA_Problem
import Definitions.hex_62.hex_01.Def_FracMPGA_Assumption1
import Definitions.hex_92.hex_30.Def_FracMPGA_setS
set_option autoImplicit false
open scoped InnerProductSpace
namespace FracMPGA

lemma le_phi {n : ℕ} (g : Vec n → ℝ) (x y : Vec n) :
    ((⟪x, y⟫_ℝ - g x : ℝ) : EReal) ≤ ConvexOptimization.fenchelConjugate g y :=
  le_iSup (fun x : Vec n => ((⟪x, y⟫_ℝ - g x : ℝ) : EReal)) x

lemma phi_ne_bot {n : ℕ} (g : Vec n → ℝ) (y : Vec n) :
    ConvexOptimization.fenchelConjugate g y ≠ ⊥ := by
  intro h
  have := le_phi g 0 y
  rw [h] at this
  exact absurd this (by simp)

lemma phi_le_iff {n : ℕ} (g : Vec n → ℝ) (y : Vec n) (b : ℝ) :
    ConvexOptimization.fenchelConjugate g y ≤ (b : EReal) ↔ ∀ x, ⟪x, y⟫_ℝ - g x ≤ b := by
  unfold ConvexOptimization.fenchelConjugate
  rw [iSup_le_iff]
  simp only [EReal.coe_le_coe_iff]

lemma phi_exists_ne_top {n : ℕ} (g : Vec n → ℝ) (hg : ConvexOn ℝ Set.univ g) :
    ∃ y0, ConvexOptimization.fenchelConjugate g y0 ≠ ⊤ := by
  have hc : ContinuousOn g Set.univ := hg.continuousOn isOpen_univ
  have hl : LowerSemicontinuousOn g Set.univ := hc.lowerSemicontinuousOn
  obtain ⟨l, c, hlc, -⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (s := (Set.univ : Set (Vec n)))
    (φ := g) (x := 0) (a := g 0 - 1) (Set.mem_univ _) (by linarith) isClosed_univ hl hg
  refine ⟨(InnerProductSpace.toDual ℝ (Vec n)).symm l, ?_⟩
  have : ConvexOptimization.fenchelConjugate g ((InnerProductSpace.toDual ℝ (Vec n)).symm l)
      ≤ ((-c : ℝ) : EReal) := by
    rw [phi_le_iff]
    intro x
    have h1 := hlc ⟨x, Set.mem_univ _⟩
    simp at h1
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    linarith
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) this

lemma key {n : ℕ} (g : Vec n → ℝ) (α : ℝ) (hα : 0 < α) (v yp : Vec n)
    (hyp : yp ∈ proxSet α (ConvexOptimization.fenchelConjugate g) v) (a b : ℝ)
    (ha : ConvexOptimization.fenchelConjugate g yp = a) (z : Vec n)
    (hb : ConvexOptimization.fenchelConjugate g z = b) :
    α * a + ⟪v - yp, z - yp⟫_ℝ ≤ α * b := by
  have hK : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ t * (α * (b - a) - ⟪v - yp, z - yp⟫_ℝ) + t ^ 2 / 2 * ‖z - yp‖ ^ 2 := by
    intro t ht0 ht1
    set zt : Vec n := yp + t • (z - yp) with hzt
    have hle : ConvexOptimization.fenchelConjugate g zt ≤ (((1 - t) * a + t * b : ℝ) : EReal) := by
      rw [phi_le_iff]
      intro x
      have h1 := le_phi g x yp
      have h2 := le_phi g x z
      rw [ha] at h1
      rw [hb] at h2
      have h1' : ⟪x, yp⟫_ℝ - g x ≤ a := by exact_mod_cast h1
      have h2' : ⟪x, z⟫_ℝ - g x ≤ b := by exact_mod_cast h2
      have : ⟪x, zt⟫_ℝ - g x = (1 - t) * (⟪x, yp⟫_ℝ - g x) + t * (⟪x, z⟫_ℝ - g x) := by
        rw [hzt, inner_add_right, inner_smul_right, inner_sub_right]; ring
      rw [this]
      nlinarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ConvexOptimization.fenchelConjugate g zt = r := by
      refine ⟨(ConvexOptimization.fenchelConjugate g zt).toReal, ?_⟩
      exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
        (phi_ne_bot g zt)).symm
    rw [hr] at hle
    have hr' : r ≤ (1 - t) * a + t * b := by exact_mod_cast hle
    have hp := hyp zt
    rw [ha, hr] at hp
    have hp' : α * a + ‖yp - v‖ ^ 2 / 2 ≤ α * r + ‖zt - v‖ ^ 2 / 2 := by
      have : (((α * a + ‖yp - v‖ ^ 2 / 2 : ℝ)) : EReal) ≤ ((α * r + ‖zt - v‖ ^ 2 / 2 : ℝ) : EReal) := by
        rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add] at hp
        exact hp
      exact_mod_cast this
    have hn : ‖zt - v‖ ^ 2 = ‖yp - v‖ ^ 2 + 2 * t * ⟪yp - v, z - yp⟫_ℝ + t ^ 2 * ‖z - yp‖ ^ 2 := by
      have : zt - v = (yp - v) + t • (z - yp) := by rw [hzt]; abel
      rw [this, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hi : ⟪yp - v, z - yp⟫_ℝ = - ⟪v - yp, z - yp⟫_ℝ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [hn, hi] at hp'
    nlinarith [mul_le_mul_of_nonneg_left hr' hα.le]
  by_contra hcon
  push Not at hcon
  set K := α * (b - a) - ⟪v - yp, z - yp⟫_ℝ with hKdef
  have hKneg : K < 0 := by rw [hKdef]; linarith
  set M := ‖z - yp‖ ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set t := min 1 (-K / (M + 1)) with ht
  have htpos : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ -K / (M + 1) := min_le_right _ _
  have h := hK t htpos ht1
  have h3 : t * (M + 1) ≤ -K := by
    have := mul_le_mul_of_nonneg_right ht2 (by linarith : (0:ℝ) ≤ M + 1)
    rwa [div_mul_cancel₀ _ (by linarith : M + 1 ≠ 0)] at this
  nlinarith [mul_pos htpos htpos]

theorem main {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x y : Vec n) (α : ℝ)
    (hα : 0 < α) (yp : Vec n)
    (hyp : yp ∈ proxSet α (ConvexOptimization.fenchelConjugate P.g) (y + α • x)) :
    α⁻¹ • (y - yp) + x ∈ ProxAlg.FixedPoint.subdifferential (ConvexOptimization.fenchelConjugate P.g) yp ∧
    (P.eta x y + ((‖y - yp‖ ^ 2 / α : ℝ) : EReal) ≤ P.eta x yp ∧
      P.eta x yp ≤ (P.g x : EReal)) ∧
    (P.Q x y ≠ ⊤ → P.Q x yp ≠ ⊤ ∧ ∀ c : ℝ, P.Q x y ≤ (c : EReal) →
      P.zeta x + ((c / α * ‖y - yp‖ ^ 2 : ℝ) : EReal) ≤ (c : EReal) * P.eta x yp) := by
  obtain ⟨-, -, -, -, -, -, hconv, -, hzeta⟩ := hA1
  obtain ⟨y0, hy0⟩ := phi_exists_ne_top P.g hconv
  have hy0' : ConvexOptimization.fenchelConjugate P.g y0 = ((ConvexOptimization.fenchelConjugate P.g y0).toReal : ℝ) :=
    (EReal.coe_toReal hy0 (phi_ne_bot _ _)).symm
  have hyptop : ConvexOptimization.fenchelConjugate P.g yp ≠ ⊤ := by
    intro htop
    have h0 := hyp y0
    rw [htop, hy0'] at h0
    rw [EReal.mul_top_of_pos (by exact_mod_cast hα), ← EReal.coe_mul, ← EReal.coe_add] at h0
    simp at h0
    rw [← EReal.coe_mul, ← EReal.coe_add] at h0
    exact EReal.coe_ne_top _ h0
  set a : ℝ := (ConvexOptimization.fenchelConjugate P.g yp).toReal with hadef
  have ha : ConvexOptimization.fenchelConjugate P.g yp = a :=
    (EReal.coe_toReal hyptop (phi_ne_bot _ _)).symm
  have hreal : ∀ (z : Vec n) (b : ℝ), ConvexOptimization.fenchelConjugate P.g z = b →
      a + ⟪α⁻¹ • (y - yp) + x, z - yp⟫_ℝ ≤ b := by
    intro z b hb
    have hk := key P.g α hα (y + α • x) yp hyp a b ha z hb
    have hw : α⁻¹ • (y - yp) + x = α⁻¹ • ((y + α • x) - yp) := by
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]; abel
    rw [hw, inner_smul_left]
    simp only [conj_trivial]
    have : a + α⁻¹ * ⟪(y + α • x) - yp, z - yp⟫_ℝ = α⁻¹ * (α * a + ⟪(y + α • x) - yp, z - yp⟫_ℝ) := by
      field_simp
    rw [this]
    calc α⁻¹ * (α * a + ⟪(y + α • x) - yp, z - yp⟫_ℝ) ≤ α⁻¹ * (α * b) :=
          mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hα.le)
      _ = b := by field_simp
  have hetayp : P.eta x yp = ((⟪x, yp⟫_ℝ - a : ℝ) : EReal) := by
    unfold Problem.eta liftDen
    rw [ha, EReal.coe_sub]
  have hety : ∀ b : ℝ, ConvexOptimization.fenchelConjugate P.g y = b →
      P.eta x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) ∧
      ⟪x, y⟫_ℝ - b + ‖y - yp‖ ^ 2 / α ≤ ⟪x, yp⟫_ℝ - a := by
    intro b hb
    refine ⟨by unfold Problem.eta liftDen; rw [hb, EReal.coe_sub], ?_⟩
    have h := hreal y b hb
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, inner_sub_right] at h
    simp only [conj_trivial] at h
    have : ‖y - yp‖ ^ 2 / α = α⁻¹ * ‖y - yp‖ ^ 2 := by rw [div_eq_inv_mul]
    rw [this]
    linarith
  refine ⟨⟨by rw [ha]; exact EReal.coe_lt_top _, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro z
    by_cases hz : ConvexOptimization.fenchelConjugate P.g z = ⊤
    · rw [hz]; exact le_top
    · have hb := (EReal.coe_toReal hz (phi_ne_bot _ _)).symm
      rw [ha, hb, ← EReal.coe_add]
      exact_mod_cast hreal z _ hb
  · by_cases hz : ConvexOptimization.fenchelConjugate P.g y = ⊤
    · have : P.eta x y = ⊥ := by
        unfold Problem.eta liftDen
        rw [hz]; simp
      rw [this, hetayp]
      simp
    · obtain ⟨he, hle⟩ := hety _ (EReal.coe_toReal hz (phi_ne_bot _ _)).symm
      rw [he, hetayp, ← EReal.coe_add]
      exact_mod_cast hle
  · rw [hetayp]
    have := le_phi P.g x yp
    rw [ha] at this
    have h2 : ⟪x, yp⟫_ℝ - P.g x ≤ a := by exact_mod_cast this
    exact_mod_cast (by linarith : ⟪x, yp⟫_ℝ - a ≤ P.g x)
  · intro hQ
    have hcond : P.zeta x ≠ ⊤ ∧ ConvexOptimization.fenchelConjugate P.g y ≠ ⊤ ∧
        0 < liftDen P.g x y := by
      by_contra hnc
      apply hQ
      unfold Problem.Q liftedRatio
      rw [if_neg hnc]
    obtain ⟨hz, hy, hpos⟩ := hcond
    obtain ⟨he, hle⟩ := hety _ (EReal.coe_toReal hy (phi_ne_bot _ _)).symm
    set b : ℝ := (ConvexOptimization.fenchelConjugate P.g y).toReal with hbdef
    have hpos' : 0 < ⟪x, y⟫_ℝ - b := by
      have : liftDen P.g x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) := he
      rw [this] at hpos
      exact_mod_cast hpos
    have hd : 0 ≤ ‖y - yp‖ ^ 2 / α := by positivity
    have hpos2 : 0 < ⟪x, yp⟫_ℝ - a := by linarith
    have hQyp : P.Q x yp ≠ ⊤ := by
      unfold Problem.Q liftedRatio
      rw [if_pos]
      · exact EReal.coe_ne_top _
      · refine ⟨hz, hyptop, ?_⟩
        have : liftDen P.g x yp = ((⟪x, yp⟫_ℝ - a : ℝ) : EReal) := hetayp
        rw [this]
        exact_mod_cast hpos2
    refine ⟨hQyp, ?_⟩
    intro c hc
    have hf : P.f x ≠ ⊤ := by
      intro hf
      apply hz
      unfold Problem.zeta
      rw [hf]; simp
    have hz0 := hzeta x hf
    have hzbot : P.zeta x ≠ ⊥ := by
      intro h; rw [h] at hz0; exact absurd hz0 (by simp)
    set z : ℝ := (P.zeta x).toReal with hzdef
    have hzc : P.zeta x = z := (EReal.coe_toReal hz hzbot).symm
    have hz0' : 0 ≤ z := by rw [hzc] at hz0; exact_mod_cast hz0
    have hQx : P.Q x y = ((z / (⟪x, y⟫_ℝ - b) : ℝ) : EReal) := by
      unfold Problem.Q liftedRatio
      rw [if_pos ⟨hz, hy, hpos⟩]
      have : liftDen P.g x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) := he
      rw [this, EReal.toReal_coe]
    rw [hQx] at hc
    have hc' : z / (⟪x, y⟫_ℝ - b) ≤ c := by exact_mod_cast hc
    have hzc2 : z ≤ c * (⟪x, y⟫_ℝ - b) := (div_le_iff₀ hpos').1 hc'
    have hc0 : 0 ≤ c := le_trans (div_nonneg hz0' hpos'.le) hc'
    rw [hzc, hetayp, ← EReal.coe_add, ← EReal.coe_mul]
    have h5 := mul_le_mul_of_nonneg_left (by linarith : ⟪x, y⟫_ℝ - b + ‖y - yp‖ ^ 2 / α ≤ ⟪x, yp⟫_ℝ - a) hc0
    have h6 : c / α * ‖y - yp‖ ^ 2 = c * (‖y - yp‖ ^ 2 / α) := by ring
    exact_mod_cast (by rw [h6]; nlinarith : z + c / α * ‖y - yp‖ ^ 2 ≤ c * (⟪x, yp⟫_ℝ - a))


lemma subg_iff {n : ℕ} (g : Vec n → ℝ) (z y : Vec n) :
    y ∈ ProxAlg.FixedPoint.subdifferential (fun w => (g w : EReal)) z ↔
      ∀ u, g z + ⟪y, u - z⟫_ℝ ≤ g u := by
  unfold ProxAlg.FixedPoint.subdifferential
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, h⟩ u
    have := h u
    rw [← EReal.coe_add] at this
    exact_mod_cast this
  · intro h
    refine ⟨EReal.coe_lt_top _, fun u => ?_⟩
    rw [← EReal.coe_add]
    exact_mod_cast h u

lemma subg_of_conj {n : ℕ} (g : Vec n → ℝ) (hg : ConvexOn ℝ Set.univ g) (yp w : Vec n) (a : ℝ)
    (ha : ConvexOptimization.fenchelConjugate g yp = a)
    (hsub : ∀ z, ConvexOptimization.fenchelConjugate g yp + ((⟪w, z - yp⟫_ℝ : ℝ) : EReal) ≤
      ConvexOptimization.fenchelConjugate g z) :
    ∀ u, g w + ⟪yp, u - w⟫_ℝ ≤ g u := by
  have hc : ContinuousOn g Set.univ := hg.continuousOn isOpen_univ
  have hl : LowerSemicontinuousOn g Set.univ := hc.lowerSemicontinuousOn
  have hw : g w ≤ ⟪w, yp⟫_ℝ - a := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨l, c, hlc, hlw⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ)
      (s := (Set.univ : Set (Vec n))) (φ := g) (x := w) (a := g w - ε) (Set.mem_univ _)
      (by linarith) isClosed_univ hl hg
    set yl : Vec n := (InnerProductSpace.toDual ℝ (Vec n)).symm l with hyl
    have hly : ∀ x, ⟪yl, x⟫_ℝ = l x := fun x => InnerProductSpace.toDual_symm_apply
    have h1 : ConvexOptimization.fenchelConjugate g yl ≤ ((-c : ℝ) : EReal) := by
      rw [phi_le_iff]
      intro x
      have h1 := hlc ⟨x, Set.mem_univ _⟩
      simp at h1
      rw [real_inner_comm, hly]
      linarith
    have h2 := hsub yl
    rw [ha] at h2
    have h3 : (((a + ⟪w, yl - yp⟫_ℝ : ℝ)) : EReal) ≤ ((-c : ℝ) : EReal) := by
      rw [EReal.coe_add]; exact h2.trans h1
    have h4 : a + ⟪w, yl - yp⟫_ℝ ≤ -c := by exact_mod_cast h3
    rw [inner_sub_right, real_inner_comm yl w, hly] at h4
    simp at hlw
    linarith
  intro u
  have h5 := le_phi g u yp
  rw [ha] at h5
  have h6 : ⟪u, yp⟫_ℝ - g u ≤ a := by exact_mod_cast h5
  rw [inner_sub_right, real_inner_comm u yp, real_inner_comm w yp]
  linarith

lemma Y_compact {n : ℕ} (g : Vec n → ℝ) (hg : ConvexOn ℝ Set.univ g) (K : Set (Vec n))
    (hK : IsCompact K) :
    IsCompact (⋃ z ∈ K, ProxAlg.FixedPoint.subdifferential (fun w => (g w : EReal)) z) := by
  have hc : Continuous g := by
    have := hg.continuousOn isOpen_univ
    exact continuousOn_univ.mp this
  have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hc.continuousOn
  have hbd : ∀ z ∈ K, ∀ y ∈ ProxAlg.FixedPoint.subdifferential (fun w => (g w : EReal)) z,
      ‖y‖ ≤ 2 * C := by
    intro z hz y hy
    rw [subg_iff] at hy
    by_cases h0 : y = 0
    · subst h0; simp
      have := hC z (Metric.self_subset_cthickening _ hz)
      have := (norm_nonneg _).trans this
      linarith
    have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
    set u : Vec n := z + ‖y‖⁻¹ • y with hu
    have hu' : u ∈ Metric.cthickening 1 K := by
      apply Metric.mem_cthickening_of_dist_le u z 1 K hz
      rw [hu, dist_eq_norm]
      simp [norm_smul, hn.ne']
    have h1 := hy u
    have h2 : ⟪y, u - z⟫_ℝ = ‖y‖ := by
      have : u - z = ‖y‖⁻¹ • y := by rw [hu]; abel
      rw [this, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [h2] at h1
    have h3 := hC u hu'
    have h4 := hC z (Metric.self_subset_cthickening _ hz)
    rw [Real.norm_eq_abs] at h3 h4
    have := (abs_le.1 h3).2
    have := (abs_le.1 h4).1
    linarith
  set G : Set (Vec n × Vec n) := {p | p.1 ∈ K ∧ p.2 ∈ Metric.closedBall (0 : Vec n) (2 * C) ∧
      ∀ u, g p.1 + ⟪p.2, u - p.1⟫_ℝ ≤ g u} with hG
  have hGc : IsCompact G := by
    have hcl : IsClosed G := by
      have h1 : IsClosed {p : Vec n × Vec n | p.1 ∈ K} := hK.isClosed.preimage continuous_fst
      have h2 : IsClosed {p : Vec n × Vec n | p.2 ∈ Metric.closedBall (0 : Vec n) (2 * C)} :=
        Metric.isClosed_closedBall.preimage continuous_snd
      have h3 : IsClosed {p : Vec n × Vec n | ∀ u, g p.1 + ⟪p.2, u - p.1⟫_ℝ ≤ g u} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const
      have := (h1.inter h2).inter h3
      convert this using 1
      ext p; simp [hG, and_assoc]
    refine IsCompact.of_isClosed_subset (hK.prod (isCompact_closedBall (0 : Vec n) (2 * C))) hcl ?_
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have : (⋃ z ∈ K, ProxAlg.FixedPoint.subdifferential (fun w => (g w : EReal)) z) = Prod.snd '' G := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨z, hz, hy⟩
      refine ⟨(z, y), ⟨hz, ?_, (subg_iff g z y).1 hy⟩, rfl⟩
      simpa using hbd z hz y hy
    · rintro ⟨⟨z, y'⟩, ⟨hz, -, h⟩, rfl⟩
      exact ⟨z, hz, (subg_iff g z y').2 h⟩
  rw [this]
  exact hGc.image continuous_snd

lemma Xlow_compact {n N : ℕ} (P : Problem n N) (x0 : Vec n) (hc : IsCompact (P.levelX x0))
    (hne : (P.levelX x0).Nonempty) (gbar αlo : ℝ) :
    IsCompact (P.Xlow x0 gbar αlo) := by
  set r : ℝ := Real.sqrt (gbar / αlo) with hr
  have hcl : IsClosed (P.Xlow x0 gbar αlo) :=
    isClosed_le ((Metric.continuous_infDist_pt _).pow 2) continuous_const
  have hsub : P.Xlow x0 gbar αlo ⊆ Metric.cthickening r (P.levelX x0) := by
    intro z hz
    obtain ⟨y, hy, hd⟩ := hc.exists_infDist_eq_dist hne z
    have h1 : dist z y ≤ r := by
      rw [hr]
      apply Real.le_sqrt_of_sq_le
      have := hz
      unfold Problem.Xlow at this
      simp only [Set.mem_setOf_eq] at this
      rw [hd] at this
      exact this
    exact Metric.mem_cthickening_of_dist_le z y r _ hy h1
  exact IsCompact.of_isClosed_subset hc.cthickening hcl hsub

theorem main44 {n N : ℕ} (P : Problem n N) (hA1 : Assumption1 P) (x0 : Vec n)
    (hx0 : P.F x0 ≠ ⊤) (hA2 : IsCompact (P.levelX x0)) (gbar : ℝ) (hgbar : 0 < gbar)
    (hgX : ∀ z ∈ P.levelX x0, P.g z ≤ gbar) (x y : Vec n) (hx : x ∈ P.levelX x0)
    (hxy : P.Q x y ≠ ⊤) (αlo : ℝ) (hαlo : 0 < αlo) :
    (∀ α : ℝ, αlo ≤ α →
      ∀ yp ∈ proxSet α (ConvexOptimization.fenchelConjugate P.g) (y + α • x),
        yp ∈ P.setY x0 gbar αlo) ∧
    IsCompact (P.setY x0 gbar αlo) := by
  have hconv : ConvexOn ℝ Set.univ P.g := by
    obtain ⟨-, -, -, -, -, -, hconv, -, -⟩ := hA1
    exact hconv
  have hx0m : x0 ∈ P.levelX x0 := by
    show P.F x0 ≤ P.F x0
    exact le_refl _
  refine ⟨?_, ?_⟩
  · intro α hα yp hyp
    have hαpos : 0 < α := lt_of_lt_of_le hαlo hα
    obtain ⟨hsg, ⟨hE1, hE2⟩, -⟩ := main P hA1 x y α hαpos yp hyp
    set w : Vec n := α⁻¹ • (y - yp) + x with hw
    have hlt := hsg.1
    have ha0 := phi_ne_bot P.g yp
    set a : ℝ := (ConvexOptimization.fenchelConjugate P.g yp).toReal with hadef
    have ha : ConvexOptimization.fenchelConjugate P.g yp = a :=
      (EReal.coe_toReal hlt.ne ha0).symm
    have hgw : ∀ u, P.g w + ⟪yp, u - w⟫_ℝ ≤ P.g u :=
      subg_of_conj P.g hconv yp w a ha hsg.2
    have hmem : yp ∈ ProxAlg.FixedPoint.subdifferential (fun w => (P.g w : EReal)) w :=
      (subg_iff P.g w yp).2 hgw
    -- positivity of eta x y
    have hcond : ConvexOptimization.fenchelConjugate P.g y ≠ ⊤ ∧ 0 < liftDen P.g x y := by
      by_contra hnc
      apply hxy
      unfold Problem.Q liftedRatio
      rw [if_neg]
      rintro ⟨-, h2, h3⟩
      exact hnc ⟨h2, h3⟩
    obtain ⟨hy, hpos⟩ := hcond
    set b : ℝ := (ConvexOptimization.fenchelConjugate P.g y).toReal with hbdef
    have hb : ConvexOptimization.fenchelConjugate P.g y = b :=
      (EReal.coe_toReal hy (phi_ne_bot _ _)).symm
    have he : P.eta x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) := by
      unfold Problem.eta liftDen; rw [hb, EReal.coe_sub]
    have hpos' : 0 < ⟪x, y⟫_ℝ - b := by
      have : liftDen P.g x y = ((⟪x, y⟫_ℝ - b : ℝ) : EReal) := he
      rw [this] at hpos
      exact_mod_cast hpos
    have hE : P.eta x y + ((‖y - yp‖ ^ 2 / α : ℝ) : EReal) ≤ (P.g x : EReal) := hE1.trans hE2
    rw [he, ← EReal.coe_add] at hE
    have hE' : ⟪x, y⟫_ℝ - b + ‖y - yp‖ ^ 2 / α ≤ P.g x := by exact_mod_cast hE
    have ht : ‖y - yp‖ ^ 2 / α ≤ gbar := by
      have := hgX x hx
      linarith
    have hdist : ‖w - x‖ ^ 2 ≤ gbar / αlo := by
      have : w - x = α⁻¹ • (y - yp) := by rw [hw]; abel
      rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h1 : α⁻¹ ^ 2 * ‖y - yp‖ ^ 2 = (‖y - yp‖ ^ 2 / α) / α := by
        field_simp
      rw [h1]
      calc (‖y - yp‖ ^ 2 / α) / α ≤ gbar / α :=
            div_le_div_of_nonneg_right ht hαpos.le
        _ ≤ gbar / αlo := div_le_div_of_nonneg_left hgbar.le hαlo hα
    have hX : w ∈ P.Xlow x0 gbar αlo := by
      unfold Problem.Xlow
      show Metric.infDist w (P.levelX x0) ^ 2 ≤ gbar / αlo
      have h1 : Metric.infDist w (P.levelX x0) ≤ dist w x := Metric.infDist_le_dist_of_mem hx
      have h2 : Metric.infDist w (P.levelX x0) ^ 2 ≤ dist w x ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg h1 2
      rw [dist_eq_norm] at h2
      exact h2.trans hdist
    unfold Problem.setY
    exact Set.mem_biUnion hX hmem
  · exact Y_compact P.g hconv _ (Xlow_compact P x0 hA2 ⟨x0, hx0m⟩ gbar αlo)

end FracMPGA

theorem solution {n N : ℕ} (P : FracMPGA.Problem n N) (hA1 : FracMPGA.Assumption1 P)
    (x0 : FracMPGA.Vec n)
    (hx0 : P.F x0 ≠ ⊤) (hA2 : IsCompact (P.levelX x0)) (gbar : ℝ) (hgbar : 0 < gbar)
    (hgX : ∀ z ∈ P.levelX x0, P.g z ≤ gbar) (x y : FracMPGA.Vec n) (hx : x ∈ P.levelX x0)
    (hxy : P.Q x y ≠ ⊤) (αlo : ℝ) (hαlo : 0 < αlo) :
    (∀ α : ℝ, αlo ≤ α →
      ∀ yp ∈ FracMPGA.proxSet α (ConvexOptimization.fenchelConjugate P.g) (y + α • x),
        yp ∈ P.setY x0 gbar αlo) ∧
    IsCompact (P.setY x0 gbar αlo) :=
  FracMPGA.main44 P hA1 x0 hx0 hA2 gbar hgbar hgX x y hx hxy αlo hαlo
