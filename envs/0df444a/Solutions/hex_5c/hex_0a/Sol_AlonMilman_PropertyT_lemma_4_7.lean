-- Prove2me | solution 1 for AlonMilman.PropertyT.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:45:35.034012+00:00
-- url     : https://prove2.me/submissions/02fe6872-0a7b-4073-bdf3-29a7b728e6e4

import Mathlib
import Definitions.hex_e1.hex_40.Def_AlonMilman_PropertyT_EssentiallyNontrivial
import Definitions.hex_2c.hex_0a.Def_AlonMilman_PropertyT_HasPropertyT

open AlonMilman.PropertyT

open scoped InnerProductSpace
open RCLike

namespace P2M_5c0af012

variable {H : Type} [Group H]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem orthoProj (y : V) (hy : ‖y‖ = 1) (z : V) :
    inner ℂ (z - (inner ℂ y z) • y) y = (0 : ℂ) := by
  simp [inner_smul_left, inner_self_eq_norm_sq_to_K, hy]

theorem pyth (y : V) (hy : ‖y‖ = 1) (z : V) :
    ‖z - (inner ℂ y z) • y‖ ^ 2 = ‖z‖ ^ 2 - ‖(inner ℂ y z : ℂ)‖ ^ 2 := by
  have hperp : inner ℂ (z - (inner ℂ y z) • y) ((inner ℂ y z) • y) = (0 : ℂ) := by
    rw [inner_smul_right, orthoProj y hy z, mul_zero]
  have hsum : z = (z - (inner ℂ y z) • y) + (inner ℂ y z) • y := by abel
  have key := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (z - (inner ℂ y z) • y) ((inner ℂ y z) • y) hperp
  rw [← hsum, norm_smul, hy, mul_one] at key
  simp only [pow_two]
  linarith [key]

theorem min_proj (y : V) (hy : ‖y‖ = 1) (z : V) (c : ℂ) :
    ‖z - (inner ℂ y z) • y‖ ≤ ‖z - c • y‖ := by
  have hdecomp : z - c • y = (z - (inner ℂ y z) • y) + ((inner ℂ y z) - c) • y := by
    rw [sub_smul]; abel
  have hperp : inner ℂ (z - (inner ℂ y z) • y) (((inner ℂ y z) - c) • y) = (0 : ℂ) := by
    rw [inner_smul_right, orthoProj y hy z, mul_zero]
  have key : ‖z - c • y‖ ^ 2
      = ‖z - (inner ℂ y z) • y‖ ^ 2 + ‖((inner ℂ y z) - c) • y‖ ^ 2 := by
    rw [hdecomp]; simp only [pow_two]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
  have h1 : ‖z - (inner ℂ y z) • y‖ ^ 2 ≤ ‖z - c • y‖ ^ 2 := by
    rw [key]; nlinarith [sq_nonneg ‖((inner ℂ y z) - c) • y‖]
  have hsqrt := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

theorem isom (u : unitary (V →L[ℂ] V)) (x : V) : ‖(u : V →L[ℂ] V) x‖ = ‖x‖ :=
  Unitary.norm_map u x

theorem coeff_inv (y : V) (u : unitary (V →L[ℂ] V)) :
    ‖(inner ℂ ((↑(u⁻¹) : V →L[ℂ] V) y) y : ℂ)‖ = ‖(inner ℂ ((u : V →L[ℂ] V) y) y : ℂ)‖ := by
  have hcoe : (↑(u⁻¹) : V →L[ℂ] V) = star (↑u : V →L[ℂ] V) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  rw [hcoe, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm, RCLike.norm_conj]

noncomputable def dev (π : H →* unitary (V →L[ℂ] V)) (y : V) (g : H) : ℝ :=
  ‖(↑(π g) : V →L[ℂ] V) y - (inner ℂ y ((↑(π g) : V →L[ℂ] V) y)) • y‖

theorem dev_def (π : H →* unitary (V →L[ℂ] V)) (y : V) (g : H) :
    dev π y g = ‖(↑(π g) : V →L[ℂ] V) y - (inner ℂ y ((↑(π g) : V →L[ℂ] V) y)) • y‖ := rfl

theorem dev_sq (π : H →* unitary (V →L[ℂ] V)) (y : V) (hy : ‖y‖ = 1) (g : H) :
    dev π y g ^ 2 = 1 - ‖(inner ℂ ((↑(π g) : V →L[ℂ] V) y) y : ℂ)‖ ^ 2 := by
  rw [dev_def, pyth y hy ((↑(π g) : V →L[ℂ] V) y), isom (π g) y, hy, one_pow,
    ← inner_conj_symm ((↑(π g) : V →L[ℂ] V) y) y, RCLike.norm_conj]

theorem dev_one (π : H →* unitary (V →L[ℂ] V)) (y : V) (hy : ‖y‖ = 1) : dev π y 1 = 0 := by
  rw [dev_def, map_one]
  simp [OneMemClass.coe_one, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hy]

theorem dev_mul (π : H →* unitary (V →L[ℂ] V)) (y : V) (hy : ‖y‖ = 1) (a b : H) :
    dev π y (a * b) ≤ dev π y a + dev π y b := by
  have hzab : (↑(π (a * b)) : V →L[ℂ] V) y = (↑(π a) : V →L[ℂ] V) ((↑(π b) : V →L[ℂ] V) y) := by
    rw [map_mul, Submonoid.coe_mul, ContinuousLinearMap.mul_apply]
  have hid : (↑(π (a * b)) : V →L[ℂ] V) y
        - ((inner ℂ y ((↑(π a) : V →L[ℂ] V) y)) * (inner ℂ y ((↑(π b) : V →L[ℂ] V) y))) • y
      = (inner ℂ y ((↑(π b) : V →L[ℂ] V) y))
          • ((↑(π a) : V →L[ℂ] V) y - (inner ℂ y ((↑(π a) : V →L[ℂ] V) y)) • y)
        + (↑(π a) : V →L[ℂ] V)
            ((↑(π b) : V →L[ℂ] V) y - (inner ℂ y ((↑(π b) : V →L[ℂ] V) y)) • y) := by
    rw [hzab, map_sub, map_smul]
    module
  have hmin : dev π y (a * b)
      ≤ ‖(↑(π (a * b)) : V →L[ℂ] V) y
          - ((inner ℂ y ((↑(π a) : V →L[ℂ] V) y)) * (inner ℂ y ((↑(π b) : V →L[ℂ] V) y))) • y‖ :=
    min_proj y hy ((↑(π (a * b)) : V →L[ℂ] V) y) _
  rw [hid] at hmin
  have hcbnorm : ‖(inner ℂ y ((↑(π b) : V →L[ℂ] V) y) : ℂ)‖ ≤ 1 := by
    calc ‖(inner ℂ y ((↑(π b) : V →L[ℂ] V) y) : ℂ)‖
        ≤ ‖y‖ * ‖(↑(π b) : V →L[ℂ] V) y‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hy, isom (π b) y, hy]; ring
  calc dev π y (a * b)
      ≤ ‖(inner ℂ y ((↑(π b) : V →L[ℂ] V) y))
            • ((↑(π a) : V →L[ℂ] V) y - (inner ℂ y ((↑(π a) : V →L[ℂ] V) y)) • y)‖
          + ‖(↑(π a) : V →L[ℂ] V)
              ((↑(π b) : V →L[ℂ] V) y - (inner ℂ y ((↑(π b) : V →L[ℂ] V) y)) • y)‖ :=
        le_trans hmin (norm_add_le _ _)
    _ = ‖(inner ℂ y ((↑(π b) : V →L[ℂ] V) y) : ℂ)‖
          * ‖(↑(π a) : V →L[ℂ] V) y - (inner ℂ y ((↑(π a) : V →L[ℂ] V) y)) • y‖
        + ‖(↑(π b) : V →L[ℂ] V) y - (inner ℂ y ((↑(π b) : V →L[ℂ] V) y)) • y‖ := by
        rw [norm_smul, Unitary.norm_map (π a)]
    _ ≤ 1 * ‖(↑(π a) : V →L[ℂ] V) y - (inner ℂ y ((↑(π a) : V →L[ℂ] V) y)) • y‖
        + ‖(↑(π b) : V →L[ℂ] V) y - (inner ℂ y ((↑(π b) : V →L[ℂ] V) y)) • y‖ := by
        gcongr
    _ = dev π y a + dev π y b := by rw [dev_def, dev_def]; ring

theorem dev_inv (π : H →* unitary (V →L[ℂ] V)) (y : V) (hy : ‖y‖ = 1) (g : H) :
    dev π y g⁻¹ = dev π y g := by
  have hcn : ‖(inner ℂ ((↑(π g⁻¹) : V →L[ℂ] V) y) y : ℂ)‖
      = ‖(inner ℂ ((↑(π g) : V →L[ℂ] V) y) y : ℂ)‖ := by
    rw [map_inv]; exact coeff_inv y (π g)
  have hsq : dev π y g⁻¹ ^ 2 = dev π y g ^ 2 := by
    rw [dev_sq π y hy g⁻¹, dev_sq π y hy g, hcn]
  have hnn1 : (0:ℝ) ≤ dev π y g⁻¹ := norm_nonneg _
  have hnn2 : (0:ℝ) ≤ dev π y g := norm_nonneg _
  have hh := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq hnn1, Real.sqrt_sq hnn2] at hh

theorem dev_word (π : H →* unitary (V →L[ℂ] V)) (y : V) (hy : ‖y‖ = 1) (D : ℝ) :
    ∀ (l : List H), (∀ a ∈ l, dev π y a ≤ D) → dev π y l.prod ≤ l.length * D := by
  intro l
  induction l with
  | nil => intro _; rw [List.prod_nil, dev_one π y hy]; simp
  | cons a t ih =>
    intro h
    have ha : dev π y a ≤ D := h a (List.mem_cons.mpr (Or.inl rfl))
    have ht : dev π y t.prod ≤ (t.length : ℝ) * D :=
      ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
    calc dev π y (a :: t).prod = dev π y (a * t.prod) := by rw [List.prod_cons]
      _ ≤ dev π y a + dev π y t.prod := dev_mul π y hy a t.prod
      _ ≤ D + (t.length : ℝ) * D := by linarith
      _ = ((a :: t).length : ℝ) * D := by rw [List.length_cons]; push_cast; ring

end P2M_5c0af012

theorem solution {H : Type} [Group H] (hH : HasPropertyT H) (S : Set H)
    (hS : Subgroup.closure S = ⊤) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (π : H →* unitary (V →L[ℂ] V)), EssentiallyNontrivial π →
        ∀ y : V, ‖y‖ = 1 → ∃ s ∈ S, ‖inner ℂ ((π s : V →L[ℂ] V) y) y‖ < 1 - ε := by
  obtain ⟨ε₀, hε₀pos, K, hK⟩ := hH
  have hword : ∀ k : H, ∃ l : List H, (∀ a ∈ l, a ∈ S ∨ a⁻¹ ∈ S) ∧ l.prod = k := by
    intro k
    have hmemSub : k ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top k
    have hmem : k ∈ Submonoid.closure (S ∪ S⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid]; exact hmemSub
    obtain ⟨l, hl, hlp⟩ := Submonoid.exists_list_of_mem_closure hmem
    refine ⟨l, fun a ha => ?_, hlp⟩
    rcases hl a ha with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_inv.mp h)
  choose w hw using hword
  set L : ℕ := K.sup (fun k => (w k).length) with hLdef
  set ε₁ : ℝ := min ε₀ (1 / 2) with hε₁def
  have hε₁pos : 0 < ε₁ := lt_min hε₀pos (by norm_num)
  have hε₁le : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁le0 : ε₁ ≤ ε₀ := min_le_left _ _
  set ε : ℝ := ε₁ / (2 * ((L : ℝ) + 1) ^ 2) with hεdef
  have hden : (0 : ℝ) < 2 * ((L : ℝ) + 1) ^ 2 := by positivity
  have hne : (2 * ((L : ℝ) + 1) ^ 2) ≠ 0 := ne_of_gt hden
  have hεpos : 0 < ε := by rw [hεdef]; exact div_pos hε₁pos hden
  have hεle1 : ε ≤ 1 := by
    rw [hεdef, div_le_one hden]
    nlinarith [hε₁le, Nat.cast_nonneg (α := ℝ) L,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) L)]
  have hεrel : ε * (2 * ((L : ℝ) + 1) ^ 2) = ε₁ := by rw [hεdef]; exact div_mul_cancel₀ ε₁ hne
  have hεsmall : (L : ℝ) ^ 2 * (2 * ε) ≤ ε₁ := by
    rw [← hεrel]
    have hLR : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith [hεpos, hLR, mul_nonneg hεpos.le hLR]
  refine ⟨ε, hεpos, ?_⟩
  intro V _ _ _ π hπ y hy
  by_contra hcon
  push_neg at hcon
  have gbound : ∀ g : H, 1 - ε ≤ ‖(inner ℂ ((↑(π g) : V →L[ℂ] V) y) y : ℂ)‖ →
      P2M_5c0af012.dev π y g ≤ Real.sqrt (2 * ε) := by
    intro g hg
    have hcnn : 0 ≤ ‖(inner ℂ ((↑(π g) : V →L[ℂ] V) y) y : ℂ)‖ := norm_nonneg _
    have h01 : (0 : ℝ) ≤ 1 - ε := by linarith [hεle1]
    have hdev2 : P2M_5c0af012.dev π y g ^ 2 ≤ 2 * ε := by
      rw [P2M_5c0af012.dev_sq π y hy g]
      nlinarith [hg, hcnn, h01, sq_nonneg ε]
    have hdevnn : 0 ≤ P2M_5c0af012.dev π y g := norm_nonneg _
    calc P2M_5c0af012.dev π y g
        = Real.sqrt (P2M_5c0af012.dev π y g ^ 2) := (Real.sqrt_sq hdevnn).symm
      _ ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt hdev2
  have hgenbound : ∀ k : H, ∀ a ∈ w k, P2M_5c0af012.dev π y a ≤ Real.sqrt (2 * ε) := by
    intro k a ha
    rcases (hw k).1 a ha with haS | hainvS
    · exact gbound a (hcon a haS)
    · rw [← P2M_5c0af012.dev_inv π y hy a]
      exact gbound a⁻¹ (hcon a⁻¹ hainvS)
  have hkey : ∀ k ∈ K, 1 - ε₁ ≤ ‖(inner ℂ ((↑(π k) : V →L[ℂ] V) y) y : ℂ)‖ := by
    intro k hk
    have hdevk : P2M_5c0af012.dev π y k ≤ (L : ℝ) * Real.sqrt (2 * ε) := by
      have h1 := P2M_5c0af012.dev_word π y hy (Real.sqrt (2 * ε)) (w k) (hgenbound k)
      rw [(hw k).2] at h1
      have h2 : ((w k).length : ℝ) ≤ (L : ℝ) := by
        have hle := Finset.le_sup (f := fun k => (w k).length) hk
        rw [hLdef]; exact_mod_cast hle
      calc P2M_5c0af012.dev π y k ≤ ((w k).length : ℝ) * Real.sqrt (2 * ε) := h1
        _ ≤ (L : ℝ) * Real.sqrt (2 * ε) := by
            exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have hcnn : 0 ≤ ‖(inner ℂ ((↑(π k) : V →L[ℂ] V) y) y : ℂ)‖ := norm_nonneg _
    have hdevnn : 0 ≤ P2M_5c0af012.dev π y k := norm_nonneg _
    have hsqrtsq : Real.sqrt (2 * ε) ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
    have hdevk2 : P2M_5c0af012.dev π y k ^ 2 ≤ (L : ℝ) ^ 2 * (2 * ε) := by
      calc P2M_5c0af012.dev π y k ^ 2 ≤ ((L : ℝ) * Real.sqrt (2 * ε)) ^ 2 :=
            pow_le_pow_left₀ hdevnn hdevk 2
        _ = (L : ℝ) ^ 2 * (2 * ε) := by rw [mul_pow, hsqrtsq]
    have hdevsq := P2M_5c0af012.dev_sq π y hy k
    have hcsq : (1 - ε₁) ≤ ‖(inner ℂ ((↑(π k) : V →L[ℂ] V) y) y : ℂ)‖ ^ 2 := by
      linarith [hdevsq, hdevk2, hεsmall]
    have hle2 : (1 - ε₁) ^ 2 ≤ 1 - ε₁ := by nlinarith [hε₁pos, hε₁le]
    have h01 : (0 : ℝ) ≤ 1 - ε₁ := by linarith [hε₁le]
    have h4 : (1 - ε₁) ^ 2 ≤ ‖(inner ℂ ((↑(π k) : V →L[ℂ] V) y) y : ℂ)‖ ^ 2 := le_trans hle2 hcsq
    have h5 := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq h01, Real.sqrt_sq hcnn] at h5
  obtain ⟨h, hhK, hhlt⟩ := hK V π hπ y hy
  have hge := hkey h hhK
  have hlt : ‖(inner ℂ ((↑(π h) : V →L[ℂ] V) y) y : ℂ)‖ < 1 - ε₁ :=
    lt_of_lt_of_le hhlt (by linarith [hε₁le0])
  linarith [hge, hlt]
