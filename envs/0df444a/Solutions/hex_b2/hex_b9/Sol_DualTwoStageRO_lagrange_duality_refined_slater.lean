-- Prove2me | solution 1 for DualTwoStageRO.lagrange_duality_refined_slater
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:43:11.278022+00:00
-- url     : https://prove2.me/submissions/bc18537f-1993-4e73-8f9a-ce297fdcac48

import Mathlib
import Definitions.hex_76.hex_c3.Def_DualTwoStageRO_IsAffineFun
import Theorems.hex_2c.hex_d7.Thm_DualTwoStageRO_lp_duality_polyhedron

open DualTwoStageRO Matrix

private lemma isOpen_strictEpigraph {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) :
    IsOpen {p : (Fin n → ℝ) × ℝ | ψ p.1 < p.2} := by
  rw [Metric.isOpen_iff]
  rintro ⟨y0, t0⟩ hlt
  change ψ y0 < t0 at hlt
  let M : ℝ := ∑ j : Fin n,
    (max (ψ (y0 + Pi.single j 1) - ψ y0) 0 + max (ψ (y0 - Pi.single j 1) - ψ y0) 0)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  let ε : ℝ := (t0 - ψ y0) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let δ : ℝ := min (1 / ((n : ℝ) + 1)) (min (ε / (M + 1)) ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨y, t⟩ hdist
  change ψ y < t
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
  have hdy : ∀ j : Fin n, |y j - y0 j| < δ := by
    intro j
    have hj : dist (y j) (y0 j) ≤ dist y y0 := dist_le_pi_dist y y0 j
    rw [Real.dist_eq] at hj
    linarith [hdist.1]
  have hdt : |t - t0| < δ := by
    rw [← Real.dist_eq]
    exact hdist.2
  let α : Fin n → ℝ := fun j => max (y j - y0 j) 0
  let β : Fin n → ℝ := fun j => max (-(y j - y0 j)) 0
  have hα : ∀ j, 0 ≤ α j := fun j => le_max_right _ _
  have hβ : ∀ j, 0 ≤ β j := fun j => le_max_right _ _
  have hαβ_sub : ∀ j, α j - β j = y j - y0 j := by
    intro j
    dsimp [α, β]
    rcases le_total (y j - y0 j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hαβ_add : ∀ j, α j + β j = |y j - y0 j| := by
    intro j
    dsimp [α, β]
    rcases le_total (y j - y0 j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  have hsum_le : ∑ j : Fin n, (α j + β j) ≤ 1 := by
    have h1 : ∑ j : Fin n, (α j + β j) ≤ ∑ _j : Fin n, δ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hαβ_add]
      exact le_of_lt (hdy j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hδ1 : δ ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul : (n : ℝ) * δ ≤ (n : ℝ) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hδ1 hn
    have hlt1 : (n : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  let w0 : ℝ := 1 - ∑ j : Fin n, (α j + β j)
  have hw0 : 0 ≤ w0 := by dsimp [w0]; linarith
  let w : Option (Fin n ⊕ Fin n) → ℝ := fun o =>
    match o with
    | none => w0
    | some (Sum.inl j) => α j
    | some (Sum.inr j) => β j
  let pts : Option (Fin n ⊕ Fin n) → (Fin n → ℝ) := fun o =>
    match o with
    | none => y0
    | some (Sum.inl j) => y0 + Pi.single j 1
    | some (Sum.inr j) => y0 - Pi.single j 1
  have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin n ⊕ Fin n))), 0 ≤ w o := by
    rintro (_ | (j | j)) _
    · exact hw0
    · exact hα j
    · exact hβ j
  have hw_sum : ∑ o : Option (Fin n ⊕ Fin n), w o = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [w, w0]
    rw [Finset.sum_add_distrib]
    ring
  have hpts_sum : ∑ o : Option (Fin n ⊕ Fin n), w o • pts o = y := by
    ext k
    rw [Finset.sum_apply, Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [w, pts]
    have h1 : ∑ j : Fin n, α j * (y0 k + (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
        (∑ j : Fin n, α j) * y0 k + α k := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h2 : ∑ j : Fin n, β j * (y0 k - (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
        (∑ j : Fin n, β j) * y0 k - β k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h1, h2]
    have hsub := hαβ_sub k
    have hws : w0 + ∑ j : Fin n, α j + ∑ j : Fin n, β j = 1 := by
      dsimp [w0]; rw [Finset.sum_add_distrib]; ring
    linear_combination y0 k * hws + hsub
  have hjensen : ψ y ≤ ∑ o : Option (Fin n ⊕ Fin n), w o * ψ (pts o) := by
    rw [← hpts_sum]
    simpa [smul_eq_mul] using hψ.map_sum_le hw_nonneg hw_sum (fun _ _ => Set.mem_univ _)
  have hsum_eval : ∑ o : Option (Fin n ⊕ Fin n), w o * ψ (pts o) =
      ψ y0 + ∑ j : Fin n,
        (α j * (ψ (y0 + Pi.single j 1) - ψ y0) + β j * (ψ (y0 - Pi.single j 1) - ψ y0)) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [w, pts]
    have hws : w0 = 1 - ∑ j : Fin n, α j - ∑ j : Fin n, β j := by
      dsimp [w0]; rw [Finset.sum_add_distrib]; ring
    rw [hws]
    simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hbound : ∑ j : Fin n,
      (α j * (ψ (y0 + Pi.single j 1) - ψ y0) + β j * (ψ (y0 - Pi.single j 1) - ψ y0)) ≤ δ * M := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hα_le : α j ≤ δ := by
      have := hdy j; rw [← hαβ_add j] at this; linarith [hβ j]
    have hβ_le : β j ≤ δ := by
      have := hdy j; rw [← hαβ_add j] at this; linarith [hα j]
    have h1 : α j * (ψ (y0 + Pi.single j 1) - ψ y0) ≤ δ * max (ψ (y0 + Pi.single j 1) - ψ y0) 0 := by
      calc α j * (ψ (y0 + Pi.single j 1) - ψ y0)
          ≤ α j * max (ψ (y0 + Pi.single j 1) - ψ y0) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hα j)
        _ ≤ δ * max (ψ (y0 + Pi.single j 1) - ψ y0) 0 :=
            mul_le_mul_of_nonneg_right hα_le (le_max_right _ _)
    have h2 : β j * (ψ (y0 - Pi.single j 1) - ψ y0) ≤ δ * max (ψ (y0 - Pi.single j 1) - ψ y0) 0 := by
      calc β j * (ψ (y0 - Pi.single j 1) - ψ y0)
          ≤ β j * max (ψ (y0 - Pi.single j 1) - ψ y0) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hβ j)
        _ ≤ δ * max (ψ (y0 - Pi.single j 1) - ψ y0) 0 :=
            mul_le_mul_of_nonneg_right hβ_le (le_max_right _ _)
    linarith
  have hδM : δ * M < ε := by
    have hδ2 : δ ≤ ε / (M + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc δ * M ≤ (ε / (M + 1)) * M := mul_le_mul_of_nonneg_right hδ2 hM
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hδ3 : δ ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht_gt : t0 - ε < t := by
    have := (abs_lt.mp hdt).1
    linarith
  have hε_eq : ψ y0 + ε = t0 - ε := by dsimp [ε]; ring
  linarith

private lemma stepA_nonlinear_slater {n m : ℕ}
    {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {ht : Fin m → (Fin n → ℝ) → ℝ} (hht : ∀ i, ConvexOn ℝ Set.univ (ht i))
    {ybar : Fin n → ℝ} (hybar : ybar ∈ P) (hstrict : ∀ i, ht i ybar < 0)
    {p0 : ℝ} (hp0 : ∀ y ∈ P, (∀ i, ht i y < 0) → p0 ≤ φ y) :
    ∃ ν : Fin m → ℝ, 0 ≤ ν ∧ ∀ y ∈ P, p0 ≤ φ y + ∑ i, ν i * ht i y := by
  let A : Set ((Fin m → ℝ) × ℝ) :=
    {q | ∃ y ∈ P, (∀ i, ht i y < q.1 i) ∧ φ y < q.2}
  have hA_conv : Convex ℝ A := by
    rintro ⟨u1, t1⟩ ⟨y1, hy1P, hy1h, hy1φ⟩ ⟨u2, t2⟩ ⟨y2, hy2P, hy2h, hy2φ⟩ a b ha hb hab
    refine ⟨a • y1 + b • y2, hP hy1P hy2P ha hb hab, ?_, ?_⟩
    · intro i
      have hci := (hht i).2 (Set.mem_univ y1) (Set.mem_univ y2) ha hb hab
      simp only [smul_eq_mul, Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply] at hci ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_mul, one_mul, zero_add] at hci ⊢; linarith [hy2h i]
      · have h1 : a * ht i y1 < a * u1 i := mul_lt_mul_of_pos_left (hy1h i) ha'
        have h2 : b * ht i y2 ≤ b * u2 i := mul_le_mul_of_nonneg_left (le_of_lt (hy2h i)) hb
        linarith
    · have hcφ := hφ.2 (Set.mem_univ y1) (Set.mem_univ y2) ha hb hab
      simp only [smul_eq_mul, Prod.smul_snd, Prod.snd_add] at hcφ ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simp only [zero_mul, one_mul, zero_add] at hcφ ⊢; linarith
      · have h1 : a * φ y1 < a * t1 := mul_lt_mul_of_pos_left hy1φ ha'
        have h2 : b * φ y2 ≤ b * t2 := mul_le_mul_of_nonneg_left (le_of_lt hy2φ) hb
        linarith
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨u, t⟩ ⟨y, hyP, hyh, hyφ⟩
    refine ⟨{u' : Fin m → ℝ | ∀ i, ht i y < u' i} ×ˢ Set.Ioi (φ y), ?_, ?_, ⟨hyh, hyφ⟩⟩
    · rintro ⟨u', t'⟩ ⟨hu', ht'⟩
      exact ⟨y, hyP, hu', ht'⟩
    · refine IsOpen.prod ?_ isOpen_Ioi
      have : {u' : Fin m → ℝ | ∀ i, ht i y < u' i} =
          ⋂ i : Fin m, (fun u' : Fin m → ℝ => u' i) ⁻¹' Set.Ioi (ht i y) := by
        ext u'; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  have h0_not_mem : ((0 : Fin m → ℝ), p0) ∉ A := by
    rintro ⟨y, hyP, hyh, hyφ⟩
    exact not_lt_of_ge (hp0 y hyP hyh) hyφ
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hA_conv hA_open h0_not_mem
  let a : Fin m → ℝ := fun i => f (Pi.single i 1, 0)
  let lam : ℝ := f (0, 1)
  have hf_eq : ∀ (u : Fin m → ℝ) (t : ℝ), f (u, t) = ∑ i, a i * u i + lam * t := by
    intro u t
    have hdecomp : (u, t) =
        ∑ i : Fin m, u i • ((Pi.single i (1 : ℝ) : Fin m → ℝ), (0 : ℝ)) +
        t • ((0 : Fin m → ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · ext j
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Finset.sum_apply, Pi.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul, mul_comm (u _), mul_comm t]
    rfl
  have hf_lt : ∀ q ∈ A, lam * p0 < ∑ i, a i * q.1 i + lam * q.2 := by
    intro q hq
    have h := hf q hq
    rw [hf_eq 0 p0, hf_eq q.1 q.2] at h
    simpa using h
  have ha_nonneg : ∀ i, 0 ≤ a i := by
    intro i
    by_contra hneg
    push Not at hneg
    let u0 : Fin m → ℝ := fun j => ht j ybar + 1
    let t0 : ℝ := φ ybar + 1
    let C : ℝ := ∑ j, a j * u0 j + lam * t0 - lam * p0
    let R : ℝ := max (C / (-a i) + 1) 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let e_i : Fin m → ℝ := Pi.single i (1 : ℝ)
    have hmem : (u0 + R • e_i, t0) ∈ A := by
      refine ⟨ybar, hybar, fun j => ?_, by dsimp [t0]; linarith⟩
      simp only [u0, e_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs
      · linarith
      · linarith
    have hlt := hf_lt _ hmem
    have hsum : ∑ j, a j * (u0 + R • e_i) j = ∑ j, a j * u0 j + R * a i := by
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [e_i]; ring
      · intro j _ hji; simp [e_i, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hlt
    have hR1 : C / (-a i) + 1 ≤ R := le_max_left _ _
    have hpos : 0 < -a i := by linarith
    have hmul : C + (-a i) ≤ R * (-a i) := by
      have := mul_le_mul_of_nonneg_right hR1 (le_of_lt hpos)
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul] at this
      exact this
    dsimp [C] at hmul
    linarith
  have hlam_pos : 0 < lam := by
    have hmem : ((0 : Fin m → ℝ), φ ybar + 1) ∈ A :=
      ⟨ybar, hybar, hstrict, by linarith⟩
    have hlt := hf_lt _ hmem
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hlt
    have hlam_nonneg : 0 ≤ lam := by
      by_contra hneg
      push Not at hneg
      let R : ℝ := max ((lam * (φ ybar + 1) - lam * p0) / (-lam) + 1) 1
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hmem2 : ((0 : Fin m → ℝ), φ ybar + 1 + R) ∈ A :=
        ⟨ybar, hybar, hstrict, by linarith⟩
      have hlt2 := hf_lt _ hmem2
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hlt2
      have hpos : 0 < -lam := by linarith
      have hR1 : (lam * (φ ybar + 1) - lam * p0) / (-lam) + 1 ≤ R := le_max_left _ _
      have := mul_le_mul_of_nonneg_right hR1 (le_of_lt hpos)
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul] at this
      have hexp : lam * (φ ybar + 1 + R) = lam * (φ ybar + 1) - R * (-lam) := by ring
      linarith
    rcases eq_or_lt_of_le hlam_nonneg with h0 | hpos
    · rw [← h0, zero_mul, zero_mul] at hlt
      exact absurd hlt (lt_irrefl (0 : ℝ))
    · exact hpos
  refine ⟨fun i => a i / lam, fun i => div_nonneg (ha_nonneg i) (le_of_lt hlam_pos), ?_⟩
  intro y hyP
  have hle : lam * p0 ≤ ∑ i, a i * ht i y + lam * φ y := by
    by_contra hlt_neg
    push Not at hlt_neg
    let K : ℝ := ∑ i, a i + lam
    have hK : 0 < K := by
      have : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha_nonneg i
      dsimp [K]; linarith
    let δ : ℝ := (lam * p0 - (∑ i, a i * ht i y + lam * φ y)) / (2 * K)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hmem : ((fun i => ht i y + δ), φ y + δ) ∈ A :=
      ⟨y, hyP, fun i => by linarith, by linarith⟩
    have hsep := hf_lt _ hmem
    have hsum : ∑ i, a i * (ht i y + δ) = ∑ i, a i * ht i y + (∑ i, a i) * δ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum] at hsep
    have hKδ : K * δ = (lam * p0 - (∑ i, a i * ht i y + lam * φ y)) / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hK]
    dsimp [K] at hKδ
    linarith
  have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hlam_pos)
  rw [mul_div_cancel_left₀ _ (ne_of_gt hlam_pos), add_div,
    mul_div_cancel_left₀ _ (ne_of_gt hlam_pos), Finset.sum_div] at hdiv
  have hrew : ∑ i, a i * ht i y / lam = ∑ i, a i / lam * ht i y := by
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew] at hdiv
  linarith

private lemma stepB_polyhedral_duality {n m r : ℕ}
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (a : Fin m → Fin n → ℝ) (c : Fin m → ℝ)
    (E : Matrix (Fin r) (Fin n) ℝ) (e : Fin r → ℝ)
    (ybar : Fin n → ℝ) (hfeas : ∀ i, a i ⬝ᵥ ybar + c i ≤ 0) (hE : E *ᵥ ybar = e)
    (p0 : ℝ) (hp0 : ∀ y, (∀ i, a i ⬝ᵥ y + c i ≤ 0) → E *ᵥ y = e → p0 ≤ ψ y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (μ : Fin m → ℝ) (w : Fin r → ℝ), 0 ≤ μ ∧
      ∀ y : Fin n → ℝ, p0 - ε ≤ ψ y + ∑ i, μ i * (a i ⬝ᵥ y + c i) + w ⬝ᵥ (E *ᵥ y - e) := by
  let S : Set ((Fin n → ℝ) × ℝ) := {q | ψ q.1 < q.2}
  let T : Set ((Fin n → ℝ) × ℝ) :=
    {q | (∀ i, a i ⬝ᵥ q.1 + c i ≤ 0) ∧ E *ᵥ q.1 = e ∧ q.2 = p0}
  have hS_open : IsOpen S := isOpen_strictEpigraph hψ
  have hS_conv : Convex ℝ S := by
    rintro ⟨y1, t1⟩ h1 ⟨y2, t2⟩ h2 u v hu hv huv
    change ψ y1 < t1 at h1
    change ψ y2 < t2 at h2
    change ψ (u • y1 + v • y2) < u * t1 + v * t2
    have hc := hψ.2 (Set.mem_univ y1) (Set.mem_univ y2) hu hv huv
    simp only [smul_eq_mul] at hc
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; simp only [zero_mul, one_mul, zero_add] at hc ⊢; linarith
    · have hlt1 : u * ψ y1 < u * t1 := mul_lt_mul_of_pos_left h1 hu'
      have hle2 : v * ψ y2 ≤ v * t2 := mul_le_mul_of_nonneg_left (le_of_lt h2) hv
      linarith
  have hT_conv : Convex ℝ T := by
    rintro ⟨y1, t1⟩ ⟨h1a, h1E, h1t⟩ ⟨y2, t2⟩ ⟨h2a, h2E, h2t⟩ u v hu hv huv
    dsimp only at h1a h1E h1t h2a h2E h2t
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1i : u * (a i ⬝ᵥ y1 + c i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu (h1a i)
      have h2i : v * (a i ⬝ᵥ y2 + c i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv (h2a i)
      have hcid : u * (a i ⬝ᵥ y1) + v * (a i ⬝ᵥ y2) + c i =
          u * (a i ⬝ᵥ y1 + c i) + v * (a i ⬝ᵥ y2 + c i) := by
        linear_combination -c i * huv
      linarith
    · simp only [Prod.smul_fst, Prod.fst_add, Matrix.mulVec_add, Matrix.mulVec_smul, h1E, h2E]
      rw [← add_smul, huv, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rw [h1t, h2t]
      linear_combination p0 * huv
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro ⟨y, t⟩ hS ⟨ha, hEy, ht⟩
    change ψ y < t at hS
    dsimp only at ha hEy ht
    rw [ht] at hS
    exact not_lt_of_ge (hp0 y ha hEy) hS
  obtain ⟨f0, β0, hS_lt0, hT_ge0⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hdisj
  let f : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ := -f0
  let β : ℝ := -β0
  have hT_le : ∀ q ∈ T, f q ≤ β := fun q hq => neg_le_neg (hT_ge0 q hq)
  have hS_gt : ∀ q ∈ S, β < f q := fun q hq => neg_lt_neg (hS_lt0 q hq)
  let g : Fin n → ℝ := fun j => f (Pi.single j 1, 0)
  let α : ℝ := f (0, 1)
  have hf_eq : ∀ (y : Fin n → ℝ) (t : ℝ), f (y, t) = g ⬝ᵥ y + α * t := by
    intro y t
    have hdecomp : (y, t) =
        ∑ j : Fin n, y j • ((Pi.single j (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) +
        t • ((0 : Fin n → ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · ext k
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Finset.sum_apply, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul, dotProduct, mul_comm (y _), mul_comm t]
    rfl
  have hα_pos : 0 < α := by
    have hα_nonneg : 0 ≤ α := by
      by_contra hneg
      push Not at hneg
      let R : ℝ := max ((g ⬝ᵥ ybar + α * (ψ ybar + 1) - β) / (-α) + 1) 1
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hmem : (ybar, ψ ybar + 1 + R) ∈ S := by change ψ ybar < ψ ybar + 1 + R; linarith
      have hsep := hS_gt (ybar, ψ ybar + 1 + R) hmem
      rw [hf_eq] at hsep
      have hpos : 0 < -α := by linarith
      have hR1 : (g ⬝ᵥ ybar + α * (ψ ybar + 1) - β) / (-α) + 1 ≤ R := le_max_left _ _
      have := mul_le_mul_of_nonneg_right hR1 (le_of_lt hpos)
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul] at this
      have hexp : α * (ψ ybar + 1 + R) = α * (ψ ybar + 1) - R * (-α) := by ring
      linarith
    rcases eq_or_lt_of_le hα_nonneg with h0 | hpos
    · have h1 := hT_le (ybar, p0) ⟨hfeas, hE, rfl⟩
      have h2 := hS_gt (ybar, ψ ybar + 1) (by change ψ ybar < ψ ybar + 1; linarith)
      rw [hf_eq, ← h0, zero_mul, add_zero] at h1 h2
      linarith
    · exact hpos
  let s : Fin n → ℝ := -(α⁻¹ • g)
  let γ : ℝ := β / α
  have hψ_lb : ∀ y : Fin n → ℝ, γ ≤ ψ y - s ⬝ᵥ y := by
    intro y
    have hle : β ≤ g ⬝ᵥ y + α * ψ y := by
      by_contra hlt_neg
      push Not at hlt_neg
      let δ : ℝ := (β - (g ⬝ᵥ y + α * ψ y)) / (2 * α)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hsep := hS_gt (y, ψ y + δ) (by change ψ y < ψ y + δ; linarith)
      rw [hf_eq] at hsep
      have hαδ : α * δ = (β - (g ⬝ᵥ y + α * ψ y)) / 2 := by
        dsimp [δ]; field_simp [ne_of_gt hα_pos]
      linarith
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hα_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)] at hdiv
    have hs_eq : s ⬝ᵥ y = -(g ⬝ᵥ y / α) := by
      simp [s, dotProduct, div_eq_inv_mul, Finset.mul_sum, mul_assoc]
    rw [hs_eq]
    dsimp [γ]
    linarith
  have hP_ub : ∀ y : Fin n → ℝ, (∀ i, a i ⬝ᵥ y + c i ≤ 0) → E *ᵥ y = e → (-s) ⬝ᵥ y ≤ γ - p0 := by
    intro y ha hEy
    have hle := hT_le (y, p0) ⟨ha, hEy, rfl⟩
    rw [hf_eq] at hle
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hα_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)] at hdiv
    have hs_eq : (-s) ⬝ᵥ y = g ⬝ᵥ y / α := by
      simp [s, dotProduct, div_eq_inv_mul, Finset.mul_sum, mul_assoc]
    rw [hs_eq]
    dsimp [γ]
    linarith
  -- Encode the LP max { (-s)ᵀ (y⁺ - y⁻) | a_iᵀ(y⁺ - y⁻) + z_i = -c_i, E(y⁺ - y⁻) = e, y⁺,y⁻,z ≥ 0 }
  let D : Matrix (Fin (m + r)) (Fin ((n + n) + m)) ℝ := fun k col =>
    Fin.addCases
      (fun i : Fin m =>
        Fin.addCases
          (fun xy : Fin (n + n) => Fin.addCases (fun j : Fin n => a i j) (fun j : Fin n => -a i j) xy)
          (fun i' : Fin m => if i = i' then (1 : ℝ) else 0)
          col)
      (fun l : Fin r =>
        Fin.addCases
          (fun xy : Fin (n + n) => Fin.addCases (fun j : Fin n => E l j) (fun j : Fin n => -E l j) xy)
          (fun _ : Fin m => (0 : ℝ))
          col)
      k
  let d : Fin (m + r) → ℝ := Fin.addCases (fun i => -c i) e
  let cLP : Fin ((n + n) + m) → ℝ :=
    Fin.addCases (Fin.addCases (fun j => -s j) (fun j => s j)) (fun _ => 0)
  have hmulVec_D : ∀ ζ : Fin ((n + n) + m) → ℝ,
      let yp : Fin n → ℝ := fun j => ζ (Fin.castAdd m (Fin.castAdd n j))
      let ym : Fin n → ℝ := fun j => ζ (Fin.castAdd m (Fin.natAdd n j))
      let z : Fin m → ℝ := fun i => ζ (Fin.natAdd (n + n) i)
      (∀ i : Fin m, (D *ᵥ ζ) (Fin.castAdd r i) = a i ⬝ᵥ (yp - ym) + z i) ∧
      (∀ l : Fin r, (D *ᵥ ζ) (Fin.natAdd m l) = (E *ᵥ (yp - ym)) l) := by
    intro ζ yp ym z
    constructor
    · intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, D, Fin.addCases_left,
        Fin.addCases_right, yp, ym, z]
      have h1 : ∑ j : Fin n, a i j * ζ (Fin.castAdd m (Fin.castAdd n j)) +
          ∑ j : Fin n, -a i j * ζ (Fin.castAdd m (Fin.natAdd n j)) =
          ∑ j : Fin n, a i j * (ζ (Fin.castAdd m (Fin.castAdd n j)) - ζ (Fin.castAdd m (Fin.natAdd n j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ i' : Fin m, (if i = i' then (1 : ℝ) else 0) * ζ (Fin.natAdd (n + n) i') =
          ζ (Fin.natAdd (n + n) i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Ne.symm hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, h2]
      rfl
    · intro l
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, D, Fin.addCases_left,
        Fin.addCases_right, yp, ym, zero_mul, Finset.sum_const_zero, add_zero, Pi.sub_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hcLP_dot : ∀ ζ : Fin ((n + n) + m) → ℝ,
      let yp : Fin n → ℝ := fun j => ζ (Fin.castAdd m (Fin.castAdd n j))
      let ym : Fin n → ℝ := fun j => ζ (Fin.castAdd m (Fin.natAdd n j))
      cLP ⬝ᵥ ζ = (-s) ⬝ᵥ (yp - ym) := by
    intro ζ yp ym
    simp only [dotProduct, Fin.sum_univ_add, cLP, Fin.addCases_left, Fin.addCases_right,
      zero_mul, Finset.sum_const_zero, add_zero, Pi.neg_apply, Pi.sub_apply, yp, ym]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hU_nonempty : {ζ : Fin ((n + n) + m) → ℝ | 0 ≤ ζ ∧ D *ᵥ ζ = d}.Nonempty := by
    let ζ0 : Fin ((n + n) + m) → ℝ :=
      Fin.addCases
        (Fin.addCases (fun j => max (ybar j) 0) (fun j => max (-ybar j) 0))
        (fun i => -(a i ⬝ᵥ ybar + c i))
    refine ⟨ζ0, ?_, ?_⟩
    · intro col
      refine Fin.addCases ?_ ?_ col
      · intro xy
        refine Fin.addCases ?_ ?_ xy
        · intro j
          simp only [ζ0, Fin.addCases_left, Pi.zero_apply]
          exact le_max_right _ _
        · intro j
          simp only [ζ0, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply]
          exact le_max_right _ _
      · intro i
        simp only [ζ0, Fin.addCases_right, Pi.zero_apply]
        linarith [hfeas i]
    · have hdiff : (fun j => ζ0 (Fin.castAdd m (Fin.castAdd n j))) -
          (fun j => ζ0 (Fin.castAdd m (Fin.natAdd n j))) = ybar := by
        ext j
        simp only [Pi.sub_apply, ζ0, Fin.addCases_left, Fin.addCases_right]
        rcases le_total (ybar j) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      ext k
      refine Fin.addCases (fun i => ?_) (fun l => ?_) k
      · rw [(hmulVec_D ζ0).1 i, hdiff]
        simp only [d, ζ0, Fin.addCases_left, Fin.addCases_right]
        ring
      · rw [(hmulVec_D ζ0).2 l, hdiff, hE]
        simp [d]
  have hprimal_le :
      (⨆ ζ ∈ {ζ : Fin ((n + n) + m) → ℝ | 0 ≤ ζ ∧ D *ᵥ ζ = d}, ((cLP ⬝ᵥ ζ : ℝ) : EReal)) ≤
        ((γ - p0 : ℝ) : EReal) := by
    refine iSup₂_le fun ζ hζ => ?_
    rw [EReal.coe_le_coe_iff, hcLP_dot ζ]
    let yp : Fin n → ℝ := fun j => ζ (Fin.castAdd m (Fin.castAdd n j))
    let ym : Fin n → ℝ := fun j => ζ (Fin.castAdd m (Fin.natAdd n j))
    let z : Fin m → ℝ := fun i => ζ (Fin.natAdd (n + n) i)
    refine hP_ub (yp - ym) ?_ ?_
    · intro i
      have hi := congr_fun hζ.2 (Fin.castAdd r i)
      rw [(hmulVec_D ζ).1 i] at hi
      simp only [d, Fin.addCases_left] at hi
      have hz : 0 ≤ z i := hζ.1 (Fin.natAdd (n + n) i)
      dsimp only [yp, ym, z] at hi hz ⊢
      linarith
    · ext l
      have hl := congr_fun hζ.2 (Fin.natAdd m l)
      rw [(hmulVec_D ζ).2 l] at hl
      simpa [d, yp, ym] using hl
  have hdual_le := hprimal_le
  rw [DualTwoStageRO.lp_duality_polyhedron D d hU_nonempty cLP] at hdual_le
  have hdual_lt :
      (⨅ lam ∈ {lam : Fin (m + r) → ℝ | ∀ col, cLP col ≤ ∑ k, D k col * lam k},
        ((d ⬝ᵥ lam : ℝ) : EReal)) < ((γ - p0 + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hdual_le (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hex_lam : ∃ lam ∈ {lam : Fin (m + r) → ℝ | ∀ col, cLP col ≤ ∑ k, D k col * lam k},
      ((d ⬝ᵥ lam : ℝ) : EReal) < ((γ - p0 + ε : ℝ) : EReal) := by
    by_contra hno
    push Not at hno
    exact not_lt_of_ge (le_iInf₂ hno) hdual_lt
  obtain ⟨lam, hlam_feas, hlam_obj⟩ := hex_lam
  rw [EReal.coe_lt_coe_iff] at hlam_obj
  let μ : Fin m → ℝ := fun i => lam (Fin.castAdd r i)
  let w : Fin r → ℝ := fun l => lam (Fin.natAdd m l)
  have hμ_nonneg : 0 ≤ μ := by
    intro i
    have hi := hlam_feas (Fin.natAdd (n + n) i)
    simp only [cLP, Fin.sum_univ_add, D, Fin.addCases_left, Fin.addCases_right,
      zero_mul, Finset.sum_const_zero, add_zero] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [μ] using hi
    · intro i' _ hi'; simp [hi']
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hgrad_eq : ∀ j : Fin n, ∑ i : Fin m, a i j * μ i + ∑ l : Fin r, E l j * w l = -s j := by
    intro j
    have h1 := hlam_feas (Fin.castAdd m (Fin.castAdd n j))
    have h2 := hlam_feas (Fin.castAdd m (Fin.natAdd n j))
    simp only [cLP, Fin.sum_univ_add, D, Fin.addCases_left, Fin.addCases_right] at h1 h2
    have h2' : s j ≤ -(∑ i : Fin m, a i j * μ i + ∑ l : Fin r, E l j * w l) := by
      have : ∑ i : Fin m, -a i j * lam (Fin.castAdd r i) + ∑ l : Fin r, -E l j * lam (Fin.natAdd m l) =
          -(∑ i : Fin m, a i j * μ i + ∑ l : Fin r, E l j * w l) := by
        simp only [μ, w, neg_mul, Finset.sum_neg_distrib]; ring
      linarith
    have h1' : -s j ≤ ∑ i : Fin m, a i j * μ i + ∑ l : Fin r, E l j * w l := by
      simpa [μ, w] using h1
    linarith
  have hd_dot : d ⬝ᵥ lam = ∑ i : Fin m, (-c i) * μ i + e ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_add, d, Fin.addCases_left, Fin.addCases_right, μ, w]
  refine ⟨μ, w, hμ_nonneg, fun y => ?_⟩
  have hlin : ∑ i : Fin m, μ i * (a i ⬝ᵥ y + c i) + w ⬝ᵥ (E *ᵥ y - e) =
      (-s) ⬝ᵥ y - d ⬝ᵥ lam := by
    rw [hd_dot]
    have h1 : ∑ i : Fin m, μ i * (a i ⬝ᵥ y + c i) =
        ∑ j : Fin n, (∑ i : Fin m, a i j * μ i) * y j + ∑ i : Fin m, μ i * c i := by
      simp_rw [mul_add, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : w ⬝ᵥ (E *ᵥ y - e) =
        ∑ j : Fin n, (∑ l : Fin r, E l j * w l) * y j - e ⬝ᵥ w := by
      rw [dotProduct_sub, dotProduct_comm w e]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2]
    have h3 : ∑ j : Fin n, (∑ i : Fin m, a i j * μ i) * y j +
        ∑ j : Fin n, (∑ l : Fin r, E l j * w l) * y j = (-s) ⬝ᵥ y := by
      rw [← Finset.sum_add_distrib]
      simp only [dotProduct, Pi.neg_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, hgrad_eq j]
    have h4 : ∑ i : Fin m, (-c i) * μ i = -(∑ i : Fin m, μ i * c i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h4]
    linarith
  have hψy := hψ_lb y
  have hneg : (-s) ⬝ᵥ y = -(s ⬝ᵥ y) := by simp [dotProduct]
  linarith

theorem solution {n m r : ℕ} (φ : (Fin n → ℝ) → ℝ)
    (h : Fin m → (Fin n → ℝ) → ℝ) (E : Matrix (Fin r) (Fin n) ℝ) (e : Fin r → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (hh : ∀ i, ConvexOn ℝ Set.univ (h i))
    (ybar : Fin n → ℝ) (hfeas : ∀ i, h i ybar ≤ 0)
    (hstrict : ∀ i, ¬ IsAffineFun (h i) → h i ybar < 0) (hE : E *ᵥ ybar = e) :
    (⨅ y ∈ {y : Fin n → ℝ | (∀ i, h i y ≤ 0) ∧ E *ᵥ y = e}, (φ y : EReal)) =
      ⨆ μ ∈ {μ : Fin m → ℝ | 0 ≤ μ}, ⨆ w : Fin r → ℝ, ⨅ y : Fin n → ℝ,
        ((φ y + ∑ i, μ i * h i y + w ⬝ᵥ (E *ᵥ y - e) : ℝ) : EReal) := by
  classical
  -- Weak duality: RHS ≤ LHS
  have hweak :
      (⨆ μ ∈ {μ : Fin m → ℝ | 0 ≤ μ}, ⨆ w : Fin r → ℝ, ⨅ y : Fin n → ℝ,
        ((φ y + ∑ i, μ i * h i y + w ⬝ᵥ (E *ᵥ y - e) : ℝ) : EReal)) ≤
      (⨅ y ∈ {y : Fin n → ℝ | (∀ i, h i y ≤ 0) ∧ E *ᵥ y = e}, (φ y : EReal)) := by
    refine iSup₂_le fun μ hμ => iSup_le fun w => le_iInf₂ fun y hy => ?_
    refine le_trans (iInf_le _ y) ?_
    rw [EReal.coe_le_coe_iff]
    have hsum : ∑ i : Fin m, μ i * h i y ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hμ i) (hy.1 i)
    have hEw : w ⬝ᵥ (E *ᵥ y - e) = 0 := by rw [hy.2, sub_self, dotProduct_zero]
    linarith
  refine le_antisymm ?_ hweak
  set pStar : EReal := ⨅ y ∈ {y : Fin n → ℝ | (∀ i, h i y ≤ 0) ∧ E *ᵥ y = e}, (φ y : EReal)
  have hpStar_lt_top : pStar < ⊤ :=
    lt_of_le_of_lt (iInf₂_le ybar ⟨hfeas, hE⟩) (EReal.coe_lt_top _)
  cases hcase : pStar with
  | bot => exact bot_le
  | top => exact absurd hcase (ne_of_lt hpStar_lt_top)
  | coe p0 =>
    -- Split affine and non-affine constraints
    let a : Fin m → Fin n → ℝ := fun i =>
      if hi : IsAffineFun (h i) then hi.choose else 0
    let c : Fin m → ℝ := fun i =>
      if hi : IsAffineFun (h i) then hi.choose_spec.choose else 0
    have haff_eq : ∀ i (hi : IsAffineFun (h i)) y, h i y = a i ⬝ᵥ y + c i := by
      intro i hi y
      simpa [a, c, dif_pos hi] using hi.choose_spec.choose_spec y
    have hnaff_eq : ∀ i, ¬ IsAffineFun (h i) → ∀ y, a i ⬝ᵥ y + c i = 0 := by
      intro i hi y
      simp [a, c, dif_neg hi]
    let Paff : Set (Fin n → ℝ) := {y | (∀ i, a i ⬝ᵥ y + c i ≤ 0) ∧ E *ᵥ y = e}
    have hPaff_conv : Convex ℝ Paff := by
      rintro y1 ⟨h1a, h1E⟩ y2 ⟨h2a, h2E⟩ u v hu hv huv
      refine ⟨fun i => ?_, ?_⟩
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h1i : u * (a i ⬝ᵥ y1 + c i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu (h1a i)
        have h2i : v * (a i ⬝ᵥ y2 + c i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv (h2a i)
        have hcid : u * (a i ⬝ᵥ y1) + v * (a i ⬝ᵥ y2) + c i =
            u * (a i ⬝ᵥ y1 + c i) + v * (a i ⬝ᵥ y2 + c i) := by
          linear_combination -c i * huv
        linarith
      · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h1E, h2E]
        rw [← add_smul, huv, one_smul]
    have hybar_Paff : ybar ∈ Paff := by
      refine ⟨fun i => ?_, hE⟩
      by_cases hi : IsAffineFun (h i)
      · rw [← haff_eq i hi ybar]; exact hfeas i
      · rw [hnaff_eq i hi ybar]
    let ht : Fin m → (Fin n → ℝ) → ℝ := fun i y =>
      if IsAffineFun (h i) then -1 else h i y
    have hht_conv : ∀ i, ConvexOn ℝ Set.univ (ht i) := by
      intro i
      by_cases hi : IsAffineFun (h i)
      · simp only [ht, if_pos hi]; exact convexOn_const (-1) convex_univ
      · simp only [ht, if_neg hi]; exact hh i
    have hht_strict : ∀ i, ht i ybar < 0 := by
      intro i
      by_cases hi : IsAffineFun (h i)
      · simp [ht, if_pos hi]
      · simp only [ht, if_neg hi]; exact hstrict i hi
    have hp0_le : ∀ y ∈ Paff, (∀ i, ht i y < 0) → p0 ≤ φ y := by
      intro y hyP hyh
      have hmem : y ∈ {y : Fin n → ℝ | (∀ i, h i y ≤ 0) ∧ E *ᵥ y = e} := by
        refine ⟨fun i => ?_, hyP.2⟩
        by_cases hi : IsAffineFun (h i)
        · rw [haff_eq i hi y]; exact hyP.1 i
        · have := hyh i; simp only [ht, if_neg hi] at this; exact le_of_lt this
      have hle : pStar ≤ (φ y : EReal) := iInf₂_le y hmem
      rw [hcase, EReal.coe_le_coe_iff] at hle
      exact hle
    -- Step A: eliminate nonlinear constraints
    obtain ⟨ν, hν_nonneg, hν_bound⟩ :=
      stepA_nonlinear_slater hPaff_conv hφ hht_conv hybar_Paff hht_strict hp0_le
    let νnl : Fin m → ℝ := fun i => if IsAffineFun (h i) then 0 else ν i
    have hνnl_nonneg : ∀ i, 0 ≤ νnl i := by
      intro i; dsimp [νnl]; split_ifs
      · exact le_rfl
      · exact hν_nonneg i
    let ψ : (Fin n → ℝ) → ℝ := fun y => φ y + ∑ i, νnl i * h i y
    have hψ_conv : ConvexOn ℝ Set.univ ψ := by
      refine hφ.add ⟨convex_univ, fun y1 _ y2 _ u v hu hv huv => ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hci := (hh i).2 (Set.mem_univ y1) (Set.mem_univ y2) hu hv huv
      simp only [smul_eq_mul] at hci
      have hni := hνnl_nonneg i
      nlinarith
    have hψ_lb_Paff : ∀ y, (∀ i, a i ⬝ᵥ y + c i ≤ 0) → E *ᵥ y = e → p0 ≤ ψ y := by
      intro y ha hEy
      have h1 := hν_bound y ⟨ha, hEy⟩
      have h2 : ∑ i, ν i * ht i y ≤ ∑ i, νnl i * h i y := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : IsAffineFun (h i)
        · simp only [ht, νnl, if_pos hi, mul_neg_one, zero_mul]
          have hni : 0 ≤ ν i := hν_nonneg i
          linarith
        · simp [ht, νnl, if_neg hi]
      dsimp [ψ]
      linarith
    -- Step B: for every ε > 0, dual value ≥ p0 - ε
    have h_eps : ∀ ε : ℝ, 0 < ε →
        ((p0 - ε : ℝ) : EReal) ≤
          ⨆ μ ∈ {μ : Fin m → ℝ | 0 ≤ μ}, ⨆ w : Fin r → ℝ, ⨅ y : Fin n → ℝ,
            ((φ y + ∑ i, μ i * h i y + w ⬝ᵥ (E *ᵥ y - e) : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨μaff, w, hμaff_nonneg, hB⟩ :=
        stepB_polyhedral_duality hψ_conv a c E e ybar hybar_Paff.1 hE p0 hψ_lb_Paff ε hε
      let μ : Fin m → ℝ := fun i => if IsAffineFun (h i) then μaff i else ν i
      have hμ_nonneg : 0 ≤ μ := by
        intro i; dsimp [μ]; split_ifs
        · exact hμaff_nonneg i
        · exact hν_nonneg i
      refine le_trans ?_ (le_iSup₂_of_le μ hμ_nonneg (le_iSup_of_le w le_rfl))
      refine le_iInf fun y => ?_
      rw [EReal.coe_le_coe_iff]
      have hsum_eq : ∑ i, μ i * h i y =
          ∑ i, νnl i * h i y + ∑ i, μaff i * (a i ⬝ᵥ y + c i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : IsAffineFun (h i)
        · simp only [μ, νnl, if_pos hi, zero_mul, zero_add, haff_eq i hi y]
        · simp only [μ, νnl, if_neg hi, hnaff_eq i hi y, mul_zero, add_zero]
      have hBy := hB y
      dsimp [ψ] at hBy
      linarith
    -- Let ε → 0
    by_contra hnot
    set RHS : EReal :=
      ⨆ μ ∈ {μ : Fin m → ℝ | 0 ≤ μ}, ⨆ w : Fin r → ℝ, ⨅ y : Fin n → ℝ,
        ((φ y + ∑ i, μ i * h i y + w ⬝ᵥ (E *ᵥ y - e) : ℝ) : EReal)
    have hlt : RHS < (p0 : EReal) := lt_of_not_ge hnot
    cases hR : RHS with
    | top => rw [hR] at hlt; exact not_top_lt hlt
    | bot =>
      have := h_eps 1 zero_lt_one
      rw [hR] at this
      exact not_le_of_gt (EReal.bot_lt_coe _) this
    | coe r0 =>
      rw [hR, EReal.coe_lt_coe_iff] at hlt
      have := h_eps ((p0 - r0) / 2) (by linarith)
      rw [hR, EReal.coe_le_coe_iff] at this
      linarith
