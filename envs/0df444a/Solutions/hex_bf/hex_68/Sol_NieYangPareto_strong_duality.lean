-- Prove2me | solution 1 for NieYangPareto.strong_duality
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:24:39.062693+00:00
-- url     : https://prove2.me/submissions/9d665e76-817e-4708-87b3-7e16aabfcb4f

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_70.hex_fb.Def_NieYangPareto_Programs
import Theorems.hex_02.hex_3b.Thm_NieYangPareto_dual_nonneg_cone_eq_closure_momentCone
import Theorems.hex_f2.hex_d0.Thm_NieYangPareto_momentCone_interior_nonempty

open NieYangPareto MeasureTheory MvPolynomial

namespace NieYangParetoM8

private lemma eval_eq_sum_pair {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) :
    eval x p = ∑ α : TmsIndex n d, p.coeff α.1 * monomialValue x α.1 := by
  rw [MvPolynomial.eval_eq']
  have hsub : p.support ⊆ Finset.univ.image (Subtype.val : TmsIndex n d → Fin n →₀ ℕ) := by
    intro α hα
    refine Finset.mem_image.mpr ⟨⟨α, ?_⟩, Finset.mem_univ _, rfl⟩
    exact le_trans (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hα) hp
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    rfl
  · intro α _ hα
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

private lemma pair_monomialVector {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) :
    pair p (monomialVector d x) = eval x p := by
  rw [eval_eq_sum_pair p hp x]
  rfl

private lemma pair_zero_right {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    pair p (0 : Tms n d) = 0 := by
  simp [pair]

private lemma pair_add_right {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (y₁ y₂ : Tms n d) :
    pair p (y₁ + y₂) = pair p y₁ + pair p y₂ := by
  unfold pair
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma pair_smul_right {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (c : ℝ) (y : Tms n d) :
    pair p (c • y) = c * pair p y := by
  unfold pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma pair_sum_smul_left {n d : ℕ} {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (g : ι → MvPolynomial (Fin n) ℝ) (y : Tms n d) :
    pair (∑ i ∈ s, a i • g i) y = ∑ i ∈ s, a i * pair (g i) y := by
  unfold pair
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by ring

private lemma totalDegree_obj_sub_C {n m : ℕ} {E I : Type*} (P : MOP n m E I)
    (v : Fin m → ℝ) (i : Fin m) :
    (P.f i - C (v i)).totalDegree ≤ P.d := by
  refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
  rw [MvPolynomial.totalDegree_C, max_eq_left (Nat.zero_le _)]
  exact Finset.le_sup (f := fun j : Fin m => (P.f j).totalDegree) (Finset.mem_univ i)

private lemma add_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {y₁ y₂ : Tms n d} (h₁ : y₁ ∈ momentCone K d) (h₂ : y₂ ∈ momentCone K d) :
    y₁ + y₂ ∈ momentCone K d := by
  rcases h₁ with ⟨μ₁, hsupp₁, hint₁⟩
  rcases h₂ with ⟨μ₂, hsupp₂, hint₂⟩
  refine ⟨μ₁ + μ₂, ?_, fun α => ?_⟩
  · rw [Measure.support_add]
    exact Set.union_subset hsupp₁ hsupp₂
  · refine ⟨(hint₁ α).1.add_measure (hint₂ α).1, ?_⟩
    rw [Pi.add_apply, (hint₁ α).2, (hint₂ α).2, integral_add_measure (hint₁ α).1 (hint₂ α).1]

private lemma smul_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {y : Tms n d} (hy : y ∈ momentCone K d) :
    c • y ∈ momentCone K d := by
  rcases hy with ⟨μ, hsupp, hint⟩
  refine ⟨ENNReal.ofReal c • μ, ?_, fun α => ?_⟩
  · intro x hx
    apply hsupp
    rw [Measure.mem_support_iff_forall] at hx ⊢
    intro U hU
    have hpos := hx U hU
    rw [Measure.smul_apply, smul_eq_mul] at hpos
    exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul (ne_of_gt hpos))
  · refine ⟨(hint α).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, (hint α).2, integral_smul_measure]
    simp [ENNReal.toReal_ofReal hc]

private lemma convex_momentCone {n : ℕ} (K : Set (Fin n → ℝ)) (d : ℕ) :
    Convex ℝ (momentCone K d) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb _
  exact add_mem_momentCone (smul_mem_momentCone ha hy₁) (smul_mem_momentCone hb hy₂)

private lemma smul_pos_mem_interior_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {c : ℝ} (hc : 0 < c) {y : Tms n d} (hy : y ∈ interior (momentCone K d)) :
    c • y ∈ interior (momentCone K d) := by
  have hopen : IsOpen ((c • ·) '' interior (momentCone K d)) :=
    (Homeomorph.smulOfNeZero c (ne_of_gt hc)).isOpenMap _ isOpen_interior
  have hsub : (c • ·) '' interior (momentCone K d) ⊆ momentCone K d := by
    rintro _ ⟨z, hz, rfl⟩
    exact smul_mem_momentCone (le_of_lt hc) (interior_subset hz)
  exact interior_maximal hsub hopen ⟨y, hy, rfl⟩

private lemma add_smul_mem_interior_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {y₀ y : Tms n d} {c : ℝ} (hy₀ : y₀ ∈ interior (momentCone K d))
    (hy : y ∈ momentCone K d) (hc : 0 ≤ c) :
    y₀ + c • y ∈ interior (momentCone K d) := by
  have hopen : IsOpen ((· + c • y) '' interior (momentCone K d)) :=
    (Homeomorph.addRight (c • y)).isOpenMap _ isOpen_interior
  have hsub : (· + c • y) '' interior (momentCone K d) ⊆ momentCone K d := by
    rintro _ ⟨z, hz, rfl⟩
    exact add_mem_momentCone (interior_subset hz) (smul_mem_momentCone hc hy)
  exact interior_maximal hsub hopen ⟨y₀, hy₀, rfl⟩

private lemma monomialVector_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ K) :
    monomialVector d x ∈ momentCone K d := by
  refine ⟨Measure.dirac x, ?_, fun α => ?_⟩
  · have hsub : (Measure.dirac x).support ⊆ {x} :=
      Measure.support_subset_of_isClosed isClosed_singleton (by
        rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        simp)
    exact hsub.trans (Set.singleton_subset_iff.mpr hx)
  · have hmeas : Measurable (fun z : Fin n → ℝ => monomialValue z α.1) := by
      unfold monomialValue
      exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
    rfl

end NieYangParetoM8

open NieYangParetoM8 in
theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I)
    (hK : (interior P.K).Nonempty) (hm : 0 < m) (v : Fin m → ℝ) :
    P.omegaStar v = P.tStar v := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  -- Step 1: Weak duality
  have hweak : P.omegaStar v ≤ P.tStar v := by
    unfold MOP.omegaStar MOP.tStar
    refine sSup_le ?_
    rintro _ ⟨⟨w₀, w⟩, ⟨hsum1, hwle, hK_ge⟩, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨⟨t, y⟩, ⟨hs_ge, hmt, hy_cl⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    let p : MvPolynomial (Fin n) ℝ := ∑ i : Fin m, w i • (P.f i - C (v i))
    have hp_deg : p.totalDegree ≤ P.d := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      refine Finset.sup_le fun i _ => ?_
      exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (totalDegree_obj_sub_C P v i)
    have hp_mem : p ∈ nonnegCone P.K P.d := by
      refine ⟨hp_deg, fun x hx => ?_⟩
      dsimp [p]
      rw [map_sum]
      have heval : ∑ i : Fin m, eval x (w i • (P.f i - C (v i))) =
          ∑ i : Fin m, w i * (P.obj x i - v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [MOP.obj]
      rw [heval]
      exact hK_ge x hx
    rw [dual_nonneg_cone_eq_closure_momentCone P P.d] at hy_cl
    have hpy : 0 ≤ pair p y := hy_cl p hp_mem
    rw [pair_sum_smul_left] at hpy
    let s : Fin m → ℝ := fun i => t - pair (P.f i - C (v i)) y
    have hs_sum : ∑ i : Fin m, s i = 1 := by
      dsimp [s]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    have hws_ge : w₀ ≤ ∑ i : Fin m, w i * s i := by
      calc w₀ = w₀ * ∑ i : Fin m, s i := by rw [hs_sum, mul_one]
        _ = ∑ i : Fin m, w₀ * s i := by rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin m, w i * s i := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hwle i) (hs_ge i)
    have hdecomp : ∑ i : Fin m, w i * pair (P.f i - C (v i)) y =
        t - ∑ i : Fin m, w i * s i := by
      have hsw : ∑ i : Fin m, w i = 1 := by linarith
      have : ∑ i : Fin m, w i * pair (P.f i - C (v i)) y + ∑ i : Fin m, w i * s i = t := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin m, (w i * pair (P.f i - C (v i)) y + w i * s i)
            = ∑ i : Fin m, w i * t := Finset.sum_congr rfl fun i _ => by dsimp [s]; ring
          _ = (∑ i : Fin m, w i) * t := by rw [← Finset.sum_mul]
          _ = t := by rw [hsw, one_mul]
      linarith
    linarith
  -- Step 2: Construct Slater point for (3.3)
  obtain ⟨y₀, hy₀_int⟩ := momentCone_interior_nonempty P P.d hK
  let t₀ : ℝ := (∑ i : Fin m, |pair (P.f i - C (v i)) y₀|) + 1
  let s₀ : Fin m → ℝ := fun i => t₀ - pair (P.f i - C (v i)) y₀
  have hs₀_pos : ∀ i : Fin m, 0 < s₀ i := by
    intro i
    have hle : pair (P.f i - C (v i)) y₀ ≤ ∑ j : Fin m, |pair (P.f j - C (v j)) y₀| :=
      le_trans (le_abs_self _)
        (Finset.single_le_sum (f := fun j => |pair (P.f j - C (v j)) y₀|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    dsimp [s₀, t₀]
    linarith
  let S : ℝ := ∑ i : Fin m, s₀ i
  have hS_pos : 0 < S := by
    have i₀ : Fin m := ⟨0, hm⟩
    exact lt_of_lt_of_le (hs₀_pos i₀)
      (Finset.single_le_sum (fun j _ => le_of_lt (hs₀_pos j)) (Finset.mem_univ i₀))
  let tHat : ℝ := t₀ / S
  let sHat : Fin m → ℝ := fun i => s₀ i / S
  let yHat : Tms n P.d := S⁻¹ • y₀
  have hsHat_pos : ∀ i : Fin m, 0 < sHat i := fun i => div_pos (hs₀_pos i) hS_pos
  have hyHat_int : yHat ∈ interior (momentCone P.K P.d) :=
    smul_pos_mem_interior_momentCone (inv_pos.mpr hS_pos) hy₀_int
  have hsHat_eq : ∀ i : Fin m, tHat - sHat i - pair (P.f i - C (v i)) yHat = 0 := by
    intro i
    dsimp [tHat, sHat, s₀, yHat]
    rw [pair_smul_right]
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    field_simp [hSne]
    ring
  have hsHat_sum : ∑ i : Fin m, sHat i = 1 := by
    dsimp [sHat, S]
    rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
  have hSlater_feas : (tHat, yHat) ∈ P.feasible33 v := by
    refine ⟨?_, ?_, subset_closure (interior_subset hyHat_int)⟩
    · intro i
      have := hsHat_eq i
      linarith [hsHat_pos i]
    · have hsum : ∑ i : Fin m, (tHat - pair (P.f i - C (v i)) yHat) = 1 := by
        have : ∀ i : Fin m, tHat - pair (P.f i - C (v i)) yHat = sHat i := fun i => by
          linarith [hsHat_eq i]
        simp_rw [this]
        exact hsHat_sum
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      linarith
  have htStar_le_tHat : P.tStar v ≤ (tHat : EReal) :=
    sInf_le ⟨(tHat, yHat), hSlater_feas, rfl⟩
  have htStar_ne_top : P.tStar v ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top tHat) htStar_le_tHat
  -- Step 3: Strong duality
  apply le_antisymm hweak
  by_cases hbot : P.tStar v = ⊥
  · rw [hbot]; exact bot_le
  let γ : ℝ := (P.tStar v).toReal
  have hγ : P.tStar v = (γ : EReal) := (EReal.coe_toReal htStar_ne_top hbot).symm
  have hγ_le : ∀ q ∈ P.feasible33 v, γ ≤ q.1 := by
    intro q hq
    have hle : (γ : EReal) ≤ (q.1 : EReal) := by
      rw [← hγ]
      exact sInf_le ⟨q, hq, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  -- Linear map Ψ and its explicit right inverse R
  let Ψ : (ℝ × (Fin m → ℝ) × Tms n P.d × ℝ) →ₗ[ℝ] ((Fin m → ℝ) × ℝ × ℝ) :=
    { toFun := fun x =>
        (fun i => x.1 - x.2.1 i - pair (P.f i - C (v i)) x.2.2.1,
         ∑ i : Fin m, x.2.1 i,
         x.2.2.2)
      map_add' := fun x y => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, pair_add_right]
          ring
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
        · rfl
      map_smul' := fun c x => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, pair_smul_right,
            RingHom.id_apply]
          ring
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum]
        · rfl }
  let R : ((Fin m → ℝ) × ℝ × ℝ) →ₗ[ℝ] (ℝ × (Fin m → ℝ) × Tms n P.d × ℝ) :=
    { toFun := fun z =>
        ((z.2.1 + ∑ i : Fin m, z.1 i) / (m : ℝ),
         fun i => (z.2.1 + ∑ j : Fin m, z.1 j) / (m : ℝ) - z.1 i,
         0,
         z.2.2)
      map_add' := fun z₁ z₂ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
          ring
        · ext i
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
          ring
        · simp
        · rfl
      map_smul' := fun c z => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum]
          ring
        · ext i
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum]
          ring
        · simp
        · rfl }
  have hΨR : ∀ z, Ψ (R z) = z := by
    intro z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i
      dsimp [Ψ, R]
      rw [pair_zero_right]
      ring
    · dsimp [Ψ, R]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hm_ne]
      ring
    · rfl
  let U_in : Set (ℝ × (Fin m → ℝ) × Tms n P.d × ℝ) :=
    {x | (∀ i : Fin m, 0 < x.2.1 i) ∧ x.2.2.1 ∈ interior (momentCone P.K P.d) ∧ x.1 < x.2.2.2}
  have hU_open : IsOpen U_in := by
    have h1 : IsOpen {x : ℝ × (Fin m → ℝ) × Tms n P.d × ℝ | ∀ i : Fin m, 0 < x.2.1 i} := by
      have : {x : ℝ × (Fin m → ℝ) × Tms n P.d × ℝ | ∀ i : Fin m, 0 < x.2.1 i} =
          ⋂ i : Fin m, {x | 0 < x.2.1 i} := by ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have h2 : IsOpen {x : ℝ × (Fin m → ℝ) × Tms n P.d × ℝ |
        x.2.2.1 ∈ interior (momentCone P.K P.d)} :=
      isOpen_interior.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have h3 : IsOpen {x : ℝ × (Fin m → ℝ) × Tms n P.d × ℝ | x.1 < x.2.2.2} :=
      isOpen_lt continuous_fst (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact h1.inter (h2.inter h3)
  have hU_conv : Convex ℝ U_in := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.1 i
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i))
          (mul_nonneg hb (le_of_lt (hy.1 i)))
    · exact (convex_momentCone P.K P.d).interior hx.2.1 hy.2.1 ha hb hab
    · simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.2.2
      · nlinarith [hx.2.2, hy.2.2]
  have hImg_open : IsOpen (Ψ '' U_in) := by
    rw [isOpen_iff_mem_nhds]
    rintro z₀ ⟨x₀, hx₀, rfl⟩
    let g : ((Fin m → ℝ) × ℝ × ℝ) → (ℝ × (Fin m → ℝ) × Tms n P.d × ℝ) :=
      fun z => x₀ + R (z - Ψ x₀)
    have hg_cont : Continuous g := by
      have hR_cont : Continuous R := R.continuous_of_finiteDimensional
      exact continuous_const.add (hR_cont.comp (continuous_id.sub continuous_const))
    have hg_mem : g (Ψ x₀) ∈ U_in := by
      dsimp [g]; simp [hx₀]
    refine Filter.mem_of_superset ((hU_open.preimage hg_cont).mem_nhds hg_mem) ?_
    intro z hz
    refine ⟨g z, hz, ?_⟩
    dsimp [g]
    rw [map_add, hΨR]
    abel
  have hImg_conv : Convex ℝ (Ψ '' U_in) := hU_conv.linear_image Ψ
  have hnot_mem : ((0 : Fin m → ℝ), (1 : ℝ), γ) ∉ Ψ '' U_in := by
    rintro ⟨⟨t, s, y, r⟩, ⟨hs_pos, hy_int, htr⟩, hEq⟩
    have hEq1 : (fun i => t - s i - pair (P.f i - C (v i)) y) = 0 := congrArg Prod.fst hEq
    have hEq2 : ∑ i : Fin m, s i = 1 := congrArg (fun z => z.2.1) hEq
    have hEq3 : r = γ := congrArg (fun z => z.2.2) hEq
    have hfeas : (t, y) ∈ P.feasible33 v := by
      refine ⟨?_, ?_, subset_closure (interior_subset hy_int)⟩
      · intro i
        have hi := congrFun hEq1 i
        dsimp at hi
        linarith [hs_pos i]
      · have hsum : ∑ i : Fin m, (t - pair (P.f i - C (v i)) y) = 1 := by
          have : ∀ i : Fin m, t - pair (P.f i - C (v i)) y = s i := fun i => by
            have hi := congrFun hEq1 i
            dsimp at hi
            linarith
          simp_rw [this]
          exact hEq2
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum
        linarith
    have hle := hγ_le (t, y) hfeas
    linarith
  -- Apply Hahn-Banach separation
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hImg_conv hImg_open hnot_mem
  let a : Fin m → ℝ := fun i => f (Pi.single i 1, 0, 0)
  let b : ℝ := f (0, 1, 0)
  let c : ℝ := f (0, 0, 1)
  have hf_eq : ∀ z : (Fin m → ℝ) × ℝ × ℝ,
      f z = (∑ i : Fin m, a i * z.1 i) + b * z.2.1 + c * z.2.2 := by
    rintro ⟨u, α, r⟩
    have hz : (u, α, r) =
        (∑ i : Fin m, u i • (Pi.single i (1 : ℝ), (0 : ℝ), (0 : ℝ))) +
        α • ((0 : Fin m → ℝ), (1 : ℝ), (0 : ℝ)) +
        r • ((0 : Fin m → ℝ), (0 : ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext j
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hz]
    rw [map_add, map_add, map_sum, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : ∑ x : Fin m, f (u x • (Pi.single x (1 : ℝ), (0 : ℝ), (0 : ℝ))) =
        ∑ i : Fin m, a i * u i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1]
    dsimp [b, c]
    ring
  have hf_pt : f (0, 1, γ) = b + c * γ := by
    rw [hf_eq]; simp
  have hf_Ψ : ∀ x : ℝ × (Fin m → ℝ) × Tms n P.d × ℝ, x ∈ U_in →
      b + c * γ <
        x.1 * (∑ i : Fin m, a i) +
        (∑ i : Fin m, (b - a i) * x.2.1 i) -
        (∑ i : Fin m, a i * pair (P.f i - C (v i)) x.2.2.1) +
        c * x.2.2.2 := by
    intro x hx
    have hlt := hf (Ψ x) ⟨x, hx, rfl⟩
    rw [hf_pt, hf_eq] at hlt
    dsimp [Ψ] at hlt
    have hcalc : (∑ i : Fin m, a i * (x.1 - x.2.1 i - pair (P.f i - C (v i)) x.2.2.1)) +
        b * (∑ i : Fin m, x.2.1 i) + c * x.2.2.2 =
        x.1 * (∑ i : Fin m, a i) + (∑ i : Fin m, (b - a i) * x.2.1 i) -
        (∑ i : Fin m, a i * pair (P.f i - C (v i)) x.2.2.1) + c * x.2.2.2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ i : Fin m, a i * (x.1 - x.2.1 i - pair (P.f i - C (v i)) x.2.2.1) =
          (∑ i : Fin m, x.1 * a i) - (∑ i : Fin m, a i * x.2.1 i) -
          (∑ i : Fin m, a i * pair (P.f i - C (v i)) x.2.2.1) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : Fin m, (b - a i) * x.2.1 i =
          (∑ i : Fin m, b * x.2.1 i) - (∑ i : Fin m, a i * x.2.1 i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    linarith
  have hSlater_U : (tHat, sHat, yHat, tHat + 1) ∈ U_in :=
    ⟨hsHat_pos, hyHat_int, by linarith⟩
  -- (1) c ≥ 0
  have hc_nonneg : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    let B : ℝ := tHat * (∑ i : Fin m, a i) + (∑ i : Fin m, (b - a i) * sHat i) -
      (∑ i : Fin m, a i * pair (P.f i - C (v i)) yHat) + c * (tHat + 1)
    let lam : ℝ := max 0 ((B - (b + c * γ)) / (-c) + 1)
    have hlam : 0 ≤ lam := le_max_left _ _
    have hxU : (tHat, sHat, yHat, tHat + 1 + lam) ∈ U_in :=
      ⟨hsHat_pos, hyHat_int, by linarith⟩
    have hlt := hf_Ψ _ hxU
    have hB_lt : b + c * γ < B + c * lam := by
      dsimp [B] at *; linarith
    have hlam_ge : (B - (b + c * γ)) / (-c) + 1 ≤ lam := le_max_right _ _
    have hpos : 0 < -c := neg_pos.mpr hneg
    have hmul : B - (b + c * γ) + (-c) ≤ (-c) * lam := by
      have h1 := mul_le_mul_of_nonneg_left hlam_ge (le_of_lt hpos)
      have h2 : (-c) * ((B - (b + c * γ)) / (-c) + 1) = B - (b + c * γ) + (-c) := by
        have hc_ne : c ≠ 0 := ne_of_lt hneg
        field_simp [hc_ne]
        ring
      linarith
    linarith
  -- (2) c > 0 via Slater point!
  have hc_pos : 0 < c := by
    have hΨSlater : Ψ (tHat, sHat, yHat, tHat + 1) = (0, 1, tHat + 1) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i; exact hsHat_eq i
      · exact hsHat_sum
      · rfl
    have hlt := hf _ ⟨_, hSlater_U, hΨSlater⟩
    rw [hf_pt, hf_eq] at hlt
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_one] at hlt
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0] at hlt
      linarith
    exact lt_of_le_of_ne hc_nonneg hc_ne.symm
  -- (3) ∑ a_i + c = 0
  have hsum_a : (∑ i : Fin m, a i) + c = 0 := by
    let D : ℝ := (∑ i : Fin m, a i) + c
    let B : ℝ := tHat * (∑ i : Fin m, a i) + (∑ i : Fin m, (b - a i) * sHat i) -
      (∑ i : Fin m, a i * pair (P.f i - C (v i)) yHat) + c * (tHat + 1)
    have hshift : ∀ lam : ℝ, b + c * γ < B + lam * D := by
      intro lam
      have hxU : (tHat + lam, sHat, yHat, tHat + 1 + lam) ∈ U_in :=
        ⟨hsHat_pos, hyHat_int, by linarith⟩
      have hlt := hf_Ψ _ hxU
      dsimp [B, D] at *
      linarith
    by_contra hD_ne
    have hlt := hshift ((b + c * γ - B) / D)
    have hmul : (b + c * γ - B) / D * D = b + c * γ - B := div_mul_cancel₀ _ hD_ne
    linarith
  -- (4) ∀ i, a i ≤ b
  have ha_le_b : ∀ i : Fin m, a i ≤ b := by
    intro i
    by_contra hgt
    push Not at hgt
    let B : ℝ := tHat * (∑ j : Fin m, a j) + (∑ j : Fin m, (b - a j) * sHat j) -
      (∑ j : Fin m, a j * pair (P.f j - C (v j)) yHat) + c * (tHat + 1)
    let lam : ℝ := max 0 ((B - (b + c * γ)) / (a i - b) + 1)
    have hlam : 0 ≤ lam := le_max_left _ _
    let s' : Fin m → ℝ := fun j => sHat j + lam * (Pi.single i (1 : ℝ) : Fin m → ℝ) j
    have hs'_pos : ∀ j : Fin m, 0 < s' j := by
      intro j
      dsimp [s']
      by_cases hj : j = i
      · subst hj; simp; linarith [hsHat_pos j]
      · simp [hj, hsHat_pos j]
    have hxU : (tHat, s', yHat, tHat + 1) ∈ U_in := ⟨hs'_pos, hyHat_int, by linarith⟩
    have hlt := hf_Ψ _ hxU
    have hsum_s' : ∑ j : Fin m, (b - a j) * s' j =
        (∑ j : Fin m, (b - a j) * sHat j) + lam * (b - a i) := by
      dsimp [s']
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hB_lt : b + c * γ < B + lam * (b - a i) := by
      rw [hsum_s'] at hlt
      dsimp [B] at *
      linarith
    have hpos : 0 < a i - b := sub_pos.mpr hgt
    have hlam_ge : (B - (b + c * γ)) / (a i - b) + 1 ≤ lam := le_max_right _ _
    have hmul : B - (b + c * γ) + (a i - b) ≤ lam * (a i - b) := by
      have h1 := mul_le_mul_of_nonneg_right hlam_ge (le_of_lt hpos)
      have h2 : ((B - (b + c * γ)) / (a i - b) + 1) * (a i - b) =
          B - (b + c * γ) + (a i - b) := by
        field_simp [ne_of_gt hpos]
      linarith
    linarith
  -- (5) ∀ x ∈ P.K, 0 ≤ ∑ i, (-a i) * (P.obj x i - v i)
  have hK_ge : ∀ x ∈ P.K, 0 ≤ ∑ i : Fin m, (-a i) * (P.obj x i - v i) := by
    intro x hx
    let D : ℝ := ∑ i : Fin m, (-a i) * (P.obj x i - v i)
    by_contra hneg
    push Not at hneg
    let B : ℝ := tHat * (∑ j : Fin m, a j) + (∑ j : Fin m, (b - a j) * sHat j) -
      (∑ j : Fin m, a j * pair (P.f j - C (v j)) yHat) + c * (tHat + 1)
    let lam : ℝ := max 0 ((B - (b + c * γ)) / (-D) + 1)
    have hlam : 0 ≤ lam := le_max_left _ _
    have hy' : yHat + lam • monomialVector P.d x ∈ interior (momentCone P.K P.d) :=
      add_smul_mem_interior_momentCone hyHat_int (monomialVector_mem_momentCone hx) hlam
    have hxU : (tHat, sHat, yHat + lam • monomialVector P.d x, tHat + 1) ∈ U_in :=
      ⟨hsHat_pos, hy', by linarith⟩
    have hlt := hf_Ψ _ hxU
    have hpair_shift : ∑ i : Fin m, a i * pair (P.f i - C (v i)) (yHat + lam • monomialVector P.d x) =
        (∑ i : Fin m, a i * pair (P.f i - C (v i)) yHat) - lam * D := by
      simp_rw [pair_add_right, pair_smul_right, mul_add, Finset.sum_add_distrib]
      have h2 : ∑ i : Fin m, a i * (lam * pair (P.f i - C (v i)) (monomialVector P.d x)) =
          -(lam * D) := by
        dsimp [D]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pair_monomialVector _ (totalDegree_obj_sub_C P v i) x]
        simp only [map_sub, eval_C]
        change a i * (lam * (P.obj x i - v i)) = -(lam * (-a i * (P.obj x i - v i)))
        ring
      linarith
    have hB_lt : b + c * γ < B + lam * D := by
      rw [hpair_shift] at hlt
      dsimp [B] at *
      linarith
    have hpos : 0 < -D := neg_pos.mpr hneg
    have hlam_ge : (B - (b + c * γ)) / (-D) + 1 ≤ lam := le_max_right _ _
    have hmul : B - (b + c * γ) + (-D) ≤ lam * (-D) := by
      have h1 := mul_le_mul_of_nonneg_right hlam_ge (le_of_lt hpos)
      have h2 : ((B - (b + c * γ)) / (-D) + 1) * (-D) = B - (b + c * γ) + (-D) := by
        have hD_ne : D ≠ 0 := ne_of_lt hneg
        field_simp [hD_ne]
        ring
      linarith
    linarith
  -- (6) b + c * γ ≤ 0
  have hb_cγ : b + c * γ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let Kval : ℝ := (∑ i : Fin m, (b - a i)) -
      (∑ i : Fin m, a i * pair (P.f i - C (v i)) y₀) + c
    let ε : ℝ := (b + c * γ) / (|Kval| + 1)
    have hε : 0 < ε := div_pos hpos (by positivity)
    have hxU : ((0 : ℝ), fun _ : Fin m => ε, ε • y₀, ε) ∈ U_in :=
      ⟨fun _ => hε, smul_pos_mem_interior_momentCone hε hy₀_int, hε⟩
    have hlt := hf_Ψ _ hxU
    have hRHS : (0 : ℝ) * (∑ i : Fin m, a i) + (∑ i : Fin m, (b - a i) * ε) -
        (∑ i : Fin m, a i * pair (P.f i - C (v i)) (ε • y₀)) + c * ε = ε * Kval := by
      simp_rw [pair_smul_right]
      dsimp [Kval]
      rw [zero_mul, zero_add, ← Finset.sum_mul]
      have h2 : ∑ i : Fin m, a i * (ε * pair (P.f i - C (v i)) y₀) =
          ε * ∑ i : Fin m, a i * pair (P.f i - C (v i)) y₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
      ring
    rw [hRHS] at hlt
    have hle_abs : ε * Kval ≤ ε * |Kval| :=
      mul_le_mul_of_nonneg_left (le_abs_self Kval) (le_of_lt hε)
    have hlt_b : ε * |Kval| < b + c * γ := by
      dsimp [ε]
      have hden : (0 : ℝ) < |Kval| + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg Kval]
    linarith
  -- Construct feasible (w₀, w) for (3.2) with γ ≤ w₀
  let w₀ : ℝ := -b / c
  let w : Fin m → ℝ := fun i => (-a i) / c
  have hfeas32 : (w₀, w) ∈ P.feasible32 v := by
    refine ⟨?_, ?_, ?_⟩
    · have hsumw : ∑ i : Fin m, w i = 1 := by
        dsimp [w]
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
        have : - ∑ i : Fin m, a i = c := by linarith
        rw [this, div_self (ne_of_gt hc_pos)]
      linarith
    · intro i
      dsimp [w₀, w]
      exact div_le_div_of_nonneg_right (by linarith [ha_le_b i]) (le_of_lt hc_pos)
    · intro x hx
      have : ∑ i : Fin m, w i * (P.obj x i - v i) =
          (∑ i : Fin m, (-a i) * (P.obj x i - v i)) / c := by
        dsimp [w]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact div_nonneg (hK_ge x hx) (le_of_lt hc_pos)
  have hγ_le_w₀ : γ ≤ w₀ := by
    dsimp [w₀]
    rw [le_div_iff₀ hc_pos]
    linarith
  rw [hγ]
  exact le_trans (EReal.coe_le_coe_iff.mpr hγ_le_w₀) (le_sSup ⟨(w₀, w), hfeas32, rfl⟩)
