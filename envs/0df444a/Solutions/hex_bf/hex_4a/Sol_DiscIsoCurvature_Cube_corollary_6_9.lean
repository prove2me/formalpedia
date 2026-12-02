-- Prove2me | solution 1 for DiscIsoCurvature.Cube.corollary_6_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:08:20.92884+00:00
-- url     : https://prove2.me/submissions/6890f450-9983-42e3-84e2-64cca887bd51
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c8.hex_62.Def_DiscIsoCurvature_Cube_Basic
import Definitions.hex_aa.hex_87.Def_DiscIsoCurvature_Cube_Semigroup
import Definitions.hex_57.hex_e2.Def_DiscIsoCurvature_Cube_Curvature
import Definitions.hex_25.hex_3f.Def_DiscIsoCurvature_Cube_Influence
import Definitions.hex_62.hex_11.Def_DiscIsoCurvature_Cube_Dobrushin
import Theorems.hex_aa.hex_64.Thm_DiscIsoCurvature_Cube_theorem_6_8

section
namespace DiscIsoCurvature.Cube.Dev.Common

theorem flip_flip {n : ℕ} (x : BoolCube n) (i : Fin n) : flip (flip x i) i = x := by
  unfold flip
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem flip_ne {n : ℕ} (x : BoolCube n) (i : Fin n) : flip x i ≠ x := by
  intro h
  have := congrFun h i
  unfold flip at this
  simp at this

theorem flip_apply_self {n : ℕ} (x : BoolCube n) (i : Fin n) : flip x i i = !x i := by
  simp [flip]

theorem flip_bijective {n : ℕ} (i : Fin n) : Function.Bijective (fun x : BoolCube n => flip x i) :=
  Function.Involutive.bijective (fun x => flip_flip x i)

theorem wStar_pos {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (x : BoolCube n) :
    0 < wStar μ i x := by
  unfold wStar
  exact Real.sqrt_pos.2 (div_pos (hμ _) (hμ _))

theorem qStar_eq {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    qStar μ i x = wStar μ i x / 2 := by unfold qStar wStar; ring

end DiscIsoCurvature.Cube.Dev.Common
end

section
namespace DiscIsoCurvature.Cube.Dev.E39
open Common

theorem w_sq {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (x : BoolCube n) :
    wStar μ i x ^ 2 = μ (flip x i) / μ x := by
  unfold wStar
  rw [Real.sq_sqrt (div_pos (hμ _) (hμ _)).le]

end DiscIsoCurvature.Cube.Dev.E39
end

section
namespace DiscIsoCurvature.Cube.Dev.C69
open Common

theorem sum_cond {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    ∑ c : Bool, μ (Function.update x i c) = μ x + μ (flip x i) := by
  have hb : ∀ g : Bool → ℝ, ∑ c, g c = g (x i) + g (!x i) := by
    intro g; rw [Fintype.sum_bool]; cases x i <;> simp [add_comm]
  rw [hb, Function.update_eq_self]; rfl

theorem condMarginal_self {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    condMarginal μ i x (x i) = μ x / (μ x + μ (flip x i)) := by
  unfold condMarginal
  rw [Function.update_eq_self, sum_cond]

theorem condMarginal_flip {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    condMarginal μ i (flip x i) ((flip x i) i) = μ (flip x i) / (μ x + μ (flip x i)) := by
  rw [condMarginal_self, Common.flip_flip, add_comm]

theorem cond_iff {n : ℕ} (i : Fin n) (y z : BoolCube n) :
    (∀ k, k ≠ i → z k = y k) ↔ (z = y ∨ z = flip y i) := by
  constructor
  · intro h
    by_cases hz : z i = y i
    · left; funext k; by_cases hk : k = i
      · subst hk; exact hz
      · exact h k hk
    · right; funext k; by_cases hk : k = i
      · subst hk
        rw [flip_apply_self]
        cases hy : y k <;> cases hzk : z k <;> simp_all
      · rw [h k hk]; simp [flip, Function.update_of_ne hk]
  · rintro (h | h) k hk
    · rw [h]
    · rw [h]; simp [flip, Function.update_of_ne hk]

theorem gibbs_term {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (f : BoolCube n → ℝ)
    (y : BoolCube n) :
    ∑ z, (if ∀ k, k ≠ i → z k = y k then condMarginal μ i z (z i) else 0) * f z =
      μ y / (μ y + μ (flip y i)) * f y + μ (flip y i) / (μ y + μ (flip y i)) * f (flip y i) := by
  have hne : flip y i ≠ y := flip_ne y i
  have h : ∀ z : BoolCube n, (if ∀ k, k ≠ i → z k = y k then condMarginal μ i z (z i) else 0) * f z
      = (if z = y then condMarginal μ i y (y i) * f y else 0) +
        (if z = flip y i then condMarginal μ i (flip y i) ((flip y i) i) * f (flip y i) else 0) := by
    intro z
    by_cases h1 : z = y
    · rw [h1, if_pos ((cond_iff i y y).2 (Or.inl rfl)), if_pos rfl, if_neg hne.symm, add_zero]
    · by_cases h2 : z = flip y i
      · rw [h2, if_pos ((cond_iff i y (flip y i)).2 (Or.inr rfl)), if_neg hne, if_pos rfl, zero_add]
      · have : ¬ (∀ k, k ≠ i → z k = y k) := fun hh => by
          rcases (cond_iff i y z).1 hh with h | h
          · exact h1 h
          · exact h2 h
        rw [if_neg this, if_neg h1, if_neg h2, zero_mul, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [condMarginal_self, condMarginal_flip]

noncomputable def mm {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (y : BoolCube n) : ℝ :=
  μ y * μ (flip y i) / (μ y + μ (flip y i))

theorem mm_flip {n : ℕ} (μ : BoolCube n → ℝ) (i : Fin n) (y : BoolCube n) :
    mm μ i (flip y i) = mm μ i y := by
  unfold mm
  rw [Common.flip_flip, mul_comm, add_comm]

theorem gibbs_mulVec {n : ℕ} (μ : BoolCube n → ℝ) (f : BoolCube n → ℝ) (y : BoolCube n) :
    (gibbsSampler μ).mulVec f y = (1 / (n : ℝ)) * ∑ i,
      (μ y / (μ y + μ (flip y i)) * f y + μ (flip y i) / (μ y + μ (flip y i)) * f (flip y i)) := by
  simp only [Matrix.mulVec, dotProduct, gibbsSampler]
  calc ∑ z, 1 / (n : ℝ) * (∑ i, if ∀ k, k ≠ i → z k = y k then condMarginal μ i z (z i) else 0) * f z
      = ∑ z, ∑ i, 1 / (n : ℝ) *
          ((if ∀ k, k ≠ i → z k = y k then condMarginal μ i z (z i) else 0) * f z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, 1 / (n : ℝ) * ∑ z,
          ((if ∀ k, k ≠ i → z k = y k then condMarginal μ i z (z i) else 0) * f z) := by
        rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ = _ := by
        rw [← Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun i _ => gibbs_term μ i f y

theorem n_gD {n : ℕ} (hn : 1 ≤ n) (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (f : BoolCube n → ℝ) :
    (n : ℝ) * gibbsDirichlet μ f =
      ∑ i, ∑ y, mm μ i y * (f y * (f y - f (flip y i))) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold gibbsDirichlet expect
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpt : ∀ i, μ y / (μ y + μ (flip y i)) * f y + μ (flip y i) / (μ y + μ (flip y i)) * f (flip y i)
      = f y - μ (flip y i) / (μ y + μ (flip y i)) * (f y - f (flip y i)) := by
    intro i
    have h1 := hμ y; have h2 := hμ (flip y i)
    field_simp; ring
  beta_reduce
  rw [gibbs_mulVec]
  simp only [hpt]
  have : (n : ℝ) * (μ y * (f y * (f y - 1 / (n : ℝ) * ∑ i,
      (f y - μ (flip y i) / (μ y + μ (flip y i)) * (f y - f (flip y i)))))) =
      μ y * (f y * ((n : ℝ) * f y - ∑ i, (f y - μ (flip y i) / (μ y + μ (flip y i)) *
        (f y - f (flip y i))))) := by
    field_simp
  rw [this, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_sub_cancel]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mm
  have h1 := hμ y; have h2 := hμ (flip y i)
  field_simp

theorem sym_sum {n : ℕ} (μ : BoolCube n → ℝ) (f : BoolCube n → ℝ) (i : Fin n) :
    ∑ y, mm μ i y * (f y * (f y - f (flip y i))) = (1 / 2) * ∑ y, mm μ i y * (f y - f (flip y i)) ^ 2 := by
  have h := (flip_bijective (n := n) i).sum_comp (fun y => mm μ i y * (f y * (f y - f (flip y i))))
  simp only [mm_flip, Common.flip_flip] at h
  have : ∑ y, mm μ i y * (f y - f (flip y i)) ^ 2 =
      ∑ y, mm μ i y * (f y * (f y - f (flip y i))) + ∑ y, mm μ i y * (f (flip y i) * (f (flip y i) - f y)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [this, h]; ring

end DiscIsoCurvature.Cube.Dev.C69
end

section
namespace DiscIsoCurvature.Cube.Dev.C69
open Common

theorem mm_le {n : ℕ} (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (i : Fin n) (y : BoolCube n) :
    mm μ i y ≤ μ y * qStar μ i y := by
  have hr := wStar_pos μ hμ i y
  have hsq : μ (flip y i) = wStar μ i y ^ 2 * μ y := by
    have := Dev.E39.w_sq μ hμ i y
    have h0 := (hμ y).ne'
    rw [this]; field_simp
  unfold mm
  rw [hsq, qStar_eq]
  have h1 := hμ y
  set r := wStar μ i y
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hr.le (sq_nonneg (r - 1))) (pow_pos h1 2).le]

theorem nGD_le {n : ℕ} (hn : 1 ≤ n) (μ : BoolCube n → ℝ) (hμ : ∀ x, 0 < μ x) (f : BoolCube n → ℝ) :
    (n : ℝ) * gibbsDirichlet μ f ≤ expect μ (fun x => gamma (unitWeight n) (qStar μ) f f x) := by
  rw [n_gD hn μ hμ]
  simp only [sym_sum]
  unfold expect gamma gammaI unitWeight
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i => μ x * _)]
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.sum_le_sum fun y _ => ?_
  have := mm_le μ hμ i y
  have hq : qStar μ i y = (1 / 2) * Real.sqrt (μ (flip y i) / μ y) := rfl
  nlinarith [sq_nonneg (f y - f (flip y i)), mul_nonneg (sub_nonneg.2 this) (sq_nonneg (f y - f (flip y i)))]

end DiscIsoCurvature.Cube.Dev.C69
end

section
namespace DiscIsoCurvature.Cube

theorem chk_corollary_6_9 {n : ℕ} (hn : 1 ≤ n) (μ : BoolCube n → ℝ) (hμ : IsFullDist μ) (b : ℝ)
    (hR : specNorm (dobrushinMatrix μ) < 1) (hb : IsBBounded b (wStar μ)) :
    LSI μ (qStar μ) (b ^ 2 * (1 - specNorm (dobrushinMatrix μ)) ^ 2 / (1 + b ^ 2)) := by
  have hμ' : ∀ x, 0 < μ x := hμ.1
  have hdist : IsDist μ := ⟨fun x => (hμ.1 x).le, hμ.2⟩
  let i0 : Fin n := ⟨0, hn⟩
  let x0 : BoolCube n := fun _ => true
  have hb0 : 0 < b := by
    by_contra h
    push_neg at h
    have h1 := (hb i0 x0).2
    have h2 : 1 / b ≤ 0 := one_div_nonpos.2 h
    have := Dev.Common.wStar_pos μ hμ' i0 x0
    linarith
  set R := specNorm (dobrushinMatrix μ) with hRdef
  have hR1 : 0 < 1 - R := by linarith
  have hρ : 0 < b ^ 2 * (1 - R) ^ 2 / (1 + b ^ 2) := by positivity
  -- lower bound on α
  have hαlow : b ^ 2 / (1 + b ^ 2) ≤ minCondMarginal μ := by
    unfold minCondMarginal
    haveI : Nonempty (Fin n × (Fin n → Bool)) := ⟨(i0, x0)⟩
    refine le_ciInf fun p => ?_
    obtain ⟨i, x⟩ := p
    show b ^ 2 / (1 + b ^ 2) ≤ condMarginal μ i x (x i)
    rw [Dev.C69.condMarginal_self]
    have hw := (hb i x).2
    have hsq : μ (flip x i) = wStar μ i x ^ 2 * μ x := by
      have := Dev.E39.w_sq μ hμ' i x
      have h0 := (hμ' x).ne'
      rw [this]; field_simp
    have hwp := Dev.Common.wStar_pos μ hμ' i x
    have hw2 : wStar μ i x ^ 2 ≤ (1 / b) ^ 2 := pow_le_pow_left₀ hwp.le hw 2
    have h1 := hμ' x
    rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : wStar μ i x ^ 2 * b ^ 2 ≤ 1 := by
      calc _ ≤ (1 / b) ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right hw2 (by positivity)
        _ = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this h1.le]
  have hα0 : 0 < minCondMarginal μ := lt_of_lt_of_le (by positivity) hαlow
  refine ⟨hρ, fun f => ?_⟩
  have h68 := theorem_6_8 (X := Bool) μ hdist hR hα0 f
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set α := minCondMarginal μ with hαdef
  set E := expect μ (fun x => gamma (unitWeight n) (qStar μ) f f x) with hE
  have hgd := Dev.C69.nGD_le hn μ hμ' f
  have hE0 : 0 ≤ E := by
    rw [hE]; unfold expect gamma gammaI unitWeight
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hμ' x).le (Finset.sum_nonneg fun i _ => ?_)
    have hq : 0 ≤ qStar μ i x := by
      unfold qStar; positivity
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2 * 1) hq) (mul_self_nonneg (f (flip x i) - f x))
    nlinarith [this]
  have hent : ent μ (fun x => f x ^ 2) ≤
      2 / (α * (1 - R) ^ 2) * ((n : ℝ) * gibbsDirichlet μ f) := by
    have := mul_le_mul_of_nonneg_left h68 hnR.le
    rw [← mul_assoc, mul_one_div_cancel hnR.ne', one_mul] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hcoef : 2 / (α * (1 - R) ^ 2) ≤ 2 / (b ^ 2 * (1 - R) ^ 2 / (1 + b ^ 2)) := by
    apply div_le_div_of_nonneg_left (by norm_num) hρ
    have : b ^ 2 * (1 - R) ^ 2 / (1 + b ^ 2) = b ^ 2 / (1 + b ^ 2) * (1 - R) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hαlow (by positivity)
  have hc0 : 0 ≤ 2 / (α * (1 - R) ^ 2) := by positivity
  calc ent μ (fun x => f x ^ 2) ≤ 2 / (α * (1 - R) ^ 2) * ((n : ℝ) * gibbsDirichlet μ f) := hent
    _ ≤ 2 / (α * (1 - R) ^ 2) * E := mul_le_mul_of_nonneg_left hgd hc0
    _ ≤ 2 / (b ^ 2 * (1 - R) ^ 2 / (1 + b ^ 2)) * E := mul_le_mul_of_nonneg_right hcoef hE0

end DiscIsoCurvature.Cube
end

theorem solution : type_of% @DiscIsoCurvature.Cube.chk_corollary_6_9 := @DiscIsoCurvature.Cube.chk_corollary_6_9
