-- Prove2me | solution 1 for MonotoneMVJump.Compare.eq_39
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:56:54.682236+00:00
-- url     : https://prove2.me/submissions/bebf2b91-75ad-4cfa-89e3-30657792fa99
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE
import Theorems.hex_74.hex_7a.Thm_MonotoneMVJump_Compare_theorem_6
import Theorems.hex_08.hex_99.Thm_MonotoneMVJump_Compare_rep_37
import Theorems.hex_6f.hex_53.Thm_MonotoneMVJump_Compare_moments_RT

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.T8Aux

/-- `(−1/f)'/(−1/f) = −f'/f` at a point where `f ≠ 0`, with Mathlib's `deriv` convention. -/
lemma deriv_neg_inv_div (f : ℝ → ℝ) (w : ℝ) (hf : f w ≠ 0) :
    deriv (fun v => -1 / f v) w / (-1 / f w) = -(deriv f w / f w) := by
  by_cases hd : DifferentiableAt ℝ f w
  · have h1 : (fun v => -1 / f v) = fun v => -(f v)⁻¹ := by
      funext v; rw [neg_div, one_div]
    rw [h1, deriv.fun_neg, deriv_fun_inv'' hd hf]
    field_simp
  · have h0 : deriv f w = 0 := deriv_zero_of_not_differentiableAt hd
    have hd' : ¬ DifferentiableAt ℝ (fun v => -1 / f v) w := by
      intro h
      apply hd
      have hne : (-1 / f w) ≠ 0 := by
        rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero hf)
      have := (differentiableAt_const (-1 : ℝ)).fun_div h hne
      have heq : (fun v => -1 / (-1 / f v)) = f := by
        funext v
        by_cases hv : f v = 0
        · simp [hv]
        · field_simp
      rwa [heq] at this
    rw [deriv_zero_of_not_differentiableAt hd', h0]
    simp

end MonotoneMVJump.Compare.T8Aux

open MonotoneMVJump.Compare

/-- `E(X − D)² = Var X + (E X − D)²` for `X ∈ L²`. -/
lemma sq_dev_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) (D : ℝ) :
    ∫ ω, (X ω - D) ^ 2 ∂P = variance X P + (∫ ω, X ω ∂P - D) ^ 2 := by
  have hi : Integrable X P := hX.integrable one_le_two
  have hi2 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  rw [variance_eq_sub hX]
  have e : (fun ω => (X ω - D) ^ 2) = fun ω => X ω ^ 2 - 2 * D * X ω + D ^ 2 := by
    funext ω; ring
  rw [e, integral_add (f := fun ω => X ω ^ 2 - 2 * D * X ω) (hi2.sub (hi.const_mul _))
      (integrable_const _),
    integral_sub (f := fun ω => X ω ^ 2) (g := fun ω => 2 * D * X ω) hi2 (hi.const_mul _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have e2 : P[X ^ 2] = ∫ ω, X ω ^ 2 ∂P := rfl
  have e1 : P[X] = ∫ ω, X ω ∂P := rfl
  rw [e2, e1]; ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G)
    (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : M.IsFactor t z Z)
    (θ : ℝ) (hθ : 0 < θ) (x : ℝ) (R : ℝ≥0 → Ω → ℝ) (hR : IsRProcess M G t Z R)
    (hER : ∫ ω, R M.T ω ∂M.P ≠ 1) (hVar : 0 < variance (R M.T) M.P) :
    (∃ π X : ℝ≥0 → Ω → ℝ,
        (∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
          π s ω = mvStrategy39 M G (Dstar M.P θ x R M.T) Z X s ω) ∧ M.AdmB t x Z π X) ∧
      ∀ π X : ℝ≥0 → Ω → ℝ,
        (∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
          π s ω = mvStrategy39 M G (Dstar M.P θ x R M.T) Z X s ω) → M.AdmB t x Z π X →
        ((M.mvU θ (X M.T) : ℝ) : EReal) = M.mvValue t θ x Z := by
  have hP : IsProbabilityMeasure M.P := hM.prob
  obtain ⟨F, hF⟩ := hG
  have hG : IsGSolution M G := ⟨F, hF⟩
  have hGne : ∀ w v, G w v ≠ 0 := fun w v => by
    rw [hF.hopf_cole]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  have hGneg : G z t < 0 := by rw [hF.hopf_cole]; exact neg_neg_of_pos (Real.exp_pos _)
  -- the two feedbacks agree
  have hbr : ∀ D (X : ℝ≥0 → Ω → ℝ) s ω,
      mvStrategy39 M G D Z X s ω = problem3Strategy M G D Z X s ω := by
    intro D X s ω
    unfold mvStrategy39 problem3Strategy
    have hb : dz (Hf G) (Z s ω) s / Hf G (Z s ω) s
        = -(dz G (Z s ω) s / G (Z s ω) s) := by
      unfold dz Hf
      exact T8Aux.deriv_neg_inv_div (fun w => G w s) (Z s ω) (hGne _ _)
    rw [mul_div_assoc, hb, mul_div_assoc]
    ring
  -- moments of `R_T`
  obtain ⟨h1, h2⟩ := moments_RT M hM hP1 G hG t ht z Z hZ R hR
  set H := Hf G z t with hHdef
  have hHG : H * G z t = -1 := by
    have := hGne z t
    simp only [H, Hf]; field_simp
  have hHpos : 0 < H := by
    simp only [H, Hf]; exact div_pos_of_neg_of_neg (by norm_num) hGneg
  have hmeas : AEStronglyMeasurable (R M.T) M.P :=
    ((hR.1 M.T).mono (M.filt.le M.T)).aestronglyMeasurable
  have hint2 : Integrable (fun ω => R M.T ω ^ 2) M.P := by
    by_contra hc
    rw [integral_undef hc] at h2
    exact hHpos.ne' h2.symm
  have hL2 : MemLp (R M.T) 2 M.P := (memLp_two_iff_integrable_sq hmeas).mpr hint2
  have hint : Integrable (R M.T) M.P := hL2.integrable one_le_two
  have hvar : variance (R M.T) M.P = H - H ^ 2 := by
    rw [variance_eq_sub hL2]
    have e2 : M.P[R M.T ^ 2] = ∫ ω, R M.T ω ^ 2 ∂M.P := rfl
    have e1 : M.P[R M.T] = ∫ ω, R M.T ω ∂M.P := rfl
    rw [e2, e1, h1, h2]
  have hH1 : H < 1 := by
    have : 0 < H - H ^ 2 := hvar ▸ hVar
    nlinarith
  have hD : Dstar M.P θ x R M.T = x - G z t / θ := by
    unfold Dstar
    rw [hvar, h1]
    have hq : (1 - H) / (H - H ^ 2) = 1 / H := by
      rw [show H - H ^ 2 = H * (1 - H) by ring]
      field_simp [hHpos.ne', (sub_pos.mpr hH1).ne']
    have hq2 : 1 / H = -G z t := by
      field_simp [hHpos.ne']; linarith
    rw [hq, hq2]; ring
  -- the utility of a (39)-pair
  have hUstar : ∀ π X, (∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
      π s ω = mvStrategy39 M G (Dstar M.P θ x R M.T) Z X s ω) → M.AdmB t x Z π X →
      M.mvU θ (X M.T) = x + (1 - H) / (2 * θ * H) := by
    intro π X hπ hX
    have hπ' : ∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
        π s ω = problem3Strategy M G (Dstar M.P θ x R M.T) Z X s ω := by
      filter_upwards [hπ] with ω hω s hts hsT
      rw [hω s hts hsT, hbr]
    have hae := rep_37 M hM hP1 G hG t ht z Z hZ x _ π X hπ' hX R hR M.T ht.le le_rfl
    rw [hD] at hae
    unfold Market.mvU
    rw [integral_congr_ae hae, variance_congr hae,
      integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
      variance_const_add (hmeas.const_mul _), variance_const_mul, hvar, h1]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hG' : G z t = -1 / H := by field_simp [hHpos.ne']; linarith
    rw [hG']
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · obtain ⟨π, X, hπ, hX⟩ := (theorem_6 M hM hP1 G hG t ht z Z hZ x (Dstar M.P θ x R M.T)).1
    refine ⟨π, X, ?_, hX⟩
    filter_upwards [hπ] with ω hω s hts hsT
    rw [hω s hts hsT, hbr]
  · intro π X hπ hX
    rw [hUstar π X hπ hX]
    apply le_antisymm
    · exact le_iSup_of_le π (le_iSup_of_le X (le_iSup_of_le hX (by rw [hUstar π X hπ hX])))
    · -- every admissible strategy has utility at most `x + (1 − H)/(2θH)`
      refine iSup_le fun π' => iSup_le fun X' => iSup_le fun hX' => ?_
      rw [EReal.coe_le_coe_iff]
      -- `X'_T ∈ L²`
      have hmX : AEStronglyMeasurable (X' M.T) M.P :=
        ((hX'.2.1.1 M.T).mono (M.filt.le M.T)).aestronglyMeasurable
      have hL2X : MemLp (X' M.T) 2 M.P := by
        refine ⟨hmX, ?_⟩
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
        refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hX'.2.2
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
        unfold Market.supSq
        exact le_iSup₂_of_le M.T ⟨ht.le, le_rfl⟩ le_rfl
      set A := ∫ ω, X' M.T ω ∂M.P
      set V := variance (X' M.T) M.P
      -- Problem 3 bound at the target `D = A + c`, `c = −H(x − A)/(1 − H)`
      set c := -(H * (x - A)) / (1 - H)
      have hP3 := (theorem_6 M hM hP1 G hG t ht z Z hZ x (A + c)).2.2
      have hle : ((-(x - (A + c)) ^ 2 / G z t : ℝ) : EReal) ≤ ((M.JD (A + c) X' : ℝ) : EReal) := by
        rw [← hP3]
        exact iInf_le_of_le π' (iInf_le_of_le X' (iInf_le_of_le hX' le_rfl))
      rw [EReal.coe_le_coe_iff] at hle
      unfold Market.JD at hle
      rw [sq_dev_eq hL2X] at hle
      -- `V ≥ H (x − A)²/(1 − H)`
      have hG' : G z t = -1 / H := by field_simp [hHpos.ne']; linarith
      rw [hG'] at hle
      have h1H : 0 < 1 - H := sub_pos.mpr hH1
      have hVlow : H * (x - A) ^ 2 / (1 - H) ≤ V := by
        have e : -(x - (A + c)) ^ 2 / (-1 / H) = H * (x - (A + c)) ^ 2 := by
          field_simp [hHpos.ne']
        rw [e] at hle
        have e2 : H * (x - (A + c)) ^ 2 - (A - (A + c)) ^ 2 = H * (x - A) ^ 2 / (1 - H) := by
          simp only [c]; field_simp; ring
        linarith
      unfold Market.mvU
      change A - θ / 2 * V ≤ _
      -- maximise `A − (θ/2) H (A − x)²/(1 − H)` over `A`
      have key : A - θ / 2 * (H * (x - A) ^ 2 / (1 - H)) ≤ x + (1 - H) / (2 * θ * H) := by
        have e : x + (1 - H) / (2 * θ * H) - (A - θ / 2 * (H * (x - A) ^ 2 / (1 - H)))
            = θ * H / (2 * (1 - H)) * (A - x - (1 - H) / (θ * H)) ^ 2 := by
          field_simp; ring
        have : 0 ≤ θ * H / (2 * (1 - H)) * (A - x - (1 - H) / (θ * H)) ^ 2 := by positivity
        linarith
      have : θ / 2 * (H * (x - A) ^ 2 / (1 - H)) ≤ θ / 2 * V :=
        mul_le_mul_of_nonneg_left hVlow (by positivity)
      linarith
