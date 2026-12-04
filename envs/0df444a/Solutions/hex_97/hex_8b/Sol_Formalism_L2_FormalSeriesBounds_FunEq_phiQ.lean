-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.phiQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:02.437208+00:00
-- url     : https://prove2.me/submissions/04e8aed4-4e9a-4e89-a576-4fdd8bf64cbc

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Theorems.hex_3c.hex_48.Thm_Formalism_L2_FormalSeriesBounds_FunEq_Tk_int
import Theorems.hex_7f.hex_00.Thm_Formalism_L2_FormalSeriesBounds_FunEq_QQ_expand
import Theorems.hex_13.hex_73.Thm_Formalism_L2_FormalSeriesBounds_FunEq_m3mul
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_3f.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_FunEq_constant_zero_triple_multiplication
import Theorems.hex_56.hex_50.Thm_Formalism_L2_FormalSeriesBounds_FunEq_index_raise_first
import Theorems.hex_d1.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_coordinate_integral
import Theorems.hex_ef.hex_3c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_integral
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
private theorem mm_zero_of_vf : V.MM (0 : C) := by
  unfold VF.MM
  rw [AddValuation.map_zero, ← WithTop.coe_zero]
  exact WithTop.coe_lt_top _
private theorem mm_add_character_germs {a b : C} (ha : V.MM a) (hb : V.MM b) : V.MM (a + b) := by
  unfold VF.MM at *
  exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add _ _ _)
private theorem mm_sum_character_germs {ι : Type} (s : Finset ι) (a : ι → C) (h : ∀ i ∈ s, V.MM (a i)) :
    V.MM (∑ i ∈ s, a i) :=
  Finset.sum_induction a (fun x => V.MM x) (fun x y hx hy => mm_add_character_germs hx hy) mm_zero_of_vf h
private theorem intS_one' {V : VF C} {σ : Type} : IntS V (1 : MvPowerSeries σ C) := by
  intro μ
  unfold VF.Ge
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · simp [AddValuation.map_one]
  · simp [AddValuation.map_zero]
private theorem intS_mul_character_germs' {V : VF C} {σ : Type} {f g : MvPowerSeries σ C} (hf : IntS V f)
    (hg : IntS V g) : IntS V (f * g) := by
  intro μ
  rw [MvPowerSeries.coeff_mul]
  unfold VF.Ge
  apply AddValuation.map_le_sum
  intro x _
  rw [AddValuation.map_mul]
  have h1 := hf x.1
  have h2 := hg x.2
  unfold VF.Ge at h1 h2
  simpa using add_le_add h1 h2
private theorem intS_pow' {V : VF C} {σ : Type} {f : MvPowerSeries σ C} (hf : IntS V f) (k : ℕ) :
    IntS V (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact intS_one'
  | succ k ih => rw [pow_succ]; exact intS_mul_character_germs' ih hf
private theorem intS_ev_of_z0_of_intS {V : VF C} {m n : ℕ} {a : Fin m → Pt C n dd} (ha : Z0 a)
    (hi : ∀ k j, IntS V (a k j)) {f : PS C m dd} (hf : IntS V f) : IntS V (ev a f) := by
  have hs : MvPowerSeries.HasSubst (fun p : Fin m × Fin dd => a p.1 p.2) := by
    first
    | exact MvPowerSeries.hasSubst_of_constantCoeff_zero (fun p => ha p.1 p.2)
    | exact MvPowerSeries.HasSubst.of_constantCoeff_zero' (fun p => ha p.1 p.2)
    | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent (fun p => by rw [ha p.1 p.2]; exact IsNilpotent.zero)
    | exact MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun p => by rw [ha p.1 p.2]; exact IsNilpotent.zero)
  intro e
  show V.Ge 0 (coeff e (MvPowerSeries.subst (fun p : Fin m × Fin dd => a p.1 p.2) f))
  rw [MvPowerSeries.coeff_subst hs, finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite hs f e)]
  unfold VF.Ge
  apply AddValuation.map_le_sum
  intro d _
  rw [smul_eq_mul, AddValuation.map_mul]
  have hd : IntS V (d.prod fun s k => (fun p : Fin m × Fin dd => a p.1 p.2) s ^ k) := by
    unfold Finsupp.prod
    exact Finset.prod_induction _ (fun g => IntS V g) (fun x y hx hy => intS_mul_character_germs' hx hy) intS_one'
      (fun s _ => intS_pow' (hi s.1 s.2) _)
  have h1 := hf d
  have h2 := hd e
  unfold VF.Ge at h1 h2
  simpa using add_le_add h1 h2
private theorem mm_mul_of_ge_zero_of_mm {a b : C} (ha : V.Ge 0 a) (hb : V.MM b) : V.MM (a * b) := by
  unfold VF.MM at *
  unfold VF.Ge at ha
  rw [AddValuation.map_mul]
  have ha' : (0 : WithTop ℝ) ≤ V.v a := by simpa using ha
  exact lt_of_lt_of_le hb (le_add_of_nonneg_left ha')
end Formalism.L2.FormalSeriesBounds.FunEq
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) (u : Fin dd → C) (hu : ∀ i, V.Ge 0 (u i)) (hV1 : Y.FirstVanishingAt u)
    (γ : Fin 2 × Fin dd →₀ ℕ) : V.MM (Phi V u (QQ Y) γ) := by
  have hzi : ∀ k i, IntS V ((![m3 Y.B.G V.l, p3 1, p3 2] : Fin 3 → Pt C 3 dd) k i) := by
    intro k i
    fin_cases k
    · exact triple_multiplication_integral Y.B.G Y.intF V.l i
    · exact triple_coordinate_integral 1 i
    · exact triple_coordinate_integral 2 i
  have hIT : ∀ k, IntS V (ev (![m3 Y.B.G V.l, p3 1, p3 2] : Fin 3 → Pt C 3 dd) (Tk Y.B.ph2 k)) :=
    fun k => intS_ev_of_z0_of_intS (constant_zero_triple_multiplication Y) hzi (Tk_int Y.intPh2 k)
  have alg : ∀ (A : Fin dd → Fin dd → C) (B : Fin dd → Fin dd → C) (t : Fin dd → C) (w : Fin dd → C),
      ∑ i, w i * ∑ k, A i k = ∑ i, ∑ k, w i * (A i k - B k i * t k) + ∑ k, t k * ∑ i, B k i * w i := by
    intro A B t w
    have h1 : ∀ i, w i * ∑ k, A i k = ∑ k, w i * (A i k - B k i * t k) + ∑ k, w i * (B k i * t k) := by
      intro i
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib,
      Finset.sum_comm (f := fun i k => w i * (B k i * t k))]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hA : ∀ i, coeff (ix i V.l γ) (1 + ∑ k, m3 Y.B.G V.l k *
      ev (![m3 Y.B.G V.l, p3 1, p3 2] : Fin 3 → Pt C 3 dd) (Tk Y.B.ph2 k)) =
      ∑ k, coeff (ix i V.l γ) (m3 Y.B.G V.l k * ev (![m3 Y.B.G V.l, p3 1, p3 2] : Fin 3 → Pt C 3 dd)
        (Tk Y.B.ph2 k)) := by
    intro i
    rw [map_add, map_sum, MvPowerSeries.coeff_one, if_neg, zero_add]
    intro h
    have h2 := congrArg (fun p => p ((0 : Fin 3), i)) h
    simp [index_raise_first] at h2
    exact V.l_prime.ne_zero h2
  unfold Phi
  rw [QQ_expand Y]
  simp only [hA]
  rw [alg _ (fun k i => coeff (Finsupp.single ((0 : Fin 1), i) V.l) (mulL Y.B.G.F V.l k))
    (fun k => coeff (γ.mapDomain (up 2)) (ev (![m3 Y.B.G V.l, p3 1, p3 2] : Fin 3 → Pt C 3 dd) (Tk Y.B.ph2 k)))]
  apply mm_add_character_germs
  · apply mm_sum_character_germs
    intro i _
    apply mm_sum_character_germs
    intro k _
    have hul : V.Ge 0 (u i ^ V.l) := by
      unfold VF.Ge
      rw [AddValuation.map_pow]
      have h0 : (0 : WithTop ℝ) ≤ V.v (u i) := by simpa [VF.Ge] using hu i
      simpa using nsmul_nonneg h0 V.l
    exact mm_mul_of_ge_zero_of_mm hul (m3mul Y k i γ (hIT k))
  · apply mm_sum_character_germs
    intro k _
    exact mm_mul_of_ge_zero_of_mm (hIT k _) (hV1 k)
end Formalism.L2.FormalSeriesBounds.FunEq
