-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.normalForm_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:41:25.32492+00:00
-- url     : https://prove2.me/submissions/7958eafc-c82f-48e9-85a0-a5555235a21a

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_4f.hex_30.Thm_GlobalTheory_HalfTranslate_exists_int_dot
import Theorems.hex_2f.hex_5a.Thm_GlobalTheory_HalfTranslate_thetaChar_half
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_HalfTranslate_val_zpow_eq
import Theorems.hex_5f.hex_81.Thm_GlobalTheory_HalfTranslate_gm_unitOn
import Theorems.hex_e4.hex_9a.Thm_GlobalTheory_HalfTranslate_gw_eq_toStalk
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_HalfTranslate_isoVal_ne
import Theorems.hex_c0.hex_2d.Thm_GlobalTheory_HalfTranslate_val_of_germ
import Theorems.hex_97.hex_9e.Thm_GlobalTheory_HalfTranslate_frame_law
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_HalfTranslate_isLift_double
import Theorems.hex_cd.hex_70.Thm_GlobalTheory_HalfTranslate_genVal_double
import Theorems.hex_e2.hex_57.Thm_GlobalTheory_HalfTranslate_frAt_ne
import Theorems.hex_f9.hex_a6.Thm_GlobalTheory_HalfTranslate_val_eq_toStalk
import Theorems.hex_c9.hex_5c.Thm_GlobalTheory_HalfTranslate_exists_transport
import Theorems.hex_65.hex_22.Thm_GlobalTheory_HalfTranslate_isDiff_comp
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_79.hex_74.Thm_GlobalTheory_FrameValue_genVal_ne_zero
import Theorems.hex_3c.hex_52.Thm_GlobalTheory_FrameValue_genVal_rig
import Theorems.hex_b4.hex_67.Thm_GlobalTheory_FrameValue_le_chartAt
import Theorems.hex_20.hex_ab.Thm_GlobalTheory_LevelDict_isLevel_thetaChar
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_f0.hex_c2.Thm_P2M_GlobalTheory_FrameValue_valAt__gen_b257caf834b5
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
open FrameValue
namespace GlobalTheory.HalfTranslate
theorem _root_.solution : Out.Laws → ThetaUnifAV → ∀ (x x' : KeyIn ℂ) (g : ℕ) (h : x.P.g = g) (u : HolUnif x.P.A x.P.L g) (τ : Matrix (Fin g) (Fin g) ℂ) (a b a' b' : Fin g → ℂ) (m n : Fin g → ℤ) (ν : ℂˣ), charHalf g a b → charHalf g a' b' → Wit x h u τ a b → (∀ i, ∃ k : ℤ, a' i = a i + n i / 2 + k) → (∀ i, ∃ k : ℤ, b' i = b i + m i / 2 + k) → IsTrl x' x (u.ex (frac τ 2 m n)) ν → ∃ (h' : x'.P.g = g) (u' : HolUnif x'.P.A x'.P.L g) (φ : x'.P.A ≅ x.P.A) (c : ℂ), IsMonHom φ.hom ∧ (∀ z, u'.ex z ≫ φ.hom = u.ex z) ∧ c ^ 8 * (ν : ℂ) ^ 2 = 1 ∧ (∀ z, z ∈ u'.Λ ↔ z ∈ u.Λ) ∧ u'.IsRig x'.rig ∧ u'.IsFn x'.th (fun z => c * thetaChar τ a' b' z) ∧ ∀ i : Fin g, u'.IsDiff (Pi.single i (2 * Real.pi * Complex.I)⁻¹) (x'.v (i.cast h'.symm)) := by
  intro _ _ x x' g h u τ a b a' b' m n ν hab hab' ⟨hs, hp, hΛ, hrig, hth, hv⟩ ha hb hT
  have hL := x.P.isLB
  have hL' := x'.P.isLB
  haveI := x.P.isAb.comm
  obtain ⟨hθ, hθ0⟩ := LevelDict.isLevel_thetaChar hs hp hab
  obtain ⟨d, hd8, hd⟩ := thetaChar_half hs hab hab' ha hb
  generalize hz₀ : frac τ 2 m n = z₀ at hd hT
  obtain ⟨φ, hg, w, mu, rp, _, hφ, hw, hmu, hrp, c1, c2, c3, c4, c5⟩ := hT
  have law := fun (m n : Fin g → ℤ) => frame_law u hθ.1 hθ0 (by fun_prop) hth ((hΛ _).2 ⟨m, n, rfl⟩) (hθ.2 m n)
  have hG := genVal_double u hL hmu (fun l hl z => by
    obtain ⟨m, n, rfl⟩ := (hΛ l).1 hl
    refine ⟨_, fun i hi => law m n i z hi, fun i hi => (law (m + m) (n + n) i (z + z) hi).trans ?_⟩
    obtain ⟨p, hp⟩ := exists_int_dot hab.1 m
    obtain ⟨q, hq⟩ := exists_int_dot hab.2 n
    have e : ∀ k : Fin g → ℤ, (fun i => (((k + k) i : ℤ) : ℂ)) = (fun i => (k i : ℂ)) + fun i => (k i : ℂ) :=
      fun k => funext fun i => by simp
    rw [e, e]
    congr 1
    · rw [pow_one, pow_one, ← Complex.exp_nat_mul]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨q - p, ?_⟩
      simp only [dotProduct_add, add_dotProduct, Matrix.mulVec_add, hp, hq]
      push_cast
      ring
    · rw [Matrix.mulVec_add]
      congr 1
      abel) z₀
  have h0 : (u.ex 0).left = eSec x.P.A := by rw [CubeValues.ex_zero, Hom.one_def]; simp [eSec]
  have hJ : Good x.P.L pt (chartAt hL) := fun ψ => le_chartAt hL ψ trivial
  have hJ' : Good x'.P.L pt (chartAt hL') := fun ψ => le_chartAt hL' ψ trivial
  have l0 : IsLift u (fun _ : PUnit => eSec x.P.A) (𝟙 (Sp ℂ)) (fun _ => 0) := fun _ => (Category.id_comp _).trans h0.symm
  have l1 : IsLift u (fun _ : PUnit => (u.ex z₀).left) (𝟙 (Sp ℂ)) (fun _ => z₀) := fun _ => Category.id_comp _
  have v0 := val_eq_toStalk u hL x.rig_gen l0
  have v1 := val_eq_toStalk u hL hrp l1
  have v2 := val_eq_toStalk u hL hmu (isLift_double u 0)
  have v3 := val_eq_toStalk u hL hmu (isLift_double u z₀)
  rw [genVal_rig hL hrig] at v0
  rw [hG] at v3
  have hlam := genVal_ne_zero hL rp l1
  generalize genVal u hL rp (𝟙 (Sp ℂ)) (fun _ => z₀) = lam at v1 hlam
  generalize genVal u hL mu (u.ex 0).left ![0 + 0, 0] = G at v2 v3
  simp only [Fintype.prod_unique, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, add_zero,
    _root_.one_mul] at v0 v1 v2 v3
  have n0 := frAt_ne u hL 0
  have n1 := frAt_ne u hL z₀
  have e4 : G = 1 := by
    have h1 := congrArg Units.val (c4 pt _ hJ)
    rw [h0] at v2
    have h2 := toStalk.injective (v2.symm.trans (h1.trans (val_zpow_eq v0 _)))
    field_simp at h2
    exact h2
  have e5 : frAt u hL (z₀ + z₀) * lam ^ 4 = ν * frAt u hL 0 := by
    have h1 := congrArg Units.val (c5 pt _ hJ)
    have h2 := toStalk.injective (v3.symm.trans (h1.trans ((congrArg₂ (· * ·) ((congrArg₂ (· * ·) (gm_unitOn ν) v0).trans
      (map_mul _ _ _).symm) (val_zpow_eq v1 _)).trans (map_mul _ _ _).symm)))
    rw [e4] at h2
    field_simp at h2
    exact h2
  have e6 : lam ^ 8 = (ν : ℂ) ^ 2 * d ^ 8 := by
    have h1 := law m n _ 0 (le_chartAt hL _)
    have h2 : z₀ + z₀ = 0 + ((fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) := by
      rw [← hz₀, frac, ← add_smul]; norm_num
    have h3 : u.ex (z₀ + z₀) = u.ex 0 := h2 ▸ CubeValues.ex_add_period u 0 _ ((hΛ _).2 ⟨m, n, rfl⟩)
    have n2 := frAt_ne u hL (z₀ + z₀)
    rw [frAt, h3] at e5 n2
    rw [← h2] at h1
    rw [frAt, h1, ← _root_.mul_assoc, mul_comm] at e5
    obtain ⟨p, hp⟩ := exists_int_dot hab.1 m
    obtain ⟨q, hq⟩ := exists_int_dot hab.2 n
    rw [show lam ^ 8 = (lam ^ 4) ^ 2 by ring, mul_right_cancel₀ n2 e5, hd8, mul_pow, pow_one, ← Complex.exp_nat_mul,
      hp, hq]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨p - q, ?_⟩
    rw [dotProduct_zero]
    push_cast
    ring
  have hF : ∀ z, (u.ex z ≫ φ.inv).left ≫ (φ.hom ≫ trl x.P.A (u.ex z₀)).left = (u.ex (z + z₀)).left := fun z => by
    rw [← Over.comp_left, Category.assoc, Iso.inv_hom_id_assoc, trl, MonObj.comp_mul, Category.comp_id,
      ← Category.assoc, toUnit_unique (u.ex z ≫ toUnit _) (𝟙 _), Category.id_comp, add_comm, u.ex_add]
  obtain ⟨u', hex, hΛ', hfr⟩ := exists_transport u hL hL' φ z₀ hF hw
    (e := fun z => lam * cexp (-(Real.pi * I * ((fun i => (n i : ℂ)) ⬝ᵥ z)))) (by unfold dotProduct; fun_prop)
    (fun z => mul_ne_zero hlam (Complex.exp_ne_zero _))
  have hF' : ∀ z, (u'.ex z).left ≫ (φ.hom ≫ trl x.P.A (u.ex z₀)).left = (u.ex (z + z₀)).left := fun z => by
    rw [hex, hF]
  refine ⟨hg.trans h, u', φ, d / lam, hφ, fun z => by simp [hex], ?_, fun z => by rw [hΛ'], ?_, ?_, fun i => ?_⟩
  · rw [div_pow, e6]
    have : d ^ 8 ≠ 0 := hd8 ▸ Complex.exp_ne_zero _
    rw [div_mul_eq_mul_div, mul_comm, div_self (mul_ne_zero (pow_ne_zero _ ν.ne_zero) this)]
  · have h0' : (u'.ex 0).left = eSec x'.P.A := by rw [CubeValues.ex_zero, Hom.one_def]; simp [eSec]
    have l0' : IsLift u' (fun _ : PUnit => eSec x'.P.A) (𝟙 (Sp ℂ)) (fun _ => 0) :=
      fun _ => (Category.id_comp _).trans h0'.symm
    have v4 := val_eq_toStalk u' hL' x'.rig_gen l0'
    have k1 : ⊤ ≤ (u.ex (0 + z₀)).left ⁻¹ᵁ x.P.L.U (chartAt hL (u.ex z₀).left) := by
      rw [zero_add]; exact le_chartAt hL _
    have k2 := le_chartAt hL' (u'.ex 0).left
    have k3 := hfr _ _ 0 k1 k2
    have v5 := gw_eq_toStalk w (by rw [hF']; exact k1) k2
    have h1 := congrArg Units.val (c3 pt _ _ hJ hJ')
    simp only [Category.id_comp] at h1
    rw [h0'] at v5
    have h2 := toStalk.injective (v1.symm.trans (h1.trans ((congrArg₂ (· * ·) v5 v4).trans (map_mul _ _ _).symm)))
    have e7 : genVal u' hL' x'.rig (𝟙 (Sp ℂ)) (fun _ => 0) = 1 := by
      simp only [dotProduct_zero, mul_zero, neg_zero, Complex.exp_zero, _root_.mul_one, zero_add] at k3
      simp only [Fintype.prod_unique, zpow_one, frAt] at h2
      rw [← k3, h0'] at h2
      have n3 := isoVal_ne w (by rw [hF']; exact k1) k2
      have n4 := u'.fr_ne _ _ k2
      rw [h0'] at n3 n4
      refine mul_left_cancel₀ (mul_ne_zero n4 n3) ?_
      linear_combination -h2
    intro j hj
    have h3 := valAt'_gen hL' x'.rig_gen l0' (j := j) hj
    rw [e7, _root_.one_mul] at h3
    simp only [frameProd, Fintype.prod_unique, zpow_one] at h3
    exact h3.symm
  · intro k z hk
    have k1 := le_chartAt hL (u.ex (z + z₀)).left
    generalize chartAt hL (u.ex (z + z₀)).left = j at k1
    have k2 : ⊤ ≤ ((u'.ex z).left ≫ (φ.hom ≫ trl x.P.A (u.ex z₀)).left) ⁻¹ᵁ x.P.L.U j := by rw [hF']; exact k1
    have h2 := val_of_germ w k2 hk (c2 ((u'.ex z).left pt) j k (k2 trivial) (hk trivial))
    rw [hF', hth j _ k1] at h2
    have h3 := hfr j k z k1 hk
    have h4 := hd z
    rw [Complex.exp_neg] at h3
    have n3 := isoVal_ne w k2 hk
    have n4 := Complex.exp_ne_zero (Real.pi * I * ((fun i => (n i : ℂ)) ⬝ᵥ z))
    refine mul_left_cancel₀ n3 ?_
    rw [← h2]
    show _ = _ * (d / lam * thetaChar τ a' b' z * _)
    rw [mul_left_comm, mul_comm (isoVal _ _ _ _), h3, div_mul_eq_mul_div, ← h4]
    field_simp
  · have h1 := isDiff_comp u u' φ.inv hex (hv i)
    have h2 : x'.v (i.cast (hg.trans h).symm) = x.v (i.cast h.symm) ≫ φ.inv := by
      rw [Iso.eq_comp_inv, c1]; rfl
    rwa [h2]
end GlobalTheory.HalfTranslate
