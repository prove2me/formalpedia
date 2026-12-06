-- Prove2me | solution 1 for GlobalTheory.ZH.WeightZeroUnit.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:44:14.33463+00:00
-- url     : https://prove2.me/submissions/c37d2d22-7126-4491-a490-cb230e1ddd03

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitValue
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVecStatement
import Definitions.hex_2d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatLog
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusPoint
import Definitions.hex_1e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsCombTranslatesOfNuGe
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_NormValuation_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_31.hex_47.Thm_GlobalTheory_T_weightSpace_values_integralTorsion_bound_shortestVector
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_UT_EvalZero_value_at_origin
import Theorems.hex_af.hex_6c.Thm_GlobalTheory_UT_exists_prim_generator
import Theorems.hex_65.hex_c4.Thm_GlobalTheory_UT_expBijF_and_expandsF_lin
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_f5.hex_2b.Thm_GlobalTheory_ZH_PerpTorus_exists_torus_point
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_ab.hex_7b.Thm_GlobalTheory_ZH_SecValue_act_fix
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_ZH_SecValue_exists_unit_value
import Theorems.hex_ab.hex_68.Thm_GlobalTheory_ZH_SecValue_isComb_iff
import Theorems.hex_b2.hex_43.Thm_GlobalTheory_ZH_SecValue_kon_surj
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_61.hex_0d.Thm_GlobalTheory_ZH_WeightZeroUnit_comb_comb
import Theorems.hex_3e.hex_5d.Thm_GlobalTheory_ZH_WeightZeroUnit_comb_of_fixed
import Theorems.hex_71.hex_f5.Thm_GlobalTheory_ZH_WeightZeroUnit_eq_proj_zero
import Theorems.hex_bc.hex_1b.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_label
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_17.hex_9f.Thm_GlobalTheory_ZH_WeightZeroUnit_isUnit_of_dvd
import Theorems.hex_64.hex_4d.Thm_GlobalTheory_ZH_WeightZeroUnit_level_pos
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_ZH_WeightZeroUnit_quadratic_nonneg
import Theorems.hex_53.hex_64.Thm_GlobalTheory_ZH_WeightZeroUnit_value_nonneg_all
import Theorems.hex_44.hex_49.Thm_GlobalTheory_ZH_exists_isComb_translates_of_nuGe
import Theorems.hex_a9.hex_74.Thm_GlobalTheory_ZH_utest_geom_nonempty
import Theorems.hex_fb.hex_cc.Thm_GlobalTheory_laws_third_to_sixth_of_laws
import Theorems.hex_04.hex_af.Thm_GlobalTheory_thetaGrp_acts_linearly
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightZeroUnit
open GlobalTheory.ZH.SecValue
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
set_option maxHeartbeats 2000000
theorem solution : Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → (∀ h ∈ l.yy.ker, ∃ i, ‖∑ j, y₀ (algebraMap o S.R (S.proj _ (l.wt 0) j i)) * y₀ ⟨S.ev h j, S.ev_mem h j⟩‖ = S.delta y₀) := by
  intro hL hL2 hU o Ω _ _ _ _ S ρ p _ y₀ u l hy h hh
  have hTB := GlobalTheory.twistBaseChange
  obtain ⟨h3, h4, h5, -⟩ := GlobalTheory.laws_third_to_sixth_of_laws hL hTB
  have hLL : LL := ⟨hL, hL2, h3, h4, h5⟩
  have hT := twistBCSpan_of hTB
  have hVR : TWM.VRatioGtStatement := GlobalTheory.RatioVal.main
  have hTW := (GlobalTheory.twisting_statements_of_laws hL hTB).1
  have hUU : UUStatement := GlobalTheory.UnitBallFree.main hL.globalFns hTB
  have := charZero u
  have hA : AdmBase u.V (maximalIdeal u.V) := ⟨inferInstance, inferInstance, inferInstance, u.complete⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible u.V
  choose Q hQ using QForm.exists_QVal hϖ u.D
  obtain ⟨v, hv, -, hvn⟩ := GlobalTheory.NormValuation.main p u.V u.norm_le ϖ hϖ
  obtain ⟨g⟩ := GlobalTheory.ZH.utest_geom_nonempty hL o Ω S ρ p y₀ u
  obtain ⟨w₀, hw₀⟩ := (GlobalTheory.UT.EvalZero.value_at_origin hLL u.V _ hA u.D u.A u.G u.semi u.U (PadicAlgCl p)).2.1
    g.rig g.rig_gen
  obtain ⟨th', ϑ, hϑ, hprim, hgen⟩ := GlobalTheory.UT.exists_prim_generator hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ hw₀.1
  obtain ⟨c₀, hc⟩ := hgen g.th
  obtain ⟨c, rfl⟩ := kon_surj c₀
  have hcomb : IsComb (fun _ : Unit => th') (fun _ => c) g.th := fun j => by
    rw [Fintype.sum_unique]; exact hc j

  have hδ : S.delta y₀ ≤ ‖c‖ := by
    have : NeZero (S.r * S.N) := ⟨Nat.one_le_iff_ne_zero.1 (level_pos S)⟩
    obtain ⟨x, hx⟩ : ∃ x, ‖y₀ ⟨S.th x, S.th_mem x⟩‖ = S.delta y₀ := exists_eq_ciSup_of_finite
    obtain ⟨f, h1, h2, -⟩ := hU u.V u.complete u.A u.G u.D u.U (PadicAlgCl p) (S.r * S.N) (level_pos S)
    obtain ⟨q, hq⟩ := h2 (g.pt x) (g.fr_tors x).1
    have hqx := (h1 _ _).2 hq.symm
    obtain ⟨c', hc'⟩ := ValM.exists hL (SecM.ofSec u.A.A th') (g.fr_tors x).2.1
    have h0 := value_nonneg_all hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ (PadicAlgCl p) v hv u.A u.G u.semi u.U
      w₀ g.rig hw₀ _ (level_pos S) q _ hqx _ (g.fr_tors x) th' ϑ c' hϑ hprim.1 hc'
    have e := hc'.smul c
    rw [← Fintype.sum_unique (fun _ : Unit => kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A th'),
      ← (isComb_iff _ _ _).1 hcomb] at e
    rw [← hx, ValM.unique (σ := SecM.ofSec u.A.A g.th) (g.th_val x) e, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hvn c').1.1 h0)

  have hn3 : 3 ≤ ρ.n := by
    have := ρ.n_prime.two_le
    obtain ⟨a, ha⟩ := ρ.n_odd
    omega
  have hm3 : 3 ≤ ρ.n ^ ρ.k := hn3.trans (Nat.le_self_pow (by have := ρ.two_le; omega) _)
  have hN4 : 4 ≤ S.N := by rw [ρ.N_eq]; nlinarith
  have hNo : Odd S.N := by rw [ρ.N_eq]; exact ρ.n_odd.pow.pow
  obtain ⟨q, hq, hqx⟩ := exists_rep hU l g hh
  obtain ⟨s, hν, hsupp, hunit⟩ := exists_unit_value hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ g.rig hw₀ _ S.N (level_pos S) hN4 q _ hq hqx _ (g.fr_tors h)
  obtain ⟨σ, hσ, -⟩ := ((GlobalTheory.UT.expBijF_and_expandsF_lin hLL u.V _ hA u.D u.A u.G u.semi u.U).1 (PadicAlgCl p) S.N
    hNo.pos w₀ hw₀.1).2 s
  obtain ⟨c', hc'⟩ := ValM.exists hL (SecM.ofSec u.A.A σ) (g.fr_tors h).2.1
  have hc1 : ‖c'‖ = 1 := (hvn c').2.1 (hunit σ c' hσ hc')

  obtain ⟨act, hact, -⟩ := GlobalTheory.thetaGrp_acts_linearly hL.globalFns _ u.A (S.N : ℤ) (TFK (R := u.V) (PadicAlgCl p))
  have hU_act : ∀ a i, act (g.U a) (SecM.ofSec u.A.A (g.s i)) =
      ∑ j, kon u.V (PadicAlgCl p) (y₀ (algebraMap o S.R (S.ρ a j i))) • SecM.ofSec u.A.A (g.s j) := fun a i =>
    (isComb_iff _ _ _).1 ((g.U_act a i (SecM.toSec u.A.A (act (g.U a) (SecM.ofSec u.A.A (g.s i))))).1
      ((hact _ _ _).2 rfl))
  obtain ⟨n, a, x, t, hx, hsum⟩ := GlobalTheory.ZH.exists_isComb_translates_of_nuGe hLL hT hVR hTW hUU u.V u.complete ϖ hϖ u.D Q hQ
    (PadicAlgCl p) v hv u.A u.G u.semi u.U w₀ g.rig hw₀ th' ϑ hϑ hprim (ρ.n ^ ρ.k) S.N ρ.n_odd.pow
    (isUnit_of_dvd u hy (by rw [ρ.N_eq]; exact Dvd.dvd.mul_left (dvd_pow_self _ two_ne_zero) _)) hm3 ρ.N_eq g.th c hcomb
    g.α (g.s ρ.i₀) g.α_gen g.α_norm g.s_zero σ (SecM.toSec u.A.A (kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A σ)) s hσ hν
    ((isComb_iff _ _ _).2 (by rw [Fintype.sum_unique]; rfl))
  choose lab hlab using fun i => exists_label g (x i) (hx i).2.1
  have ht : ∀ i, SecM.ofSec u.A.A (t i) = ∑ j, kon u.V (PadicAlgCl p) (y₀ (algebraMap o S.R (S.ρ (lab i) j ρ.i₀))) •
      SecM.ofSec u.A.A (g.s j) := fun i =>
    ((hact _ _ _).1 ((hx i).2.2 (g.U (lab i)) (hlab i ▸ g.U_sym (lab i)))).symm.trans (hU_act _ _)
  let b : S.J → PadicAlgCl p := fun j => ∑ i, a i * y₀ (algebraMap o S.R (S.ρ (lab i) j ρ.i₀))
  have hb : ∀ j, ‖b j‖ ≤ 1 := fun j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    rw [norm_mul]
    exact mul_le_one₀ ((hvn _).1.1 (hx i).1) (norm_nonneg _) (hy _)
  have hσb : kon u.V (PadicAlgCl p) c • SecM.ofSec u.A.A σ =
      ∑ j, kon u.V (PadicAlgCl p) (b j) • SecM.ofSec u.A.A (g.s j) :=
    comb_comb (kon u.V (PadicAlgCl p)) ((isComb_iff _ _ _).1 hsum) ht

  have key := eq_proj_zero (y₀.comp (algebraMap o S.R)) (S.perp l.yy.ker) b (fun j => y₀ ⟨S.ev h j, S.ev_mem h j⟩)
    (c * c') fun a ha => by
      obtain ⟨q', τ, hq', hτ, hqa, hτv⟩ := GlobalTheory.ZH.PerpTorus.exists_torus_point hLL hU o Ω S ρ p y₀ u l g a ha
      have fix : act (g.U a) (SecM.ofSec u.A.A σ) = SecM.ofSec u.A.A σ := congrArg (SecM.ofSec u.A.A)
        (act_fix hLL u.V _ hA u.D u.A u.G u.semi u.U (PadicAlgCl p) S.N hNo q' τ _ hq' hτ hqa (g.U a) (g.U_sym a)
          w₀ hw₀.1 σ (SecM.toSec u.A.A (act (g.U a) (SecM.ofSec u.A.A σ))) s hσ (fun β => by
            by_cases hβ : ∀ z : u.D.toPre.X, β ≠ S.N • z
            · exact .inr (hsupp β hβ)
            · obtain ⟨z, hz⟩ := not_forall.1 hβ
              obtain rfl := not_not.1 hz
              refine .inl (Units.ext ?_)
              rw [hτv, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZMod.val_zero,
                pow_zero, map_one, map_one, Units.val_one]) ((hact _ _ _).2 rfl))
      have e := hc'.smul c
      rw [comb_of_fixed (act (g.U a)) hσb fix (hU_act a)] at e
      exact e.unique (ValM.sum hL (g.fr_tors h).2.1 _ fun i =>
        (ValM.sum hL (g.fr_tors h).2.1 _ fun j => ValM.smul (σ := SecM.ofSec u.A.A (g.s j)) (g.ev_val h j) _).smul _)
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (t := Finset.univ) Finset.univ_nonempty
    fun i => b i * ∑ j, (y₀.comp (algebraMap o S.R)) (S.proj (S.perp l.yy.ker) 0 j i) * y₀ ⟨S.ev h j, S.ev_mem h j⟩
  rw [← key, norm_mul, norm_mul, hc1, _root_.mul_one] at hi
  have hle := GlobalTheory.T.weightSpace_values_integralTorsion_bound_shortestVector hL hL2 hU o Ω S ρ p y₀ u l hy 0 (fun v₀ => by
    rw [map_zero]; exact quadratic_nonneg _ l.pos _) h hh i
  rw [map_zero l.q, zero_div, neg_zero, Real.exp_zero, _root_.mul_one] at hle
  refine ⟨i, le_antisymm hle ?_⟩
  rw [map_zero l.wt]
  exact hδ.trans (hi.trans (mul_le_of_le_one_left (norm_nonneg _) (hb i)))
