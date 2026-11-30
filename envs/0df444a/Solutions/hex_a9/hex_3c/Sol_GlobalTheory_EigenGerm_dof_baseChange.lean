-- Prove2me | solution 1 for GlobalTheory.EigenGerm.dof_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:58:09.796858+00:00
-- url     : https://prove2.me/submissions/4a9a9915-4bd3-44f7-bfc6-6d03f5d78502

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SubstMapAlgebraMap
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InvariantDerivAlongEndo
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGoodConst
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Theorems.hex_e8.hex_e3.Thm_GlobalTheory_EigenGerm_fnVal_const
import Theorems.hex_c3.hex_6f.Thm_GlobalTheory_EigenGerm_exists_evHom
import Theorems.hex_21.hex_e0.Thm_GlobalTheory_ChartBaseChange_const_map
import Theorems.hex_50.hex_71.Thm_GlobalTheory_ChartBaseChange_eval_standard_points_two
import Theorems.hex_b1.hex_e1.Thm_GlobalTheory_ChartBaseChange_exists_move
import Theorems.hex_20.hex_78.Thm_GlobalTheory_ChartBaseChange_fnVal_comp
import Theorems.hex_b2.hex_56.Thm_GlobalTheory_ChartBaseChange_germEval_oneStandardPoint_self
import Theorems.hex_ee.hex_85.Thm_GlobalTheory_ChartBaseChange_hasSer_move
import Theorems.hex_db.hex_23.Thm_GlobalTheory_ChartBaseChange_isUnivChart_baseChange
import Theorems.hex_0b.hex_79.Thm_GlobalTheory_ChartBaseChange_jetCoeff_zR
import Theorems.hex_f3.hex_df.Thm_GlobalTheory_ChartBaseChange_push_mul
import Theorems.hex_37.hex_40.Thm_GlobalTheory_ChartBaseChange_push_spMap
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_ChartBaseChange_push_surjective
import Theorems.hex_60.hex_31.Thm_GlobalTheory_ChartBaseChange_rep_iff
import Theorems.hex_6b.hex_83.Thm_GlobalTheory_EigenDer_dof_eq_of_eigen
import Theorems.hex_55.hex_30.Thm_GlobalTheory_JetSer_fnVal_comp
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_JetSer_fnVal_eq_fnValHom
import Theorems.hex_a1.hex_4f.Thm_GlobalTheory_JetSer_top_le_preimage_comp
import Theorems.hex_11.hex_13.Thm_GlobalTheory_JetSer_top_le_preimage_of_nil
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.JetSer
open ReciprocityTheory.ChartRestriction.G.Out (scal resTop)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
variable {V R : Type} [CommRing V] [CommRing R] [Algebra V R]
namespace GlobalTheory.EigenGerm
theorem _root_.solution (hJ : JetAlgSt) (hRep : RepSt) (hSer : SerSt) [IsLocalRing V]
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ} {x : Fam G (Fin d)} (hx : IsUnivChart G d x)
    (Gl : FGLaw V d) (hGl : IsLawOf x Gl.F) {U : G.left.Opens} (hU : ⊤ ≤ η[G].left ⁻¹ᵁ U) {l : ℕ}
    (s : Fin l → Γ(G.left, U)) (S : Fin l → PS V 1 d) (hS : ∀ i, IsSer1 x U (s i) (S i)) (c : Fin l → R)
    (v : Fin d → R) (y : R) (φ : JetR V (Fin d) 1 →ₐ[V] DualNumber R)
    (hφ : ∀ i, φ (zR 1 i) = TrivSqZeroExt.inr (v i))
    (H : ∀ (A : Type) [CommRing A] [Algebra V A] (θ : DualNumber R →ₐ[V] A) (r : sp (R₀ := V) A ⟶ G),
      ⊤ ≤ r.left ⁻¹ᵁ U → ⊤ ≤ (r * (spMap θ ≫ spMap φ ≫ x 1)).left ⁻¹ᵁ U →
      ∑ i, θ (TrivSqZeroExt.inl (c i)) * fnVal (r * (spMap θ ≫ spMap φ ≫ x 1)).left U (s i) =
        θ (1 + TrivSqZeroExt.inr y) * ∑ i, θ (TrivSqZeroExt.inl (c i)) * fnVal r.left U (s i)) :
    Dof (fun i => MvPowerSeries.map (algebraMap V R) (Gl.F i)) v
        (∑ i, C (c i) * MvPowerSeries.map (algebraMap V R) (S i)) =
      C y * ∑ i, C (c i) * MvPowerSeries.map (algebraMap V R) (S i) := by
  let G' := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap V R)))).obj G
  let π : G'.left ⟶ G.left := pullback.fst _ _
  have hπ : IsGrpPullback G' G (Spec.map (CommRingCat.ofHom (algebraMap V R))) π := isGrpPullback_pullback _ _
  choose x' hx' using fun m => ChartBaseChange.push_surjective hπ
    (spMap (ChartBaseChange.jetCoeff V R (Fin d) m) ≫ x m)
  have hx'' := ChartBaseChange.isUnivChart_baseChange hπ hx hx'
  have hlaw : IsLawOf x' (FBMap.mapLaw (algebraMap V R) Gl).F := by
    refine ⟨fun i => ChartBaseChange.const_map (hGl.1 i), fun n a b y z hy hz => ?_⟩
    obtain ⟨Θ, t, hΘ, ht, e⟩ := ChartBaseChange.exists_move hπ hJ hx' ![a, b] ![y, z]
      (fun i => by fin_cases i; exacts [hy, hz])
    have H := hGl.2 2 _ _ _ _ (ht 0) (ht 1)
    have hFe : addOf Gl.F (pt V (n := 2) d 0) (pt V d 1) = Gl.F := funext fun i => ChartBaseChange.eval_standard_points_two _
    rw [hFe] at H
    refine (ChartBaseChange.rep_iff hπ hJ hx' (pair_points_zero_constant hy.1 hz.1) hΘ H _).2 fun m => ?_
    rw [ChartBaseChange.push_mul, MonObj.comp_mul, ← e 0 m, ← e 1 m]
    rfl
  have hser : ∀ i, IsSer1 x' (π ⁻¹ᵁ U) ((π.app U).hom (s i)) (MvPowerSeries.map (algebraMap V R) (S i)) := by
    intro i n a y hy
    obtain ⟨Θ, t, hΘ, ht, e⟩ := ChartBaseChange.exists_move hπ hJ hx' ![a] ![y] (fun i => by fin_cases i; exact hy)
    have H := hS i 1 _ _ (ht 0)
    rw [ChartBaseChange.germEval_oneStandardPoint_self] at H
    exact ChartBaseChange.hasSer_move hΘ π _ _ (fun m => congrArg (fun k => k.left) (e 0 m)) U _ _ H
  have hη : η[G'].left ≫ π = Spec.map (CommRingCat.ofHom (algebraMap V R)) ≫ η[G].left := by
    have e := congrArg (fun z => z.left) (map_one (pushHom hπ (𝟙_ _)))
    have e₁ : (1 : 𝟙_ _ ⟶ G') = η[G'] := by rw [Hom.one_def]; simp
    rw [e₁] at e
    refine e.trans ?_
    show (toUnit _ ≫ η[G]).left = _
    simp
  have hU' : ⊤ ≤ η[G'].left ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    show ⊤ ≤ (η[G'].left ≫ π) ⁻¹ᵁ U
    rw [hη]
    exact top_le_preimage_comp _ _ U hU
  have val : ∀ (A : Type) [CommRing A] [Algebra R A] (r : sp (R₀ := R) A ⟶ G'), ⊤ ≤ r.left ⁻¹ᵁ (π ⁻¹ᵁ U) →
      fnVal r.left (π ⁻¹ᵁ U) (∑ i, resTop _ (scal G'.hom (c i)) * (π.app U).hom (s i)) =
        ∑ i, algebraMap R A (c i) * fnVal r.left (π ⁻¹ᵁ U) ((π.app U).hom (s i)) := by
    intro A _ _ r hr
    rw [fnVal_eq_fnValHom _ _ hr, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← fnVal_eq_fnValHom _ _ hr, ← fnVal_eq_fnValHom _ _ hr,
      fnVal_const r.left G'.hom (algebraMap R A) (Over.w r) _ hr]
  have hcomb : IsSer1 x' (π ⁻¹ᵁ U) (∑ i, resTop _ (scal G'.hom (c i)) * (π.app U).hom (s i))
      (∑ i, C (c i) * MvPowerSeries.map (algebraMap V R) (S i)) := by
    intro n a y hy m
    obtain ⟨τ, hτ, -⟩ := (hJ R (Fin n × Fin d)).1 m
    obtain ⟨Ψ, hΨ⟩ := exists_evHom (a := ![a]) (single_point_zero_constant hy.1)
    obtain ⟨hc, h0⟩ := (hRep R G' d x' hx'' (Fin n × Fin d)).2.2.1 a y hy
    have h₁ : ⊤ ≤ (y m).left ⁻¹ᵁ (π ⁻¹ᵁ U) := by
      refine top_le_preimage_of_nil (jetAug R (Fin n × Fin d) m).toRingHom
        (fun b => ⟨algebraMap R _ b, (jetAug R (Fin n × Fin d) m).commutes b⟩)
        (fun b hb => ⟨m + 1, ?_⟩) _ _ ?_
      · have : b ^ (m + 1) ∈ (RingHom.ker (jetAug R (Fin n × Fin d) m)) ^ (m + 1) := Ideal.pow_mem_pow hb _
        rwa [ker_jetAug_pow] at this
      · show ⊤ ≤ (spMap (jetAug R (Fin n × Fin d) m) ≫ y m).left ⁻¹ᵁ (π ⁻¹ᵁ U)
        rw [h0 m]
        exact top_le_preimage_comp (toUnit _ : sp (R₀ := R) R ⟶ _).left _ _ hU'
    refine ⟨h₁, (val _ (y m) h₁).trans ?_⟩
    rw [hΨ, map_sum, ← hτ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, ← hΨ (MvPowerSeries.map _ _), hτ (ev _ _), ← (hser i n a y hy m).2]
    congr 1
    exact ((congrArg τ (Ψ.commutes (c i))).trans (τ.commutes (c i))).symm
  refine EigenDer.dof_eq_of_eigen hJ hRep hSer R G' d x' hx'' (FBMap.mapLaw (algebraMap V R) Gl) hlaw _ hU' _ _ hcomb
    v y (dualLift v) (dualLift_zR v) fun A _ _ θ r h₁ h₂ => ?_
  letI : Algebra V A := ((algebraMap R A).comp (algebraMap V R)).toAlgebra
  haveI : IsScalarTower V R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e₀ : ((dualLift v).restrictScalars V).comp (ChartBaseChange.jetCoeff V R (Fin d) 1) = φ :=
    jet_ext fun j => by
      rw [hφ, AlgHom.comp_apply, ChartBaseChange.jetCoeff_zR]
      exact dualLift_zR v j
  have e₁ : ChartBaseChange.push hπ (r * (spMap θ ≫ spMap (dualLift v) ≫ x' 1)) =
      ChartBaseChange.push hπ r * (spMap (θ.restrictScalars V) ≫ spMap φ ≫ x 1) := by
    rw [ChartBaseChange.push_mul, ChartBaseChange.push_spMap, ChartBaseChange.push_spMap, hx', ← e₀]
    congr 2
    rw [← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, spMap_left]
    rw [← Spec.map_comp]
    rfl
  have := H A (θ.restrictScalars V) (ChartBaseChange.push hπ r) h₁ (by rw [← e₁]; exact h₂)
  rw [← e₁] at this
  rw [val _ _ h₁, val _ _ h₂]
  simp only [ChartBaseChange.fnVal_comp]
  have e₂ : ∀ i, (θ.restrictScalars V) (TrivSqZeroExt.inl (c i)) = algebraMap R A (c i) := fun i => θ.commutes (c i)
  simp only [e₂] at this
  exact this
end GlobalTheory.EigenGerm
