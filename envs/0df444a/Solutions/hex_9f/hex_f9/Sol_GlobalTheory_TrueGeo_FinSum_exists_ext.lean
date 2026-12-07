-- Prove2me | solution 1 for GlobalTheory.TrueGeo.FinSum.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:53:30.412662+00:00
-- url     : https://prove2.me/submissions/9cc7cfe2-d5a7-421f-ae21-45681270f19c

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommonStatement
import Definitions.hex_df.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArithmeticVarietyDimZeroFiniteStatement
import Definitions.hex_14.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaOrderStatement
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_87.hex_94.Thm_GlobalTheory_TrueGeo_ExtConj_lies_over
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_TrueGeo_ExtConj_valuation_lt_one_iff
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinSum
variable {F : Type} [Field F] [NumberField F] {Z : Scheme.{0}} [IsIntegral Z] {q : Z ⟶ Sp (𝓞 F)}
omit [IsIntegral Z]
namespace GlobalTheory.TrueGeo.FinSum
theorem _root_.solution [IsProper q] {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : Sp (AlgebraicClosure F) ⟶ Z)
    (hy : y ≫ q = spMap (algebraMap (𝓞 F) (AlgebraicClosure F))) :
    ∃ yt : Sp e.O ⟶ Z, spMap e.O.subtype ≫ yt = y ∧
      (q (yt (IsLocalRing.closedPoint e.O))).asIdeal = v.asIdeal := by
  let r : 𝓞 F →+* e.O := (algebraMap (𝓞 F) (AlgebraicClosure F)).codRestrict e.O fun a => by
    rw [e.mem_O, IsScalarTower.algebraMap_apply (𝓞 F) F, e.w_alg, ← FinitePlace.norm_embedding]
    exact FinitePlace.norm_le_one F v a
  have hE : ValuativeCriterion.Existence q :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed q) :
      (ValuativeCriterion.Existence ⊓ @QuasiCompact) q).1
  obtain ⟨⟨l⟩⟩ := hE { R := e.O, K := AlgebraicClosure F, i₁ := y, i₂ := spMap r, commSq := ⟨by
    rw [hy, ← Spec.map_comp]; rfl⟩ }
  refine ⟨l.l, l.fac_left, Ideal.ext fun a => ?_⟩
  have h : q (l.l (IsLocalRing.closedPoint e.O)) = spMap r (IsLocalRing.closedPoint e.O) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun t : Sp e.O ⟶ Sp (𝓞 F) => t _) l.fac_right)
  rw [h, ← ExtConj.lies_over e a]
  exact e.O.valuation_lt_one_iff (r a)
end GlobalTheory.TrueGeo.FinSum
