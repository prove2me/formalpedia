-- Prove2me | solution 1 for GlobalTheory.ArchRec.IoMap.exists_equiv_of_dualPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:36.722757+00:00
-- url     : https://prove2.me/submissions/027eaaa4-6a29-45b1-97f9-804d34577981

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilMaximalCompactFockSubstitutionCharacterStatement
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapExistsOfDiscreteSeries
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_exists_unfr
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_6e.hex_43.Thm_GlobalTheory_DefLift_tensor_irreducible
import Theorems.hex_5d.hex_32.Thm_GlobalTheory_DefiniteMult_pair_bijective
import Theorems.hex_58.hex_14.Thm_GlobalTheory_DefiniteMult_pair_tens
import Theorems.hex_ec.hex_00.Thm_GlobalTheory_DefiniteMult_real_le
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction (parDef parHol IsAdapted)
open GlobalTheory.DefLift (AllPlus IsTensAct unfr)
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.IoMap
variable {D : D7}
open GlobalTheory.CoefSpace
variable {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D}
namespace GlobalTheory.ArchRec.IoMap
theorem _root_.solution (hθ : IsInfFam θ) {M : DSModel V S} (hp : AllPlus M) {c c' : CoefA V} (hc : c.Is)
    (hc' : c'.Is) {pr pr'} (h : IsDualPair θ M c pr) (h' : IsDualPair θ M c' pr') :
    ∃ φ : c.W ≃ₗ[ℂ] c'.W, ∀ u ∈ GinfC V, ∀ w, φ (c.ρ u w) = c'.ρ u (φ w) := by
  have b := GlobalTheory.DefiniteMult.pair_bijective hθ hp hc h
  have b' := GlobalTheory.DefiniteMult.pair_bijective hθ hp hc' h'
  have m := AllPlus.finite_smooth_irreducible D V S M hp
  obtain ⟨-, inj, π, hπ, -⟩ := GlobalTheory.DefLift.tensor_irreducible D V S M m hp
  have key := GlobalTheory.DefiniteMult.pair_tens hp (fun τ => (m τ).2.1) inj hπ h
  have key' := GlobalTheory.DefiniteMult.pair_tens hp (fun τ => (m τ).2.1) inj hπ h'
  let φ : c.W ≃ₗ[ℂ] c'.W := (LinearEquiv.ofBijective pr b).trans (LinearEquiv.ofBijective pr' b').symm
  have hφ : ∀ w, pr' (φ w) = pr w := fun w => (LinearEquiv.ofBijective pr' b').apply_symm_apply (pr w)
  let U : Submonoid (GA D V) :=
    { carrier := {u | ∀ w, φ (c.ρ u⁻¹ w) = c'.ρ u⁻¹ (φ w)}
      one_mem' := fun w => by rw [inv_one, map_one, map_one]; rfl
      mul_mem' := fun {a b} ha hb w => by
        rw [_root_.mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha] }
  refine ⟨φ, fun u hu w => ?_⟩
  have := GlobalTheory.DefiniteMult.real_le hθ U (fun τ g hg w => by
    obtain ⟨k, rfl⟩ := hp.exists_unfr τ hg
    refine b'.1 (LinearMap.ext fun x => ?_)
    rw [hφ, ← key, ← key', hφ]) (inv_mem hu) w
  rwa [inv_inv] at this
end GlobalTheory.ArchRec.IoMap
