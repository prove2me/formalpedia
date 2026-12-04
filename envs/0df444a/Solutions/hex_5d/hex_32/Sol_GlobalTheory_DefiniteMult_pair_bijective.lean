-- Prove2me | solution 1 for GlobalTheory.DefiniteMult.pair_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:31.844162+00:00
-- url     : https://prove2.me/submissions/559fcc3d-9992-4abf-ac5b-25b633ad46a6

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicitySpaceDefiniteContinuousInvariantEqui
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Theorems.hex_ec.hex_00.Thm_GlobalTheory_DefiniteMult_real_le
import Theorems.hex_58.hex_14.Thm_GlobalTheory_DefiniteMult_pair_tens
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_exists_unfr
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_6e.hex_43.Thm_GlobalTheory_DefLift_tensor_irreducible
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteMult
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {θ : InfFam D} {c : CoefA V}
  {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ}
namespace GlobalTheory.DefiniteMult
theorem _root_.solution (hθ : IsInfFam θ) (hp : AllPlus M) (hc : c.Is) (hpr : IsDualPair θ M c pr) :
    Function.Bijective pr := by
  have m := AllPlus.finite_smooth_irreducible D V S M hp
  obtain ⟨fd, inj, π, hπ, irr⟩ := tensor_irreducible D V S M m hp
  have key := pair_tens hp (fun τ => (m τ).2.1) inj hπ hpr
  constructor
  · let U : Submonoid (GA D V) :=
      { carrier := {h | ∀ w, pr w = 0 → pr (c.ρ h⁻¹ w) = 0}
        one_mem' := fun w hw => by rwa [inv_one, map_one]
        mul_mem' := fun {a b} ha hb w hw => by
          rw [mul_inv_rev, map_mul]
          exact hb _ (ha w hw) }
    have hU : ∀ h, h ∈ U := fun h => by
      obtain ⟨a, ha, k, hk, rfl⟩ := (GlobalTheory.UnitarySplit.real_finite_split D V).1 h
      refine U.mul_mem (real_le hθ U (fun τ g hg w hw => ?_) ha) fun w hw => by rwa [hc.1 _ (inv_mem hk)]
      obtain ⟨u, rfl⟩ := hp.exists_unfr τ hg
      refine LinearMap.ext fun x => ?_
      rw [← key, hw]; rfl
    rw [← LinearMap.ker_eq_bot]
    refine (hc.2.2.2.2 _ fun h => ?_).resolve_right fun e => hpr.1 (LinearMap.ker_eq_top.1 e)
    rintro _ ⟨w, hw, rfl⟩
    have := hU h⁻¹ w hw
    rwa [inv_inv] at this
  · have h : Function.Injective pr.flip := by
      rw [← LinearMap.ker_eq_bot]
      refine (irr _ fun τ u x hx => ?_).resolve_right fun e => hpr.1 ?_
      · exact LinearMap.ext fun w => (key τ u w x).trans (LinearMap.congr_fun hx _)
      · exact LinearMap.ext₂ fun w x => LinearMap.congr_fun₂ (LinearMap.ker_eq_top.1 e) x w
    exact LinearMap.flip_injective_iff₂.1 h
end GlobalTheory.DefiniteMult
