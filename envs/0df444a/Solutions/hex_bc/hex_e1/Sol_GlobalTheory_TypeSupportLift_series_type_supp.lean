-- Prove2me | solution 1 for GlobalTheory.TypeSupportLift.series_type_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:59.599793+00:00
-- url     : https://prove2.me/submissions/f4ca8ec0-4760-4fb9-ba8f-bef6101d7115

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Theorems.hex_ac.hex_1f.Thm_GlobalTheory_TypeSupportLift_exists_lift_supp
import Theorems.hex_1e.hex_4e.Thm_GlobalTheory_ExportSeries_DualType_dualTypePlaces_isSplitNonconjugate_of_admissible
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_ExportSeries_redFn_eq_one_of_suppAt
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TypeSupportLift
variable {D : D7}
open Classical
namespace GlobalTheory.TypeSupportLift
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (B : Base S T), B.Good → S.SigOK → ∀ ω : PairRep S T, B.IsWeil 1 ω →
    ∀ (u : G0 B.G.Pg T.rank) (hu : u ∈ B.G.P.H), ∃ κ : GA D T, Lev.IsLevelLift T B.F.βT B.G.levT u κ ∧
      SuppAt (idem B.G.Pg) T κ ∧ ∀ (Q : Finset (Pl D.host.E)), B.admitted Q →
        ∀ (φ : ∀ PP : ↥Q, Matrix (Fin T.rank) (Fin S.rank) (kP PP.1) → ℂ) (h : GA D S) (P : PolF D T.rank S.rank) (g : GA D T),
          series B.F ω (B.vecAt Q φ) h P (g * κ) = ((B.G.P.chi ⟨u, hu⟩ : ℂˣ) : ℂ) * series B.F ω (B.vecAt Q φ) h P g := by
  intro D S T B hB hS ω hω u hu
  obtain ⟨κ, hκ, hs⟩ := exists_lift_supp B hB u
  refine ⟨κ, hκ, hs, fun Q hQ φ h P g => ?_⟩
  have hred : ∀ PP : ↥Q, redFn B.F.βT PP.1 (Lev.finE T κ) = 1 := fun PP =>
    GlobalTheory.ExportSeries.redFn_eq_one_of_suppAt B.F.βT (GlobalTheory.ExportSeries.DualType.dualTypePlaces_isSplitNonconjugate_of_admissible hQ) Finset.subset_union_left
      (Finset.mem_union_right _ (Finset.mem_union_right _ PP.2))
      (fun h => Finset.disjoint_left.1 hQ.1.disj h (Finset.mem_union_right _ PP.2)) (parLev_St hκ.2.1) hs
  have := GlobalTheory.ExportType.series_type hB hS hQ hω hu (GlobalTheory.ExportType.lifts_of_isLiftG0 hκ) (φ := φ) (φ' := φ) (fun _ => 1)
    (fun PP y => by rw [hred PP, Units.val_one, Matrix.one_mul, Units.val_one, one_mul]) h P g
  rw [this, Finset.prod_const_one, inv_one, mul_one]
end GlobalTheory.TypeSupportLift
