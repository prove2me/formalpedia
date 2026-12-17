-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingLattice.lat_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:02.642016+00:00
-- url     : https://prove2.me/submissions/ebede8cc-2280-40e1-b7a9-70232b08be62

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_be.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbedding
import Theorems.hex_b8.hex_24.Thm_GlobalTheory_UnitaryEmbeddingLattice_qM_mul_a
import Theorems.hex_d1.hex_30.Thm_GlobalTheory_UnitaryEmbeddingLattice_phiRow_mul_P
import Theorems.hex_b8.hex_12.Thm_GlobalTheory_UnitaryEmbeddingLattice_phiRow_mul_a
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_9e.hex_3c.Thm_GlobalTheory_DualLat_mem_one_iff
import Theorems.hex_d9.hex_db.Thm_GlobalTheory_IdealTransport_mem_one_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_db.hex_6b.Thm_GlobalTheory_SeamSelfDual_mem_one_iff
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_47.hex_4a.Thm_GlobalTheory_UnitaryEmbeddingProperties_qM_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingLattice
variable {D : D7} {Y V : HSp D}
local notation "inc" => Formalism.UG.inclE (F := D.host.F) (E := D.host.E) (Formalism.L2.Herm.Af D.host.F)
namespace GlobalTheory.UnitaryEmbeddingLattice
theorem _root_.solution (d : HermitianOrthogonalExtensionData Y V 1 1) (Λ : Lat Y) {v : Fin V.rank → D.host.E} (hv : v ∈ d.lat Λ fun _ => 1) :
    GlobalTheory.UnitaryEmbeddingProperties.qM d *ᵥ v ∈ Λ ∧ ∃ o : 𝓞 D.host.E, (o : D.host.E) = (phiRow d *ᵥ v) 0 := by
  obtain ⟨y, hy, u, hu, rfl⟩ := hv
  have e1 : GlobalTheory.UnitaryEmbeddingProperties.qM d *ᵥ (frameMat V Y d.ι *ᵥ y + d.a *ᵥ u) = y := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, GlobalTheory.UnitaryEmbeddingProperties.qM_mul, qM_mul_a,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  have e2 : phiRow d *ᵥ (frameMat V Y d.ι *ᵥ y + d.a *ᵥ u) = u := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, phiRow_mul_P, phiRow_mul_a,
      Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
  refine ⟨by rw [e1]; exact hy, ?_⟩
  rw [e2]
  obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 (hu 0)
  exact ⟨o, ho⟩
end GlobalTheory.UnitaryEmbeddingLattice
