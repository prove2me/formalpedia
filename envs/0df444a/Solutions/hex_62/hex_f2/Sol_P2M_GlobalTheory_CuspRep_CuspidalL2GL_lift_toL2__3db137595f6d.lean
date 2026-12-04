-- Prove2me | solution 1 for P2M_GlobalTheory_CuspRep_CuspidalL2GL_lift_toL2__3db137595f6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:34:00.770979+00:00
-- url     : https://prove2.me/submissions/7ca6d5bf-e0df-4c5c-bba4-0126125828ab

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a))
variable {μ} {φ : GA E a → ℂ} {V : Submodule ℂ (Sm E a)} {F : L2 (latticeGL E a) μ}
variable [μ.IsHaarMeasure]
namespace GlobalTheory.CuspRep.CuspidalL2GL
theorem _root_.solution (h : ∀ φ ∈ V, MemL2Quotient (latticeGL E a) μ φ.1) (φ : V) :
    lift (latticeGL E a) (toL2ₗ μ V h φ) =ᵐ[μ] φ.1.1 := (h φ φ.2).lift_toL2_ae_eq
end GlobalTheory.CuspRep.CuspidalL2GL
