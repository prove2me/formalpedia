-- Prove2me | solution 1 for GlobalTheory.PtDescent.fd_fieldRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:21.285605+00:00
-- url     : https://prove2.me/submissions/0efdafe1-535f-4ce4-a3cf-4b6b3573145e

import Mathlib
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramPosSemidef
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_6a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordLat
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsChartIndependence
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_69.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingPointFiniteDescentStatement
import Definitions.hex_ce.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTangentEmbedding
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi Formalism.L2.Pj
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.LieHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.HeightParts GlobalTheory.LieMet
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtDescent
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open CategoryTheory.Limits
namespace GlobalTheory.PtDescent
theorem _root_.solution {A : Type} [Field A] [CharZero A] [FiniteDimensional ℚ A] (f : A →+* Qb) :
    FiniteDimensional ℚ f.toRatAlgHom.fieldRange := by
  let g : A →ₗ[ℚ] f.toRatAlgHom.fieldRange :=
    (f.toRatAlgHom.codRestrict f.toRatAlgHom.fieldRange.toSubalgebra (fun x => ⟨x, rfl⟩)).toLinearMap
  refine Module.Finite.of_surjective g ?_
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩
end GlobalTheory.PtDescent
