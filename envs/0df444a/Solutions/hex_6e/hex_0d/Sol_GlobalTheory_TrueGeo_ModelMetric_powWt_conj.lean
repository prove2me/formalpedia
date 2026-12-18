-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ModelMetric.powWt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:39:01.931235+00:00
-- url     : https://prove2.me/submissions/f16eb38f-d7ec-4f0d-b391-2241c8ffe36e

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AltSumMultilinear
import Definitions.hex_d0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArakelovTopUnique
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisorStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationInvariant
import Theorems.hex_3d.hex_06.Thm_GlobalTheory_TrueGeo_ModelMetric_base_conj
import Theorems.hex_fe.hex_33.Thm_GlobalTheory_TrueGeo_ModelMetric_h_mPow_conj
import Theorems.hex_2b.hex_0f.Thm_GlobalTheory_ShFam_ConjMet_base_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueCx
open GlobalTheory.CxPts TopologicalSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ModelMetric
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.TrueGeo.ModelMetric
theorem _root_.solution (A : Adl (cxSt F) Y) (m : ℕ) (hsm : ∀ σ, (cxSt F).mSmooth Y σ A.D (A.m σ)) {B : LB Y.X}
    {r : B.ι → Y.Fnˣ} (hr : Presents (m • A.D) B r)
    (hconj : ∀ (σ σ' : F →+* ℂ) (p : Pts Y σ) (p' : Pts Y σ') (a : Y.Fnˣ), p'.1 = spMap (starRingEnd ℂ) ≫ p.1 →
      p ∈ Var.eqnSet σ A.D a → Var.Met.h (A.m σ') a p' = Var.Met.h (A.m σ) a p) (τ τ' : F →+* ℂ) :
    (powWt A m hsm hr τ).IsConj (powWt A m hsm hr τ') := by
  intro i z z' h hz
  show -Real.log ((powMet A m τ').h (r i) z') = -Real.log ((powMet A m τ).h (r i) z)
  rw [powMet, powMet, h_mPow_conj (A.m τ) (A.m τ') (base_conj h)
    ((Var.mSmooth.posSet_eq (hsm τ)) ▸ Set.mem_univ z) (fun a ha => hconj τ τ' z z' a h ha) m
    (Var.ptsIn_subset_eqnSet hr i hz)]
end GlobalTheory.TrueGeo.ModelMetric
