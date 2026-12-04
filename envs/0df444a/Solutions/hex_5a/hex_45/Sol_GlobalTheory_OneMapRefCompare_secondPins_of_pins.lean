-- Prove2me | solution 1 for GlobalTheory.OneMapRefCompare.secondPins_of_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:29:05.812481+00:00
-- url     : https://prove2.me/submissions/90b3b6d0-face-4a10-91c4-5504b683c926

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_13.hex_5b.Thm_GlobalTheory_OneMapRefCompare_covPin_unitCov
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_88.hex_0e.Thm_Formalism_IndefR_FWT_embV_eq_embF
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_15.hex_62.Thm_GlobalTheory_PhaseRationalDegenerate_IsRat_act
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
  (O : OMDat T.toCore R i Unit fun _ => A.μ0) (κ : WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : (R.MW i (sg0 D A)).Vec)
  (h : O.Cl' () → GA D (Vc D i))
set_option maxHeartbeats 1000000
namespace GlobalTheory.OneMapRefCompare
theorem _root_.solution {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ} (hP : O.Pins κ v₀ (iotaW T i) x₀) :
    ∃ h, Reads O v₀ h ∧ SecondPins O κ v₀ h := by
  obtain ⟨h, J', h1, h2, h3, h4⟩ := (hP.tuple ()).reps
  have e : embV D O.jL = fun τ => embF O.c' (tauE D τ) := funext fun τ => embV_eq_embF O.c' O.jL hP.lift.field τ
  refine ⟨h, ⟨h3, h4⟩, ⟨hP.lift, hP.act.1, hP.act.2, O.hw, by rw [e]; exact hP.io⟩,
    ⟨covPin_unitCov fun _ => hP.cov (), (hP.tuple ()).half, rfl⟩, O.bad (), J', O.Lh (), O.B (), O.epF (), O.φ (),
    (hP.bad ()).2, h1, (hP.reps ()).1, (hP.reps ()).2, h2, (hP.tuple ()).B, (hP.ep ()).2, (hP.ep ()).1, (hP.tuple ()).phi,
    fun _ => hP.w ()⟩
end GlobalTheory.OneMapRefCompare
