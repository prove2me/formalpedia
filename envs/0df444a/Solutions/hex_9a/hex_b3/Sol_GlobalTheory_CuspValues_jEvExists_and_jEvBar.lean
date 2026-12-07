-- Prove2me | solution 1 for GlobalTheory.CuspValues.jEvExists_and_jEvBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:25:09.588738+00:00
-- url     : https://prove2.me/submissions/df20fa55-3386-4030-b85f-0b43bc4fc4ec

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPair
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_b9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedHolomorphicFormEqMultiplicitySpaceValueStatement
import Definitions.hex_e0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSectionStatement
import Definitions.hex_16.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCuspFormTransvectionConstantTermsZeroStatement
import Definitions.hex_3e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicShapeIntegralWeightGoodEmbeddingStatement
import Definitions.hex_8f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationPrincipalLevelEqCoreLevelOpenStatement
import Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreDictionaryGoodAtGoodEmbeddingStatement
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertModelConjugationAntilinearBijectionStatement
import Definitions.hex_67.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JEvExistsAndJEvBar
import Theorems.hex_55.hex_5e.Thm_GlobalTheory_CuspValues_jEvExists
import Theorems.hex_c4.hex_26.Thm_Formalism_IndefR_FWT_FWTie_jEvExists
import Theorems.hex_5e.hex_bb.Thm_GlobalTheory_T_hilbertModel_conjugation_antilinear_bijection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspValues
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
namespace GlobalTheory.CuspValues
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), R.toLevCh.Is A.μ0 → R.IsModels → TieIn T R κ v₀ → T.pb = R.C.P.pb → JEvExists T R κ v₀ ∧ JEvBar T R κ := by
  intro D G _ _ Pl0 T0 A T _ R κ v₀ hL hM ht hp
  have h := jEvExists T R κ v₀ hL hM ht hp
  exact ⟨h, (GlobalTheory.T.hilbertModel_conjugation_antilinear_bijection D G Pl0 T0 A T R κ v₀ hM ht).2 h⟩
end GlobalTheory.CuspValues
