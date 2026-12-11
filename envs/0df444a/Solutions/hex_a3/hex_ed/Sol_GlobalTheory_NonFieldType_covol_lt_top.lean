-- Prove2me | solution 1 for GlobalTheory.NonFieldType.covol_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T04:59:33.977486+00:00
-- url     : https://prove2.me/submissions/2d124240-df9e-46c1-b276-0eb22ea7e0a7

import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_cb.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfAdjointFactorIdempotentOrthogonalSplittingRaStatement
import Definitions.hex_aa.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralTypeTestVanishStatement
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTorusFundamentalDomainFiniteMeasureStatement
import Definitions.hex_d5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassTermEqVolumeMulOrbitalIntegralStatement
import Definitions.hex_23.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleUnitaryGroupConcreteStatement
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanishStatement
import Definitions.hex_eb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishing
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b0.hex_3e.Thm_GlobalTheory_T_anisotropic_torus_fundamentalDomain_finite_measure
import Theorems.hex_d8.hex_4e.Thm_GlobalTheory_T_regularSemisimple_unitaryGroup_concrete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms (plusAlg genAlg)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH NoFixed radical)
open GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.NonFieldType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.NonFieldType
theorem _root_.solution {γ : GRat D.sp.cm.sig V.gram} (hγ : IsNonFieldAniso D.sp.cm.sig V.gram γ.1.1)
    (dt : Measure (cent (ratEmb D.sp.cm.sig V.gram γ))) [dt.IsHaarMeasure] (𝓣 : Set (cent (ratEmb D.sp.cm.sig V.gram γ)))
    (h𝓣 : IsFundamentalDomain ((GQ V).subgroupOf (cent (ratEmb D.sp.cm.sig V.gram γ))) 𝓣 dt) : dt 𝓣 < ⊤ := by
  obtain ⟨hreg, k, K, iF, iA, he, -, hK⟩ := hγ
  exact GlobalTheory.T.anisotropic_torus_fundamentalDomain_finite_measure GlobalTheory.T.regularSemisimple_unitaryGroup_concrete D V γ hreg k K he hK dt 𝓣 h𝓣
end GlobalTheory.NonFieldType
