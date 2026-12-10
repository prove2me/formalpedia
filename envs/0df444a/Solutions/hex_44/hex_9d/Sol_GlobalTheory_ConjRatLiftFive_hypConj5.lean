-- Prove2me | solution 1 for GlobalTheory.ConjRatLiftFive.hypConj5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:11.101461+00:00
-- url     : https://prove2.me/submissions/7db44c9b-b6bc-4891-93a2-992dab00c856

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_02.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLiftOfOneMap
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JEvExistsAndJEvBar
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvInjOfIsModelsOfTie
import Definitions.hex_09.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasisOfFive
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIoConjOfFive
import Definitions.hex_c1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharactersEmbeddingsOfCharacterisationStatement
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftOfCharacterisationClausesStatement
import Definitions.hex_60.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftUniqueAndBaseDatumStatement
import Definitions.hex_a6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftPhaseConjReadingsFiveClausesStatement
import Definitions.hex_2b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatio
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_2b.hex_45.Thm_GlobalTheory_EtaConjType_resEta_hasInfExp_of_isEtaConj_ofFive
import Theorems.hex_db.hex_a3.Thm_GlobalTheory_GalLift_hypConj_of_chars_ofFive
import Theorems.hex_09.hex_17.Thm_GlobalTheory_GalLift_labels_overK
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne GlobalTheory.GalLift.Assembly
open GlobalTheory GlobalTheory.ConjRatLiftFive
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {F : Face D A}
  {κw : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.ConjRatLiftFive
theorem _root_.solution (hR : GlobalTheory.Core5 R F) (i : Fin D.R.m) {σ : D.what₂.LL →+* ℂ} (hσ : OverK σ) {μ' η' : (AE D)ˣ →* Circle}
    (hμ : ChiAt R i σ μ') (hη : IsEtaConj σ R.eta η') : HypConj R i σ μ' η' :=
  (GlobalTheory.GalLift.hypConj_of_chars_ofFive R F hR i σ ((GlobalTheory.GalLift.labels_overK σ).1 hσ).1 ((GlobalTheory.GalLift.labels_overK σ).1 hσ).2).2 μ' η' hμ hη
    (GlobalTheory.EtaConjType.resEta_hasInfExp_of_isEtaConj_ofFive R F hR i σ hσ η' hη).1 (GlobalTheory.EtaConjType.resEta_hasInfExp_of_isEtaConj_ofFive R F hR i σ hσ η' hη).2
end GlobalTheory.ConjRatLiftFive
