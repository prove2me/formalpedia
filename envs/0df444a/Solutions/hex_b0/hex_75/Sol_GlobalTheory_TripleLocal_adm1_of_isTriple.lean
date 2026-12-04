-- Prove2me | solution 1 for GlobalTheory.TripleLocal.adm1_of_isTriple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:47:56.439157+00:00
-- url     : https://prove2.me/submissions/2629bbe1-9f0f-466e-82c3-45dd10c6bf22

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_d5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AttOfFrobMatch
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntSubMem
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHypothesesOfAttached
import Definitions.hex_82.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousNormFin
import Definitions.hex_cd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCSDOfIsEtaT
import Definitions.hex_0c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhereStatement
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Theorems.hex_cc.hex_39.Thm_GlobalTheory_TripleLocal_galois_hypotheses_of_isTriple
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_JumpDictionaryFoundation_embOver_true_apply
import Theorems.hex_c7.hex_9c.Thm_GlobalTheory_JumpDictionaryFoundation_exists_embOver
import Theorems.hex_6c.hex_d6.Thm_GlobalTheory_Published_chebotarevDegreeOne_iff_cheb
import Theorems.hex_07.hex_06.Thm_GlobalTheory_SplitFrobDense_frobDense
import Theorems.hex_ac.hex_55.Thm_GlobalTheory_TripleLocal_GalAll_hodge
import Theorems.hex_76.hex_e8.Thm_GlobalTheory_TripleLocal_IsAttachedAll_hodge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleLocal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open Formalism.L2.Host Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.RowTie (WDTie)
open GlobalTheory.HeightCounting (CharSide)
open GlobalTheory.GalOfCusp GlobalTheory.TripleGal GlobalTheory.Triple
open GlobalTheory.TypeLeaf (FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
open GlobalTheory.JumpDictionaryFoundation (exists_embOver embOver_true_apply)
namespace GlobalTheory.TripleLocal
theorem _root_.solution (hC : GlobalTheory.Published.ChebotarevDegreeOne) (hB : GlobalTheory.Published.DeRhamPotSemistable) (D : D7)
    (T : WDTie D.nd D.naut) (C₀ : CharFrame D) (S : CharSide D C₀) (hG : GalAll D T) (h2 : BlochKatoReduction.adm2 D) (h : IsTriple D) :
    BlochKatoReduction.Gen.adm1 (BlochKatoReduction.bk0 D) :=
  (galois_hypotheses_of_isTriple S (GlobalTheory.SplitFrobDense.frobDense D (GlobalTheory.Published.chebotarevDegreeOne_iff_cheb.1 hC))
    (hG.hodge hB) h2 h).1
end GlobalTheory.TripleLocal
