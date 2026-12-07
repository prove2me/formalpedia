-- Prove2me | solution 1 for GlobalTheory.TwGalInputs.galois_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:58:54.672914+00:00
-- url     : https://prove2.me/submissions/1cd6631c-6e33-4338-96de-58ec15d0c600

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Definitions.hex_2f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaximalIdealIff
import Definitions.hex_1d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfIsOfFinOrderOfCharpoly
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricPropertiesAllOfBound
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsToricEltOfIsLamTie
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullDegreeLabelForcesTrivialWildInertiaStatement
import Definitions.hex_b0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInputs
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ef.hex_4c.Thm_GlobalTheory_LamTie_isToricElt_of_isLamTie
import Theorems.hex_6c.hex_d6.Thm_GlobalTheory_Published_chebotarevDegreeOne_iff_cheb
import Theorems.hex_e6.hex_da.Thm_GlobalTheory_SettingHypotheses_setHyp_of_isTriple_of_galHodge
import Theorems.hex_07.hex_06.Thm_GlobalTheory_SplitFrobDense_frobDense
import Theorems.hex_e5.hex_1a.Thm_GlobalTheory_T_full_degree_label_forces_trivial_wild_inertia
import Theorems.hex_71.hex_49.Thm_GlobalTheory_ToricAssembly_toric_properties
import Theorems.hex_b0.hex_c7.Thm_GlobalTheory_TripleAdm_adm2_of_isTriple
import Theorems.hex_cc.hex_39.Thm_GlobalTheory_TripleLocal_galois_hypotheses_of_isTriple
import Theorems.hex_4e.hex_16.Thm_GlobalTheory_Triple_IsTripleFor_triple
import Theorems.hex_b4.hex_cd.Thm_GlobalTheory_Triple_IsTripleOf_sig_all
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_Triple_satake_identity_of_isTriple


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
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwGalInputs
namespace GlobalTheory.TwGalInputs
theorem _root_.solution : GlobalTheory.Published.ChebotarevDegreeOne → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.ToricDenominator → ∀ (D : D7) (G : GalSide D), GlobalTheory.TripleLocal.GalHodge D G.wd → BlochKatoReduction.adm1 (BlochKatoReduction.bk0 D) ∧ BlochKatoReduction.adm2 D ∧ BlochKatoReduction.adm8 D ∧ AllGood D.nexp ∧ D.nexp.sig_all ∧ (∃ N0, BlochKatoReduction.adm9 D N0) ∧ BlochKatoReduction.adm10 D ∧ ∀ i, D.ntw.NonzeroIndexPlace i → BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) i := by
  intro hC hArt hTor D G hGH
  have h2 : BlochKatoReduction.adm2 D := GlobalTheory.TripleAdm.adm2_of_isTriple D G.triple (GlobalTheory.T.full_degree_label_forces_trivial_wild_inertia D G.wd G.lab)
  have hF : GlobalTheory.TypeLeaf.FrobDense D :=
    GlobalTheory.SplitFrobDense.frobDense D (GlobalTheory.Published.chebotarevDegreeOne_iff_cheb.1 hC)
  have hg := GlobalTheory.TripleLocal.galois_hypotheses_of_isTriple G.chr hF hGH h2 G.triple
  have hs := GlobalTheory.Triple.satake_identity_of_isTriple D G.triple
  have hL := GlobalTheory.LamTie.isToricElt_of_isLamTie D _ D.ntw G.lam G.lamOk G.lamTie
  obtain ⟨N0, h9, h10, -⟩ := GlobalTheory.ToricAssembly.toric_properties hArt hTor D hL.1
  exact ⟨hg.1, h2, hg.2.1, hs.2.1, hs.2.2, ⟨N0, h9⟩, h10,
    GlobalTheory.SettingHypotheses.setHyp_of_isTriple_of_galHodge hC D G.wd G.cf G.chr hGH h2 G.triple G.lam G.lamOk G.lamTie G.rank G.primes⟩
end GlobalTheory.TwGalInputs
