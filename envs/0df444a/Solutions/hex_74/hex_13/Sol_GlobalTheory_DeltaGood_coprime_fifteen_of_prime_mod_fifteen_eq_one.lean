-- Prove2me | solution 1 for GlobalTheory.DeltaGood.coprime_fifteen_of_prime_mod_fifteen_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:42:23.632487+00:00
-- url     : https://prove2.me/submissions/1e0ffded-6f31-4bd8-942b-3a7d1f179ec8

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_58.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AnticyclotomicTwistRamifiedPlacesSplitStatement
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitSetInertiaPowerTrivialStatement
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinTwistingCharacterDeltaGood
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.L2.Host (embLL0)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DeltaGood
namespace GlobalTheory.DeltaGood
theorem _root_.solution {q : ℕ} (hq : q.Prime) (hm : q % 15 = 1) : Nat.Coprime 15 q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  have h1 : q = 1 := by omega
  exact hq.one_lt.ne' h1
end GlobalTheory.DeltaGood
