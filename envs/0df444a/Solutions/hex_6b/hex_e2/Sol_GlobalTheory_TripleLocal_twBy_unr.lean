-- Prove2me | solution 1 for GlobalTheory.TripleLocal.twBy_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:29:15.877813+00:00
-- url     : https://prove2.me/submissions/30b00710-d4ff-45f4-b602-6bb99ef26a4f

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
import Theorems.hex_d5.hex_9a.Thm_GlobalTheory_TripleLocal_rankOneCuspidal_unitaryChar_equiv_apply_symm
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_9c.hex_db.Thm_GlobalTheory_GalChar_IsGal_unr_iff
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unr_iff
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_JumpDictionaryFoundation_embOver_true_apply
import Theorems.hex_c7.hex_9c.Thm_GlobalTheory_JumpDictionaryFoundation_exists_embOver
import Theorems.hex_1f.hex_1f.Thm_GlobalTheory_TripleLocal_IsAttachedAway_frob
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_WeilDeligne_WD_frobEig_char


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
variable {D : D7} {C₀ : CharFrame D} (S : CharSide D C₀) {n : ℕ} (π : D.naut.CG n) {ξ : HChar D.host.E} (hξ : ξ.IsUnitary)
variable {π}
namespace GlobalTheory.TripleLocal
theorem _root_.solution {w : PlE D.host} (h : D.naut.unr (D.naut.locG π w)) (h' : ξ.UnrAt w) :
    D.naut.unr (D.naut.locG (twBy S π hξ) w) ∧ D.naut.frobEig (D.naut.locG (twBy S π hξ) w) =
      (D.naut.frobEig (D.naut.locG π w)).map (· * ((ξ.val w : ℂˣ) : ℂ)⁻¹) := by
  have h1 : (S.e1 (S.e1.symm ⟨ξ, hξ⟩)).1.UnrAt w := by rwa [rankOneCuspidal_unitaryChar_equiv_apply_symm]
  have h2 := (S.unr_iff _ w).2 h1
  have h3 := S.frob _ w h1
  rw [rankOneCuspidal_unitaryChar_equiv_apply_symm, Units.val_inv_eq_inv_val] at h3
  rw [twBy, D.naut.locG_tw]
  exact ⟨D.naut.unr_char _ _ (D.naut.locG_dim _ _) h h2, D.naut.frobEig_char _ _ _ h h2 (D.naut.locG_dim _ _) h3⟩
end GlobalTheory.TripleLocal
