-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_two_norm_identities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:54:27.139131+00:00
-- url     : https://prove2.me/submissions/e6aca71b-7510-4eea-883a-a517e7b13e9f

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_2a.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_starConj
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX
import Theorems.hex_aa.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_difference
import Theorems.hex_1e.hex_e7.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_scaling
import Theorems.hex_37.hex_fa.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_scaling_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u))
    (F' : VanishingOnXAndXPlusGluing.FlS D T') (hF : FixedHyp D Λ F) (hPr : PrimeHyp D u T') (hT : IsTerm Λ (gS D) F F') :
    (∀ τ : D.host.E →+* ℂ, ∀ y ∈ Ylift Λ F F', ∀ y' ∈ Ylift' Λ F F', ∀ al al' : D.host.E,
      SgRel F F' y y' al al' →
        nrm (hS D) τ y - nrm (hS D) τ y' =
          ((Tu D u : ℕ) : ℝ) * ‖τ al‖ ^ 2 - (T' : ℝ) * ‖τ al'‖ ^ 2) ∧
    (∀ τ : D.host.E →+* ℂ, ∀ y ∈ Ylift Λ F F', ∀ y' ∈ Xsp F', ∀ al al' : D.host.E,
      SgRel F F' y y' al al' →
        ((Tu D u : ℕ) : ℝ) * ‖τ al‖ ^ 2 = chSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y ∧
        (T' : ℝ) * ‖τ al'‖ ^ 2 = invSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y) ∧
    (∀ τ : D.host.E →+* ℂ, ∀ y ∈ Xsp F, ∀ y' ∈ Ylift' Λ F F', ∀ al al' : D.host.E,
      SgRel F F' y y' al al' →
        ((Tu D u : ℕ) : ℝ) * ‖τ al‖ ^ 2 = invSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y' ∧
        (T' : ℝ) * ‖τ al'‖ ^ 2 = chSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y') := by
  have hc := p_starConj D
  have h0 : 0 < Tu D u := lt_of_lt_of_le (by norm_num) hPr.2.1
  have h0' : 0 < T' := lt_of_lt_of_le (by norm_num) hPr.2.2.2.1
  have hz := hF.2.2.1.2
  have hz' := hT.1.2
  refine ⟨fun τ y hy y' hy' al al' h => lemma_two_norm_difference hc F F' hz hz' τ hy.2 hy'.2 h,
    fun τ y hy y' hy' al al' h =>
      lemma_two_norm_scaling hc h0 h0' F F' hz hz' hT.2.2 (p_posX D _ h0 F) τ hy.2 hy' h,
    fun τ y hy y' hy' al al' h =>
      lemma_two_norm_scaling_right hc h0 h0' F F' hz hz' hT.2.2 (p_posX D _ h0' F') τ hy hy'.2 h⟩
end Formalism.MainNotions.LatticeGluingRadicals
