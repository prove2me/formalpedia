-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_DetBBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:53:06.544354+00:00
-- url     : https://prove2.me/submissions/071a8ae3-14b9-4430-aa7a-8377eb8f8782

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
import Theorems.hex_03.hex_06.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_rankV
import Theorems.hex_a0.hex_46.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_rankHp_k
import Theorems.hex_d2.hex_b3.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_detB_gen
import Theorems.hex_54.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_finrank
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u))
    (F' F'' : VanishingOnXAndXPlusGluing.FlS D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (hF : FixedHyp D Λ F) (hPr : PrimeHyp D u T') (hT' : IsTerm Λ (gS D) F F') (hT'' : IsTerm Λ (gS D) F F'')
    (hP : IsPair Λ F F' F'' β (gS D)) (W : Submodule D.host.E (hS D).V) (hW : WHyp D F W)
    (hnd : BNondeg Λ F F' F'' β) : DetBBound D Λ (gS D) F F' F'' β W := by
  have h0 : 0 < Tu D u := lt_of_lt_of_le (by norm_num) hPr.2.1
  have h0' : 0 < T' := lt_of_lt_of_le (by norm_num) hPr.2.2.2.1
  have hg : 0 < gS D := Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  have h := j_detB_gen (p_starConj D) hF.1 hF.2.1 hg hF.2.2.1 hT'.1 hT''.1 hT'.2.2 hT''.2.2 hP
    (p_posX D _ h0 F) (p_posX D _ h0' F'') hW
    (a_rankHp_k Λ hF.1 F F' hF.2.2.1.2 hT'.1.2 hT'.2.2 D.R.k (p_rankV D))
    (a_rankHp_k Λ hF.1 F F'' hF.2.2.1.2 hT''.1.2 hT''.2.2 D.R.k (p_rankV D)) hnd
  rw [j_finrank] at h
  unfold DetBBound
  have e1 : 2 * D.R.f * (s0 Λ F F' F'' β D.R.k - 1) = (s0 Λ F F' F'' β D.R.k - 1) * (2 * D.R.f) := by ring
  have e2 : (4 : ℝ) ^ ((s0 Λ F F' F'' β D.R.k - 1) * D.R.f) =
      2 ^ ((s0 Λ F F' F'' β D.R.k - 1) * (2 * D.R.f)) := by
    have : (s0 Λ F F' F'' β D.R.k - 1) * (2 * D.R.f) = 2 * ((s0 Λ F F' F'' β D.R.k - 1) * D.R.f) := by ring
    have gen : ∀ N : ℕ, (4 : ℝ) ^ N = 2 ^ (2 * N) := fun N => by rw [pow_mul]; norm_num
    rw [this, gen]
  rw [e1, e2]
  exact h
end Formalism.MainNotions.LatticeGluingRadicals
