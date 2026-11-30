-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_nrm_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:47.892424+00:00
-- url     : https://prove2.me/submissions/9b9a4f5e-45e8-4290-a555-550c88ccc241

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
import Theorems.hex_31.hex_5e.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_nrm_real
import Theorems.hex_fd.hex_54.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_hT_iota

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hS : StarConj E) {u : Fin e → S.V} (hou : ∀ i j, i ≠ j → S.hT (u i) (u j) = 0)
    (τ : E →+* ℂ) (x : Fin e → E) :
    nrm S τ (j_iota u x) = ∑ i, ‖τ (x i)‖ ^ 2 * nrm S τ (u i) := by
  unfold nrm
  rw [j_hT_iota hou, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, hS, c_nrm_real hS]
  have : (starRingEnd ℂ) (τ (x i)) * ((nrm S τ (u i) : ℝ) : ℂ) * τ (x i) =
      ((‖τ (x i)‖ ^ 2 * nrm S τ (u i) : ℝ) : ℂ) := by
    rw [mul_right_comm, mul_comm ((starRingEnd ℂ) (τ (x i))), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [this, Complex.ofReal_re]
  rfl
end Formalism.MainNotions.LatticeGluingRadicals
