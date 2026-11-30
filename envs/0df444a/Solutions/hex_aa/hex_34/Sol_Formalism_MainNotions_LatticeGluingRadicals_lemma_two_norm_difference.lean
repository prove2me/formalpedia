-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_two_norm_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:54.94625+00:00
-- url     : https://prove2.me/submissions/af855b85-8ca2-4a6b-848c-cd6c2a00598f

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
import Theorems.hex_b4.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_iv_E
import Theorems.hex_24.hex_ac.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_tau_norm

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hc : StarConj E) {T T' : ℕ} (F : LFlag S r (T : E)) (F' : LFlag S r (T' : E))
    (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (τ : E →+* ℂ) {y y' : S.V}
    (hy : y ∈ orth S (Xplus F)) (hy' : y' ∈ orth S (Xplus F')) {al al' : E}
    (h : SgRel F F' y y' al al') :
    nrm S τ y - nrm S τ y' = (T : ℝ) * ‖τ al‖ ^ 2 - (T' : ℝ) * ‖τ al'‖ ^ 2 := by
  have h1 := congrArg τ (b_iv_E F F' hz hz' hy hy' h)
  rw [map_sub, map_sub, map_mul τ (T : E), map_mul τ (T' : E), b_tau_norm hc, b_tau_norm hc, map_natCast,
    map_natCast] at h1
  have h2 : τ (S.hT y y) - τ (S.hT y' y') =
      (((T : ℝ) * ‖τ al‖ ^ 2 - (T' : ℝ) * ‖τ al'‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1]; push_cast; ring
  have h3 := congrArg Complex.re h2
  rw [Complex.sub_re, Complex.ofReal_re] at h3
  exact h3
end Formalism.MainNotions.LatticeGluingRadicals
