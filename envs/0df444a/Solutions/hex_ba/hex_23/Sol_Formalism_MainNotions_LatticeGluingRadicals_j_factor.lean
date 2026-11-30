-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:32.325611+00:00
-- url     : https://prove2.me/submissions/f790c66e-8198-4fca-be4c-1f260e0fcb6c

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
import Theorems.hex_48.hex_9d.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_arch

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hS : StarConj E) {u w : Fin e → S.V}
    (hpu : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (u i)) (hpw : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (w i))
    (B : Matrix (Fin e) (Fin e) E)
    (hbd : ∀ (τ : E →+* ℂ) (x : Fin e → E) (j : Fin e), ‖τ (∑ i, star (x i) * B i j)‖ ≤
      2 * Real.sqrt (∑ i, ‖τ (x i)‖ ^ 2 * nrm S τ (u i)) * Real.sqrt (nrm S τ (w j))) (τ : E →+* ℂ) :
    ‖τ (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B).det‖ *
      ‖τ (Matrix.diagonal (fun i => (S.hT (w i) (w i))⁻¹) * B.conjTranspose).det‖ ≤ 4 ^ e := by
  have h := j_arch τ (hS τ) (fun i => S.hT (u i) (u i)) (fun i => S.hT (w i) (w i))
    (fun i => nrm S τ (u i)) (fun i => nrm S τ (w i)) (fun i => c_nrm_real hS τ (u i))
    (fun i => c_nrm_real hS τ (w i)) (hpu τ) (hpw τ) B (hbd τ)
  have P1 : 0 < ∏ i, nrm S τ (u i) := Finset.prod_pos fun i _ => hpu τ i
  have P2 : 0 < ∏ i, nrm S τ (w i) := Finset.prod_pos fun i _ => hpw τ i
  have n1 : ∀ v : Fin e → S.V, (∀ i, 0 < nrm S τ (v i)) →
      ‖τ (∏ i, (S.hT (v i) (v i))⁻¹)‖ = (∏ i, nrm S τ (v i))⁻¹ := by
    intro v hv
    rw [map_prod, norm_prod, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_inv₀, c_nrm_real hS, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv i)]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_conjTranspose,
    map_mul, map_mul, norm_mul, norm_mul, n1 u (hpu τ), n1 w (hpw τ), hS τ, RCLike.norm_conj]
  have : (∏ i, nrm S τ (u i))⁻¹ * ‖τ B.det‖ * ((∏ i, nrm S τ (w i))⁻¹ * ‖τ B.det‖) =
      ‖τ B.det‖ ^ 2 / ((∏ i, nrm S τ (u i)) * ∏ i, nrm S τ (w i)) := by
    field_simp
  rw [this, div_le_iff₀ (by positivity), ← mul_assoc]
  exact h
end Formalism.MainNotions.LatticeGluingRadicals
