-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_rad_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:03.958134+00:00
-- url     : https://prove2.me/submissions/f059bd63-8ce7-409e-a36b-d99b0abeff8e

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
import Theorems.hex_ca.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_double_span_is_compl_orth
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_ab.hex_c1.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_symm0
import Theorems.hex_e2.hex_b9.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_radL
import Theorems.hex_7d.hex_77.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_orth_orth
import Theorems.hex_fa.hex_68.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_bForm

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
variable {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hU'' : HU Λ F F'') (hG'' : Gval F F'' ≠ 0) {x : S.V} (hx : x ∈ radL Λ F F' F'' β) :
    x - β x ∈ UUE Λ F F'' := by
  have hc := double_span_is_compl_orth F F'' hG''
  have h2 : orth S (orth S (UUE Λ F F'')) = UUE Λ F F'' := by
    rw [hU'']; exact d_orth_orth _ hc
  rw [← h2, c_mem_orth]
  intro x'' hx''
  have := (c_mem_radL.1 hx).2 x'' hx''
  rw [k_bForm] at this
  exact c_symm0 this
end Formalism.MainNotions.LatticeGluingRadicals
