-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_Psi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:29:15.29901+00:00
-- url     : https://prove2.me/submissions/5a678823-e2f0-49f7-94b2-3f6288b8093d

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
import Theorems.hex_3f.hex_27.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_mono
import Theorems.hex_89.hex_74.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_locLen_add
import Theorems.hex_9a.hex_56.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fms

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
open NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {A B C : Submodule (𝓞 E) W} (hA : A.FG) (hCB : C ≤ B) (hBA : B ≤ A)
    (h : g_Comm A C) : g_Psi A C = g_Psi B C * g_Psi A B := by
  unfold g_Psi
  rw [← finprod_mul_distrib (g_fms B C (g_Comm_mono h hBA le_rfl)) (g_fms A B (g_Comm_mono h le_rfl hCB))]
  congr 1
  funext P
  rw [g_locLen_add P.asIdeal hA hCB hBA h, pow_add]
end Formalism.MainNotions.LatticeGluingRadicals
