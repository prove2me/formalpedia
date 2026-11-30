-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_locLen_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:08:51.715133+00:00
-- url     : https://prove2.me/submissions/2ef491e4-d1fb-4077-9ae9-07d729ae6641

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
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_12.hex_4e.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_len_ne_top
import Theorems.hex_d1.hex_ea.Thm_Formalism_HermitianLatticesTheory_indexBasic_len_add
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono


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
theorem _root_.solution (p : Ideal (𝓞 E)) [p.IsPrime] {A B C : Submodule (𝓞 E) W} (hA : A.FG)
    (hCB : C ≤ B) (hBA : B ≤ A) (h : g_Comm A C) :
    locLen p A C = locLen p B C + locLen p A B := by
  have e := indexBasic_len_add (localization₂ p C) (localization₂ p B) (localization₂ p A) (locBasic_locS_mono _ hCB)
    (locBasic_locS_mono _ hBA)
  unfold locLen
  rw [e, ENat.toNat_add (g_len_ne_top p (g_fg_le hA hBA) (g_Comm_mono h hBA le_rfl))
    (g_len_ne_top p hA (g_Comm_mono h le_rfl hCB))]
end Formalism.MainNotions.LatticeGluingRadicals
