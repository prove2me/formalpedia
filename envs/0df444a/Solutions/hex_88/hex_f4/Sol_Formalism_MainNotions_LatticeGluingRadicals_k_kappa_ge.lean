-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_kappa_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:11:57.13223+00:00
-- url     : https://prove2.me/submissions/628fc791-edb8-495d-b4db-c90bafae3fcd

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
import Theorems.hex_47.hex_ee.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_ch_sh_one
import Theorems.hex_e7.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_kappa_eq
import Theorems.hex_59.hex_a0.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_chSh_nonneg
import Theorems.hex_e7.hex_fd.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_invSh_nonneg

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
variable {T T' : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hc : StarConj E) (hT : 0 < T) (hT' : 0 < T') (F : LFlag S r (T : E))
    (F'' : LFlag S r (T' : E)) (hz : F.zt = F.fl.z) (hz'' : F''.zt = F''.fl.z) (hG : Gval F F'' ≠ 0)
    (hPos : PosX F) (τ : E →+* ℂ) : 1 ≤ onePlusChSh T T' F F'' τ := by
  have h1 := b_ch_sh_one hc hT hT' F F'' hz hz'' hG hPos τ
  have h2 := k_chSh_nonneg F F'' τ
  have h3 := k_invSh_nonneg F F'' τ
  rw [k_kappa_eq]
  nlinarith
end Formalism.MainNotions.LatticeGluingRadicals
