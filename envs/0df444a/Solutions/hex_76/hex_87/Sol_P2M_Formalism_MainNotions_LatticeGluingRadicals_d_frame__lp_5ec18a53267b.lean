-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LatticeGluingRadicals_d_frame__lp_5ec18a53267b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:13:16.443664+00:00
-- url     : https://prove2.me/submissions/bddcfabb-6b06-4cf7-b9a9-25ac79177b94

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
import Theorems.hex_c6.hex_c8.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_lp_mono
import Theorems.hex_8a.hex_c4.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_osmul
import Theorems.hex_e2.hex_a4.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_frame_lp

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {g : ℕ} (hFix : IsFixedConv Λ g F) (hzΛ : F.fl.z ∈ Λ)
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hξ : AdmWit Λ g F F' ξ)
    (Q : HeightOneSpectrum (𝓞 E)) (hgQ : (g : 𝓞 E) ∈ Q.asIdeal) (b : Fin (r + 1)) :
    frame F' b ∈ d_lp Q Λ := by
  have e : frame F' b = (frame F' b - frameAct (frame F) ξ b) + frameAct (frame F) ξ b := by abel
  rw [e]
  refine add_mem (d_lp_mono Q Submodule.smul_le_right (hξ.2.2 b Q hgQ)) ?_
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [← d_osmul]
  exact Submodule.smul_mem _ _ (d_frame_lp hFix hzΛ Q hgQ a)
end Formalism.MainNotions.LatticeGluingRadicals
