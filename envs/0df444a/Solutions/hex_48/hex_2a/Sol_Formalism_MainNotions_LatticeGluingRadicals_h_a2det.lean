-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_a2det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:48:46.96869+00:00
-- url     : https://prove2.me/submissions/ba2f1af6-7eef-446c-9420-b1fed36d9b13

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
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX
import Theorems.hex_90.hex_8f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_gS_pos
import Theorems.hex_43.hex_f9.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_a2det_gen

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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (T' : ℕ) (Λ : Submodule (𝓞 D.host.E) (hS D).V)
    (F : LFlag (hS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' F'' : LFlag (hS D) D.R.rS ((T' : ℕ) : D.host.E))
    (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (hF : FixedHyp D Λ F) (hPr : PrimeHyp D u T') (hT' : IsTerm Λ (gS D) F F')
    (hT'' : IsTerm Λ (gS D) F F'') (hP : IsPair Λ F F' F'' β (gS D))
    (W : Submodule D.host.E (hS D).V) (hW : WHyp D F W) :
    latDet (hS D) (Mlat Λ F F' F'' β (gS D)) ^ 2 =
      latDet (hS D) (La Λ (gS D) F F') * latDet (hS D) (La Λ (gS D) F F'') /
        (latDet (hS D) (Psi Λ F F' F'' β W (La Λ (gS D) F F')) *
          latDet (hS D) (Psi Λ F F' F'' β W (La Λ (gS D) F F''))) :=
  h_a2det_gen hF.1 (g_gS_pos D) hF.2.2.1 hT'.1 hT''.1 hT'.2.2 hT''.2.2 hP
    (p_posX D _ (lt_of_lt_of_le (by norm_num) hPr.2.1) F) hW
end Formalism.MainNotions.LatticeGluingRadicals
