-- Prove2me | solution 1 for Formalism.L2.Col.isNilpotent_of_mem_HX_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:49.644158+00:00
-- url     : https://prove2.me/submissions/38a15b27-920c-458f-a57e-f52d17b2801d

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_f9.hex_9a.Thm_Formalism_L2_Col_IsUpperUni_isNilpotent
import Theorems.hex_94.hex_f5.Thm_Formalism_L2_Col_isUpperUni_of_mem_uniUT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField IsDedekindDomain
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [CommRing κ] {n k t : ℕ} (hn : n ≤ k)
    {M : GL (Fin n) κ} (hM : M ∈ HX κ n k t 0) :
    IsNilpotent ((M : Matrix (Fin n) (Fin n) κ) - 1) :=
  (isUpperUni_of_mem_uniUT (by omega) hM).isNilpotent
end Formalism.L2.Col
