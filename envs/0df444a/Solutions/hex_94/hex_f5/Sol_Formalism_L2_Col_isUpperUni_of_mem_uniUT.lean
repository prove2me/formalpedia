-- Prove2me | solution 1 for Formalism.L2.Col.isUpperUni_of_mem_uniUT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:46:51.977183+00:00
-- url     : https://prove2.me/submissions/e474771f-ab19-4c4e-80a3-0f70bc54c7bd

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent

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
theorem _root_.solution {κ : Type} [CommRing κ] {n a : ℕ} {bl : List ℕ} (hn : n ≤ a)
    {M : GL (Fin n) κ} (hM : M ∈ uniUT n κ a bl) :
    IsUpperUni (M : Matrix (Fin n) (Fin n) κ) := by
  obtain ⟨-, h2, h3⟩ := mem_uniUT.mp hM
  exact ⟨fun i j hji => h2 i j (lt_of_lt_of_le i.2 hn) hji, fun i => h3 i (lt_of_lt_of_le i.2 hn)⟩
end Formalism.L2.Col
