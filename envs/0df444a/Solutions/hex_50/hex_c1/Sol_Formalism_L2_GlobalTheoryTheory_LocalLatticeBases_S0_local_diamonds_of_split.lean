-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_diamonds_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:39.0162+00:00
-- url     : https://prove2.me/submissions/895fedf3-ecfc-4a4d-b525-a0415a605678

import Definitions.hex_42.hex_8f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplexSpanBlockActionStable
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_36.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplementSmulLocalExtensionMatrix
import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Theorems.hex_de.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_unit_lift_int_prime_field
import Theorems.hex_7e.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_local_diamond_of_split_idempotent
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hs : SplitAtT Tf.atT) : LocalDiamondElementsExist Tf := by
  intro i hi h0 v a
  obtain ⟨k, hk, hkT⟩ := unit_lift_int_prime_field (D.mem u).A.T_prime ((D.mem u).A.card_Fv v) a
  obtain ⟨e, he, hee, hσ⟩ := hs v
  exact ⟨k, hk, local_diamond_of_split_idempotent (Tf.cls i hi h0).lev _ _ (D.mem u).A.T_prime k hkT e he hee hσ⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
