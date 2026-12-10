-- Prove2me | solution 1 for Formalism.L2.Col.hp_basePi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:19:05.200728+00:00
-- url     : https://prove2.me/submissions/b1a6f103-da50-458e-a769-e039341ca3d6

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Col
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] : BasePi (∅ : Finset (Pl E)) (1 : 𝓞 E) where
  dvd r := ⟨fun _ => one_dvd r, fun _ P hP => absurd hP (Finset.notMem_empty P)⟩
  cop := isCoprime_one_left
end Formalism.L2.Col
