-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.projSelf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:35:04.202989+00:00
-- url     : https://prove2.me/submissions/b6bccaa9-d470-45a6-95ef-328ed4055db4

import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Definitions.hex_46.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsPack
import Definitions.hex_c3.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieP_TCoord
import Definitions.hex_df.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieVals
import Theorems.hex_93.hex_b6.Thm_Formalism_L2_FormalSeriesBounds_gmPack_holds
import Theorems.hex_75.hex_f2.Thm_Formalism_L2_FormalSeriesBounds_projSelf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o)) : ProjSelfSt Y p :=
  projSelf_of Y p fun o => gmPack_holds Y (p o)
end Formalism.L2.FormalSeriesBounds
