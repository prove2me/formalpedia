-- Prove2me | solution 1 for Formalism.L2.SG.Pf.one_le_Jmax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:24.886529+00:00
-- url     : https://prove2.me/submissions/d41ae796-9358-4609-a9fa-c3ba88f99ea8

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_da.hex_b9.Thm_Formalism_L2_SG_Pf_lev_le_levC
import Theorems.hex_b5.hex_13.Thm_Formalism_L2_SG_Pf_Jmax_bdd
import Theorems.hex_3d.hex_76.Thm_Formalism_L2_SG_Pf_BBne_class

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {t : Term V M r} (hB : BBne (H := H) t) : 1 ≤ Jmax H t := by
  obtain ⟨y, _, hy⟩ := BBne_class hB
  exact le_trans hy (le_trans (lev_le_levC t y) (le_csSup (Jmax_bdd t) ⟨_, rfl⟩))
end Formalism.L2.SG.Pf
