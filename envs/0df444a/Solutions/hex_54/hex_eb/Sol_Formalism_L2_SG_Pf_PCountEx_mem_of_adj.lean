-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCountEx.mem_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:08:15.906835+00:00
-- url     : https://prove2.me/submissions/ba22f67f-f8b2-4f8f-bb1a-9432f68dcb6c

import Mathlib
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_0f.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MulConjApply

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
open NumberField IsDedekindDomain ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCountEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {Mp : Loc.Model F E} {n : ℕ}
namespace Formalism.L2.SG.Pf.PCountEx
theorem _root_.solution {l : Matrix (Fin n) (Fin n) E} (hR : ∀ a b, l a b ∈ Mp.R) (a b : Fin n) :
    l.adjugate a b ∈ Mp.R := by
  let lR : Matrix (Fin n) (Fin n) Mp.R := fun a b => ⟨l a b, hR a b⟩
  have hl : lR.map Mp.R.subtype = l := by ext a b; rfl
  have h2 := congrFun (congrFun (RingHom.map_adjugate Mp.R.subtype lR) a) b
  rw [← hl, show lR.map Mp.R.subtype = Mp.R.subtype.mapMatrix lR from rfl, ← h2]
  exact (lR.adjugate a b).2
end Formalism.L2.SG.Pf.PCountEx
