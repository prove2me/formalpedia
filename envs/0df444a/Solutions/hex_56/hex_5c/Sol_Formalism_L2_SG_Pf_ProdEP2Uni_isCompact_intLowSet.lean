-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.isCompact_intLowSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:28:55.432248+00:00
-- url     : https://prove2.me/submissions/b83940d4-fe7e-4dce-9d54-8a01d489c86a

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_73.hex_a5.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_isClosed_intLowSet
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_81.hex_59.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_t2E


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
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution (hRc : IsCompact ((M p).R : Set (D.s.atP p).Ep)) :
    IsCompact {l : MP p | TieN.IntLow (M p) l} := by
  haveI := (D.s.atP p).lf
  haveI := t2E (M p)
  have hK : IsCompact (Set.univ.pi fun _ : Fin (D.R.rS + 1) => Set.univ.pi fun _ : Fin (D.R.rS + 1) =>
      ((M p).R : Set (D.s.atP p).Ep)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hRc
  refine hK.of_isClosed_subset (isClosed_intLowSet M hRc.isClosed) ?_
  intro l hl
  exact Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => hl.2.2 i j
end Formalism.L2.SG.Pf.ProdEP2Uni
