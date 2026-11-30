-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.LT.WSp.mat_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:46.039647+00:00
-- url     : https://prove2.me/submissions/c4ec6aad-c9c2-4613-bfed-a99665982fac

import Mathlib
import Definitions.hex_7c.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplS
import Definitions.hex_94.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSGLP
import Definitions.hex_09.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSWSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LT
open Formalism.L2.SG.Pf.NcS.LT.WSp
variable {K S : Type*} [Field K] [CommRing S] (π π' : S →+* K)
namespace Formalism.L2.SG.Pf.NcS.LT.WSp
theorem _root_.solution {n : ℕ} (hinj : ∀ s t, π s = π t → π' s = π' t → s = t) (M N : Matrix (Fin n) (Fin n) S)
    (h1 : M.map π = N.map π) (h2 : M.map π' = N.map π') : M = N := by
  ext i j
  exact hinj _ _ (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
end Formalism.L2.SG.Pf.NcS.LT.WSp
