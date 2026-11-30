-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.LT.WSp.mat_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:58:19.939961+00:00
-- url     : https://prove2.me/submissions/5a53f8b9-5788-4e28-bc30-8ed6a2c9e361

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXGLP
import Definitions.hex_ed.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXWSp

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LT
open Formalism.L2.SG.Pf.NcX.LT.WSp
variable {K S : Type*} [Field K] [CommRing S] (π π' : S →+* K)
namespace Formalism.L2.SG.Pf.NcX.LT.WSp
theorem _root_.solution {n : ℕ} (hinj : ∀ s t, π s = π t → π' s = π' t → s = t) (M N : Matrix (Fin n) (Fin n) S)
    (h1 : M.map π = N.map π) (h2 : M.map π' = N.map π') : M = N := by
  ext i j
  exact hinj _ _ (congrArg (fun A => A i j) h1) (congrArg (fun A => A i j) h2)
end Formalism.L2.SG.Pf.NcX.LT.WSp
