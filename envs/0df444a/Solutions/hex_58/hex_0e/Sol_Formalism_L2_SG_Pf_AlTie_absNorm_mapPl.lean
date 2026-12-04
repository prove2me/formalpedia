-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.absNorm_mapPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:09:50.357855+00:00
-- url     : https://prove2.me/submissions/bb159f9f-35eb-42b8-a461-45f1975fe503

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Theorems.hex_98.hex_f5.Thm_P2M_Formalism_L2_SG_Pf_AlTie_asIdeal_mapPl__21bc648f8403

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] (j : F ≃+* L)
    (v : HeightOneSpectrum (𝓞 F)) : Ideal.absNorm (mapPl j v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv v.asIdeal (mapPl j v).asIdeal (RingOfIntegers.mapRingEquiv j)
    (asIdeal_mapPl' j v)).toEquiv.symm
end Formalism.L2.SG.Pf.AlTie
