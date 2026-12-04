-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTie.continuous_compEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:47:46.437488+00:00
-- url     : https://prove2.me/submissions/720d7f44-e8c0-43e3-9f4e-daf4281996db

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open NumberField IsDedekindDomain
open scoped TensorProduct
open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
namespace Formalism.L2.SG.Pf.AlTie
theorem _root_.solution (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) : Continuous (compEquiv j w) := by
  have h : Continuous (fun y : w.adicCompletion E =>
      (HeightOneSpectrum.adicCompletion.ofCompletion (UniformSpace.Completion.map
        (WithVal.congr (w.valuation E) ((mapPl j w).valuation L) j) y.toCompletion) : (mapPl j w).adicCompletion L)) :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L (mapPl j w)).comp
      (UniformSpace.Completion.continuous_map.comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion E w))
  exact h.congr fun y => rfl
end Formalism.L2.SG.Pf.AlTie
