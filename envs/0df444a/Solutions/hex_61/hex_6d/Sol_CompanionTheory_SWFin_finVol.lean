-- Prove2me | solution 1 for CompanionTheory.SWFin.finVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:23:38.511777+00:00
-- url     : https://prove2.me/submissions/defffce8-67ae-429e-ac3d-8cd182f8649d

import Definitions.hex_bd.hex_04.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_AdelicCovolumeFinite
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
import Definitions.hex_12.hex_51.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_SiegelWeilOfFormula
import Theorems.hex_ea.hex_39.Thm_CompanionTheory_SWFin_adelicCovolumeFinite
import Theorems.hex_b8.hex_d3.Thm_CompanionTheory_SWFin_finVol_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open HeckeCharacterZeroLocus.SiegelWeilU
namespace CompanionTheory.SWFin
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) : FinVol F E σ M J :=
  finVol_of (fun _ _ _ _ _ _ _ _ _ _ _ h => adelicCovolumeFinite h _) F E σ hσ M J hJ
end CompanionTheory.SWFin
