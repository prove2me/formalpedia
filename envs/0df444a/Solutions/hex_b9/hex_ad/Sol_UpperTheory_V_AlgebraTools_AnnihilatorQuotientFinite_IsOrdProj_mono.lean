-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.IsOrdProj.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:54.552416+00:00
-- url     : https://prove2.me/submissions/6f288adb-b423-44e9-a96e-af6d64cae2b2

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
namespace IsOrdProj
theorem _root_.solution {I J : Ideal R} (hIJ : I ≤ J) {U e : Module.End R M} (h : IsOrdProj I U e) :
    IsOrdProj J U e :=
  ⟨h.idem, h.comm, h.bij, fun k => (h.nil k).imp fun _ hn x =>
    Submodule.smul_mono (Ideal.pow_right_mono hIJ k) le_rfl (hn x)⟩
end IsOrdProj
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
