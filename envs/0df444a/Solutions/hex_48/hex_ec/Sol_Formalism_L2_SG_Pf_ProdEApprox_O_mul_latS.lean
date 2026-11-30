-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.O_mul_latS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:23:18.329317+00:00
-- url     : https://prove2.me/submissions/293c2fb8-6bd0-4606-a74a-c29fc46e5074

import Mathlib
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
import Definitions.hex_70.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxGen
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
open Formalism.MainNotions.S.Loc PI.StrongApproxE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (L : LocAt F E sig p)
variable {L}
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution {c : L.Fp} {x y : L.Ep} (hy : y ∈ L.O) (hx : x ∈ latS L c) : y * x ∈ latS L c := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨y * a, L.O.mul_mem hy ha, by ring⟩
end Formalism.L2.SG.Pf.ProdEApprox
