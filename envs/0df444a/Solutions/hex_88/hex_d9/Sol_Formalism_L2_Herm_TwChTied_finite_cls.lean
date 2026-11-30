-- Prove2me | solution 1 for Formalism.L2.Herm.TwChTied.finite_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:36:08.432838+00:00
-- url     : https://prove2.me/submissions/4003ae93-b7c5-466d-9169-d0079c4641e9

import Definitions.hex_ad.hex_93.Def_Formalism_LocalToGlobal_HermitianColumns_StepLevelQ
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] TwChTied.ChFin TwChTied.YbFin TwChTied.YbAct
namespace Formalism.L2.Herm
namespace TwChTied
theorem _root_.solution {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop} (T : TwChTied D inQ)
    (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (β : T.Ch u μ i) :
    Finite (ClassSet (UFin D.sp.cm (D.sp.X i)) ((T.lev u μ i h1 hm β).U.subgroupOf (UAf D.sp.cm (D.sp.X i)))) :=
  Finite.of_surjective _ (T.cls u μ hμ i h1 hm β).y_bij.2
end TwChTied
end Formalism.L2.Herm
