-- Prove2me | solution 1 for GlobalTheory.AdTh.IsONFr.mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:31:17.622417+00:00
-- url     : https://prove2.me/submissions/21182f98-8289-4eca-b4ab-2cd41e323d92

import Mathlib
import Definitions.hex_15.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqOfReal
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_9f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThAHeisEntireLinearInjective
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Theorems.hex_ea.hex_22.Thm_PIW_FdPA_orthonormal_domain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh
namespace GlobalTheory.AdTh
namespace IsONFr
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {x : Frame X.Ψ r}
    (hx : IsONFr X x) : x ∈ X.dom :=
  PIW.FdPA.orthonormal_domain r X x hx
end IsONFr
end GlobalTheory.AdTh
