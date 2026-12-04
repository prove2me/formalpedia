-- Prove2me | solution 1 for GlobalTheory.LocalApprox.cutAt_mem_GfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:32.663597+00:00
-- url     : https://prove2.me/submissions/62f91931-a7c2-4793-ac4b-393517c540f3

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_57.hex_1d.Thm_GlobalTheory_LocalApprox_mix_map
import Theorems.hex_3a.hex_ac.Thm_GlobalTheory_LocalApprox_mt_cutAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
section Generic
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
end Generic
variable {D : D7}
private theorem infComponent_idemE_eq_zero (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    infPart D (idemE D s) = 0 := by
  unfold idemE
  show (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E))
    ((pairA D.host.F 0 (indA D.host.F s)) ⊗ₜ[D.host.F] (1 : D.host.E)) = 0
  rw [Algebra.TensorProduct.map_tmul]
  show (0 : Ainf D.host.F) ⊗ₜ[D.host.F] _ = 0
  exact TensorProduct.zero_tmul _ _
end GlobalTheory.LocalApprox
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
namespace GlobalTheory.LocalApprox
theorem _root_.solution (V : HSp D) (g : GA D V) (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    cutAt V g s ∈ GfC V := by
  show infHom V (cutAt V g s) = 1
  apply Units.ext
  show (Formalism.L2.Theta.mt V (cutAt V g s)).map (infPart D) = 1
  rw [mt_cutAt, mix_map, infComponent_idemE_eq_zero, zero_smul, zero_add, sub_zero, one_smul]
end GlobalTheory.LocalApprox
