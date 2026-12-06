-- Prove2me | solution 1 for GlobalTheory.LocalApprox.cutAt_mem_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:35.72715+00:00
-- url     : https://prove2.me/submissions/b06c1073-baca-45da-aad4-2c843c31d363

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_33.hex_67.Thm_GlobalTheory_LocalApprox_indA_mem
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_LocalApprox_piece_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
namespace GlobalTheory.LocalApprox
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) {g : GA D V} (hg : finE V g ∈ St β)
    (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) : finE V (cutAt V g s) ∈ St β := by
  obtain ⟨y, hy⟩ := hg
  have hm : ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE D s) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
    have h1 : ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE D s) =
        algebraMap (𝓞 D.host.E) D.host.E 1 ⊗ₜ[D.host.F] indA D.host.F s := by
      rw [map_one]
      unfold idemE
      show (Algebra.TensorProduct.comm D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.host.E)
        ((Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E))
          ((pairA D.host.F 0 (indA D.host.F s)) ⊗ₜ[D.host.F] (1 : D.host.E))) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul]
      rfl
    rw [h1]
    exact Formalism.UG.P.levelaf_tmul_mem (E := D.host.E) 1 (indA_mem D.host.F s)
  have hy' : β * Formalism.UG.bc (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype y * β⁻¹ =
      Formalism.UG.bc ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) g.1 := hy
  obtain ⟨y', hy''⟩ := piece_conj (Formalism.L2.Herm.intAf D.host.F D.host.E)
    ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE_mul_self s) hm β g.1 y hy'
  exact ⟨y', hy''⟩
end GlobalTheory.LocalApprox
