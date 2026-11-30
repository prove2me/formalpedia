-- Prove2me | solution 1 for PI.VolStabS.intA_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:09.484914+00:00
-- url     : https://prove2.me/submissions/38762d96-8d7a-4943-899a-32602d275506

import Mathlib
import Definitions.hex_1f.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHL
import Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
import Definitions.hex_17.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHH
import Theorems.hex_f7.hex_de.Thm_PI_VolStabS_intA_sum
import Theorems.hex_ba.hex_9b.Thm_PI_VolStabS_intA_smul
import Theorems.hex_a2.hex_2f.Thm_PI_VolStabS_intA_incl
import Theorems.hex_97.hex_fe.Thm_PI_VolStabS_incl_eq_tmul
import Theorems.hex_53.hex_ef.Thm_PI_VolStabS_sigR_incl
import Theorems.hex_98.hex_3f.Thm_PI_VolStabS_sigR_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {b v}
namespace PI.VolStabS
theorem _root_.solution (σ : E →ₐ[F] E)
    (hg : ∀ k m, algebraMap F (Fv F v) (b.repr (σ (b k)) m) ∈ v.adicCompletionIntegers F)
    {z : Fv F v ⊗[F] E} (hz : intA b v z) : intA b v (sigR (Fv F v) σ z) := by

  rw [← (Algebra.TensorProduct.basis (Fv F v) b).sum_repr z, map_sum]
  refine intA_sum _ _ fun k _ => ?_
  rw [sigR_smul, Algebra.TensorProduct.basis_apply, ← incl_eq_tmul, sigR_incl]
  exact intA_smul (hz k) (intA_incl _ (hg k))
end PI.VolStabS
