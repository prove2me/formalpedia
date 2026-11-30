-- Prove2me | solution 1 for PI.VolStabSW.intA_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:31:11.267733+00:00
-- url     : https://prove2.me/submissions/c7663f64-fc73-4965-99d8-dd3ceb06d13f

import Mathlib
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH
import Theorems.hex_70.hex_b9.Thm_PI_VolStabSW_intA_sum
import Theorems.hex_f7.hex_ad.Thm_PI_VolStabSW_intA_smul
import Theorems.hex_f3.hex_22.Thm_PI_VolStabSW_intA_incl
import Theorems.hex_5b.hex_2f.Thm_PI_VolStabSW_incl_eq_tmul
import Theorems.hex_ba.hex_2d.Thm_PI_VolStabSW_sigR_incl
import Theorems.hex_bc.hex_0f.Thm_PI_VolStabSW_sigR_smul
import Theorems.hex_1d.hex_d3.Thm_PI_VolStabSW_PositiveNearLattice_eq_sum_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {b v}
namespace PI.VolStabSW
theorem _root_.solution (σ : E →ₐ[F] E)
    (hg : ∀ k m, algebraMap F (Fv F v) (b.repr (σ (b k)) m) ∈ v.adicCompletionIntegers F)
    {z : Fv F v ⊗[F] E} (hz : intA b v z) : intA b v (sigR (Fv F v) σ z) := by
  rw [PositiveNearLattice.eq_sum_crd b (Fv F v) z, map_sum]
  refine intA_sum _ _ fun i _ => ?_
  rw [sigR_smul, ← incl_eq_tmul, sigR_incl]
  exact intA_smul (hz i) (intA_incl _ (hg i))
end PI.VolStabSW
