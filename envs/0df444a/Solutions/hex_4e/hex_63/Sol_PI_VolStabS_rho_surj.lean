-- Prove2me | solution 1 for PI.VolStabS.rho_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:40:54.960166+00:00
-- url     : https://prove2.me/submissions/89de7b5e-779c-4548-8a35-45a3b33d44eb

import Mathlib
import Definitions.hex_a5.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
import Definitions.hex_00.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntL
import Theorems.hex_66.hex_53.Thm_PI_VolStabS_rho_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_61.hex_ff.Thm_PI_VolStabS_red_surj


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
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {σ : E →ₐ[F] E} (A : AntiB F E σ)
variable (hD : algebraMap F (Fv F v) A.D0 ∈ v.adicCompletionIntegers F)
variable {K : Type} [CommRing K] [Algebra (𝓞 F ⧸ v.asIdeal) K] (r : K)
  (hr : r * r = algebraMap _ K (red v (algebraMap F (Fv F v) A.D0)))
variable (hbij : Function.Bijective
  (fun p : (𝓞 F ⧸ v.asIdeal) × (𝓞 F ⧸ v.asIdeal) => algebraMap _ K p.1 + algebraMap _ K p.2 * r))
include hbij
namespace PI.VolStabS
theorem _root_.solution (w : K) : ∃ z : lamC v A hD, rho v A hD r hr z = w := by
  obtain ⟨⟨a, b⟩, hab⟩ := hbij.2 w
  obtain ⟨x, hx, rfl⟩ := red_surj v a
  obtain ⟨y, hy, rfl⟩ := red_surj v b
  refine ⟨⟨Pt v A x y, (mem_lamC v A hD _).2 ⟨by rw [Xc_Pt]; exact hx, by rw [Yc_Pt]; exact hy⟩⟩, ?_⟩
  rw [rho_apply]
  show algebraMap _ K (red v (Xc v A (Pt v A x y))) + algebraMap _ K (red v (Yc v A (Pt v A x y))) * r = w
  rw [Xc_Pt, Yc_Pt]
  exact hab
end PI.VolStabS
