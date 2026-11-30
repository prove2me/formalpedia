-- Prove2me | solution 1 for PI.OmLocU.hermOC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:18.931633+00:00
-- url     : https://prove2.me/submissions/deda5431-b9f3-4716-86d5-a4b32e2c357e

import Mathlib
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_c1.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementA
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Theorems.hex_b1.hex_cd.Thm_PI_OmLocU_isCompact_oEv
import Theorems.hex_60.hex_d4.Thm_PI_OmLocU_isOpen_oEv
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU
theorem _root_.solution (σ : E →ₐ[F] E) (a : ℕ) : HermOC σ v a := by
  have := PI.VolStabSW.locallyCompact_Fv F v
  set S : Set (Fin a → Fin a → Fv F v ⊗[F] E) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => OEv (E := E) v with hS
  have hSe : (hermOE σ v a : Set (HermR (Fv F v) σ a)) = Subtype.val ⁻¹' S := by
    ext z
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  have hc : Continuous (fun z : HermR (Fv F v) σ a => (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E))) :=
    continuous_subtype_val
  constructor
  · rw [hSe]
    exact IsOpen.preimage hc (isOpen_set_pi Set.finite_univ fun _ _ =>
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_oEv v)
  · rw [hSe]
    exact (PI.VolStabSW.isClosed_HermR (Fv F v) σ a).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_oEv v)
end PI.OmLocU
