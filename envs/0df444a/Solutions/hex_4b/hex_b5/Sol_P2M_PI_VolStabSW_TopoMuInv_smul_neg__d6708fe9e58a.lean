-- Prove2me | solution 1 for P2M_PI_VolStabSW_TopoMuInv_smul_neg__d6708fe9e58a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:48:38.203624+00:00
-- url     : https://prove2.me/submissions/40118470-eb13-4421-8724-411188110e17

import Mathlib
import Definitions.hex_b8.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoFibInv
import Definitions.hex_db.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoMuInv
import Theorems.hex_f1.hex_fd.Thm_PI_VolStabSW_TopoMuInv_smul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.TopoMuInv
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [SecondCountableTopology R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace PI.VolStabSW.TopoMuInv
theorem _root_.solution (h : HA R σ J) {n : ℕ} (X : Fin n → Fin M → R ⊗[F] E) :
    h • (-X) = -(h • X) := by

  funext x
  simp only [smul_apply, Pi.neg_apply, Matrix.mulVec_neg]
end PI.VolStabSW.TopoMuInv
