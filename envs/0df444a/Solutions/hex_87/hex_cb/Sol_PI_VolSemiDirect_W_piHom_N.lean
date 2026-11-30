-- Prove2me | solution 1 for PI.VolSemiDirect.W.piHom_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:25:38.956476+00:00
-- url     : https://prove2.me/submissions/60ddb54b-643d-4374-9f2a-c24e8940cc49

import Mathlib
import Definitions.hex_10.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjHA
import Definitions.hex_de.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SemiDefs
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Theorems.hex_79.hex_17.Thm_PI_VolSemiDirect_W_piHom_coe
import Theorems.hex_53.hex_dd.Thm_PI_VolSemiDirect_W_spanR_eq
import Theorems.hex_7c.hex_42.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_of_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
  (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T)
include hσσ hJ hP
namespace PI.VolSemiDirect.W
theorem _root_.solution (s : S0 R σ J P) (hs : (s : HA R σ J) ∈ FrameUnipotentSubgroup R σ J P) : piHom hσσ hJ hP s = 1 := by
  apply Subtype.ext
  rw [piHom_coe]
  apply HA_ext
  show piMat (P := P) (T := T) (s : HA R σ J) = 1
  have hN := (Subgroup.mem_inf.1 hs).1
  have e : (datR R σ J P T).Pi (lin R σ J s) = LinearMap.id := LinearMap.ext fun v =>
    PG.Dat.Pi_of_N (datR_hyp hσσ hJ hP) (fun w hw => by
      have := hN.2 w hw
      rwa [spanR_eq hσσ hJ hP] at this) v
  rw [piMat, e, LinearMap.toMatrix'_id]
end PI.VolSemiDirect.W
