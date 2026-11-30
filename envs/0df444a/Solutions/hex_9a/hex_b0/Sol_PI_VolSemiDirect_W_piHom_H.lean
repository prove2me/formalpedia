-- Prove2me | solution 1 for PI.VolSemiDirect.W.piHom_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:04:11.381739+00:00
-- url     : https://prove2.me/submissions/e5f9baac-3253-4359-a7bc-3665bb4ea664

import Mathlib
import Definitions.hex_10.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjHA
import Definitions.hex_de.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SemiDefs
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Theorems.hex_29.hex_48.Thm_P2M_PI_VolSemiDirect_W_lin_eq_toLin__ec361944f34d
import Theorems.hex_55.hex_61.Thm_PI_VolSemiDirect_W_fix_f_of_H
import Theorems.hex_79.hex_17.Thm_PI_VolSemiDirect_W_piHom_coe
import Theorems.hex_8a.hex_94.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_of_fix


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
theorem _root_.solution (s : S0 R σ J P) (hs : (s : HA R σ J) ∈ Hsub R σ J P) :
    ((piHom hσσ hJ hP s : Hsub R σ J P) : HA R σ J) = s := by
  rw [piHom_coe]
  apply HA_ext
  show piMat (P := P) (T := T) (s : HA R σ J) = _
  have e : (datR R σ J P T).Pi (lin R σ J s) = lin R σ J s := LinearMap.ext fun v =>
    PG.Dat.Pi_of_fix (datR_hyp hσσ hJ hP) (stabilizer_fixes_frame_and_normal s.2) (fix_f_of_H hσσ hJ hP hs)
      (uni_lin _) v
  rw [piMat, e, lin_eq_toLin']
end PI.VolSemiDirect.W
