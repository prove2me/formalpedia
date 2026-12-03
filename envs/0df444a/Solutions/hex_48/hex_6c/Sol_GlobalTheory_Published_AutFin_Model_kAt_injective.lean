-- Prove2me | solution 1 for GlobalTheory.Published.AutFin.Model.kAt_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:08.395317+00:00
-- url     : https://prove2.me/submissions/1972eff4-f37c-4cbd-b421-4c080d0db9ae

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_Published_AutFin_isAtTau_kAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.Published.AutFin.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
namespace GlobalTheory.Published.AutFin.Model
theorem _root_.solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) {e : Fin V.rank → Bool}
    {P : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm e * P = gramAt D V τ) :
    Function.Injective (kAt θ V τ e P) := by
  intro k l hkl
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hk := (isAtTau_kAt θ V hθ τ hP h k).2.1
  have hl := (isAtTau_kAt θ V hθ τ hP h l).2.1
  rw [hkl, hl] at hk
  have h2 : Formalism.REAL.toMK l = Formalism.REAL.toMK k := by
    have hPi : IsUnit P⁻¹ := isUnit_nonsing_inv_iff.2 hP
    exact hPi.mul_left_cancel (hP.mul_right_cancel hk)
  exact Subtype.ext (Subtype.ext (Units.ext h2.symm))
end GlobalTheory.Published.AutFin.Model
