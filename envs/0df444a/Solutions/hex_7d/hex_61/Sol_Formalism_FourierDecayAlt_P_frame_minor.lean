-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.frame_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:16:31.952457+00:00
-- url     : https://prove2.me/submissions/bb0a7c42-7f70-424b-9ff7-071953ff3c87

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_10.hex_6c.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_rep_tm
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_c2.hex_e1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_prod
import Theorems.hex_79.hex_f0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_sum
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CapelliCoordinates
section Parts
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Parts
section Sup
variable {k r : ℕ} {i : Fin (r + 1)}
end Sup
section Lin
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Lin
end CapelliCoordinates
namespace CapelliCoordinates
section Cap
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Cap
end CapelliCoordinates
namespace CapelliCoordinates
section Frame
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
private theorem congrHermitianCurvature {i : Fin (r + 1)} {X : Module.End ℂ (SV k r i D E)}
    {T S : (Mx k r → E) → Mx k r → E} (h : OperatorRepresentations.Rep X T) (e : ∀ f x, T f x = S f x) : OperatorRepresentations.Rep X S := by
  have : S = T := funext fun f => funext fun x => (e f x).symm
  subst this
  exact h
end Frame
end CapelliCoordinates
private theorem intCast_mul' {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {i : Fin (r + 1)} {D : Set (Mx k r)} {X : Module.End ℂ (SV k r i D E)}
    {T : (Mx k r → E) → Mx k r → E} (z : ℤ) (h : OperatorRepresentations.Rep X T) :
    OperatorRepresentations.Rep ((z : Module.End ℂ (SV k r i D E)) * X) (fun f x => (z : ℂ) • T f x) :=
  ⟨h.1.smul _, fun φ g hg => by
    simp [Module.End.mul_apply, Module.End.intCast_apply, h.2 φ g hg, Int.cast_smul_eq_zsmul]⟩
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.FrameMinor := by
  intro E _ _ k r m D hD Bs hB P Q ι hι hP hQ w φ g hg
  have hrep : OperatorRepresentations.Rep (qminor (Econj (EV k r (Fin.last r) D E) P Q) ι ι w) (capR (E := E) k r Bs w) := by
    unfold qminor
    refine CapelliCoordinates.congrHermitianCurvature (OperatorRepresentations.rep_sum _ _ _ fun σ _ => intCast_mul' _
      (OperatorRepresentations.rep_prod m _ _ fun l => CapelliCoordinates.rep_tm hD Bs hB P Q ι hι hP hQ _ (σ l) l)) ?_
    intro f x
    simp [capR, qmF, Finset.sum_apply]
  exact hrep.2 φ g hg
end Formalism.FourierDecayAlt.P
