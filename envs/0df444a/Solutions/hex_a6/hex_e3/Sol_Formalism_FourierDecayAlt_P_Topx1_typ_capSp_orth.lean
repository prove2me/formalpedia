-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.typ_capSp_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:58:20.141639+00:00
-- url     : https://prove2.me/submissions/21a60990-7581-4dfe-a1cc-5c3c24902f23

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_49.hex_5d.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_proj_comm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_92.hex_b5.Thm_Formalism_FourierDecayAlt_P_capelli_stabilizer
import Theorems.hex_c2.hex_a2.Thm_Formalism_FourierDecayAlt_Qr_mem_CapSp
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Module.End ℂ W) (hE : GlRel E)
    (hadj : ∀ a b (v v' : W), inner ℂ (E a b v) v' = inner ℂ v (E b a v')) (m m' : Fin n → ℂ)
    (hne : ∃ w, Qr.cpol m w ≠ Qr.cpol m' w) {v : W} (hv : v ∈ Qr.CapSp E m) : v ∈ (Qr.CapSp E m')ᗮ := by
  set K := Qr.CapSp E m' with hK
  have hst := (capelli_stabilizer W n E m' hE).1
  have hcomm : ∀ a b, (K.starProjection : W →L[ℂ] W).toLinearMap * E a b = E a b * (K.starProjection).toLinearMap := by
    intro a b
    ext x
    exact typ_proj_comm E K hst hadj a b x
  have h1 : K.starProjection v ∈ Qr.CapSp E m := (capelli_stabilizer W n E m hE).2 _ hcomm v hv
  have h2 : K.starProjection v ∈ K := K.starProjection_apply_mem v
  obtain ⟨w, hw⟩ := hne
  have e1 := (Qr.mem_CapSp.1 h1) w
  have e2 := (Qr.mem_CapSp.1 h2) w
  have h0 : (Qr.cpol m w - Qr.cpol m' w) • K.starProjection v = 0 := by
    rw [sub_smul, ← e1, ← e2, sub_self]
  have hz : K.starProjection v = 0 := (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hw)
  have := Submodule.sub_starProjection_mem_orthogonal (K := K) v
  rwa [hz, sub_zero] at this
end Formalism.FourierDecayAlt.P.Topx1
