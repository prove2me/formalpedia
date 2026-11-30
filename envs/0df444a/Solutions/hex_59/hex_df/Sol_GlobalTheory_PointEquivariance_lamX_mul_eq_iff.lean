-- Prove2me | solution 1 for GlobalTheory.PointEquivariance.lamX_mul_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:57:21.453506+00:00
-- url     : https://prove2.me/submissions/4efd170d-36d9-4bde-aee5-3c9bb4a8d474

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Theorems.hex_ee.hex_a4.Thm_GlobalTheory_PointEquivariance_lamX_eq
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointEquivariance
variable (I : AutInst) (x a : I.GA) (γ : GL (Fin I.n) I.E)
namespace GlobalTheory.PointEquivariance
theorem _root_.solution (k : I.GA) : k.2 ∈ I.Kset ↔ lamX I (x * k) = lamX I x := by
  have hL : I.Lf = Formalism.UG.latS (F := I.F) (Af I.F) (IntAf I.F I.E) I.L := by
    rw [AutInst.Lf, lamAf, Formalism.UG.latS, Set.image_eq_range]
    rfl
  have hmem : ∀ (G : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) (y : Fin I.n → I.E),
      y ∈ Formalism.UG.CS.globLat (F := I.F) G I.L ↔
        ((G⁻¹ : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) :
          Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ
            (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (y i)) ∈ I.Lf := by
    intro G y
    rw [hL]
    rfl
  have hK : k.2 ∈ I.Kset ↔ ∀ v, v ∈ I.Lf ↔
      ((k.2 : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) :
        Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ v ∈ I.Lf := Iff.rfl
  have hxk : ((x * k).2 : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) =
      (x.2 : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *
        (k.2 : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) := rfl
  rw [hK, lamX_eq, lamX_eq, hxk]
  generalize (x.2 : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) = g
  generalize (k.2 : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) = u
  constructor
  · intro hk
    ext y
    rw [hmem, hmem, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec, hk,
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · intro he v
    have hrec := Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds I.F I.E (Fin I.n) I.L
      (Module.Finite.iff_fg.2 I.L_fg) I.L_span
    have h1 := hrec (g * u) ((g : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ
      ((u : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ v))
    have h2 := hrec g ((g : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ
      ((u : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ v))
    rw [he] at h1
    have h3 := h1.symm.trans h2
    have e1 : (((g * u)⁻¹ : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) :
        Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ
          ((g : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ
            ((u : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ v)) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_assoc,
        inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    have e2 : ((g⁻¹ : GL (Fin I.n) (TensorProduct I.F I.E (Af I.F))) :
        Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ
          ((g : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ
            ((u : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ v)) =
          (u : Matrix (Fin I.n) (Fin I.n) (TensorProduct I.F I.E (Af I.F))) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [e1, e2] at h3
    rw [hL]
    exact h3
end GlobalTheory.PointEquivariance
