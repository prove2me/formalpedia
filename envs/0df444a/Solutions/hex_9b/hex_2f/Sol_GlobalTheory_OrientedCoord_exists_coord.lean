-- Prove2me | solution 1 for GlobalTheory.OrientedCoord.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:11:59.367983+00:00
-- url     : https://prove2.me/submissions/3a308fbd-73f0-4835-a3a0-a2d0231f2a13

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_1a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumEqTraceOriented
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoordSymm
import Theorems.hex_f7.hex_f2.Thm_GlobalTheory_OrientedCoord_coord_apply
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_OrientedCoord_continuous_coord
import Theorems.hex_58.hex_6d.Thm_GlobalTheory_OrientedCoord_continuous_coord_symm
import Theorems.hex_a8.hex_12.Thm_GlobalTheory_OrientedCoord_coord_ratW
import Theorems.hex_85.hex_b2.Thm_GlobalTheory_OrientedCoord_coord_symm_ratW
import Theorems.hex_df.hex_f4.Thm_GlobalTheory_OrientedCoord_heisO_coord
import Theorems.hex_43.hex_6f.Thm_GlobalTheory_OrientedCoord_isThetaFunO_coord
import Theorems.hex_b9.hex_d3.Thm_GlobalTheory_OrientedCoord_coord_mem_latVWS
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.Mem.Th GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrientedCoord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.OrientedCoord
theorem _root_.solution : ∀ (D : D7) (S T : HSp D), S.rank ≤ T.rank → ∃ e : WO S T ≃+ WA S T, Continuous e ∧ Continuous e.symm ∧ (∀ x, e x = toTWsmall S T x) ∧ (∀ x, e x ∈ ratL S T ↔ x ∈ ratL T S) ∧ (∀ (a : AE D) (x : WO S T), e (a • x) = a • e x) ∧ (∀ (ψ : AddChar (AF D.host.F) ℂ) (w : WO S T) (f : WA S T → ℂ), heisO ψ S T w (fun x => f (e x)) = fun x => Heisenberg₂ ψ S T (e w) f (e x)) ∧ (∀ (ψ : AddChar (AF D.host.F) ℂ) (f : WA S T → ℂ), IsThetaFunO ψ S T (fun x => f (e x)) ↔ IsThetaFun ψ S T f) ∧ ∀ (Z : Finset (HeightOneSpectrum (𝓞 D.host.F))) (u : WO S T), u ∈ latO S T (L0c D S) (L0c D T) (fun v => v ∉ Z) → e u ∈ latVWS S T Z := by
  intro D S T hr
  refine ⟨coord S T, continuous_coord S T, continuous_coord_symm S T, fun _ => rfl, fun x => ⟨?_, ?_⟩, fun a x => ?_,
    heisO_coord S T hr, isThetaFunO_coord S T hr, coord_mem_latVWS S T hr⟩
  · rintro ⟨γ, hγ⟩
    have hγ' : ratW S T γ = coord S T x := hγ
    refine ⟨γᵀ * S.gram, ?_⟩
    change ratW T S _ = x
    rw [← coord_symm_ratW, hγ', AddEquiv.symm_apply_apply]
  · rintro ⟨γ, rfl⟩
    exact ⟨(γ * S.gram⁻¹)ᵀ, (coord_ratW S T γ).symm⟩
  · rw [coord_apply, coord_apply, Matrix.smul_mul, Matrix.transpose_smul]
end GlobalTheory.OrientedCoord
