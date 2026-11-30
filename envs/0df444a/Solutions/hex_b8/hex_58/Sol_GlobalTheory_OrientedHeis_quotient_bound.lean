-- Prove2me | solution 1 for GlobalTheory.OrientedHeis.quotient_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:44.63617+00:00
-- url     : https://prove2.me/submissions/e006b3d8-d149-43f5-a7b6-6d71fcb7bc07

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Theorems.hex_05.hex_69.Thm_GlobalTheory_OrientedHeis_taylor_bound
import Theorems.hex_d3.hex_8c.Thm_GlobalTheory_OrientedHeis_theta_bounded
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_61.hex_de.Thm_GlobalTheory_OrientedHeis_hasDerivAt_heisO
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_OrientedHeis_theta_dLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.FockCompare
open scoped TensorProduct ContDiff Topology Pointwise
open GlobalTheory GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.OrientedHeis
theorem _root_.solution (hθ : IsInfFam θ) (hψ : IsStdChar D ψ (-1)) {L : ℝ →+ WO S T} (hL : IsRealDir T S L)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ w,
      ‖((t : ℂ)⁻¹ • (heisO ψ S T (L t) f - f) - dLine ψ S T L f) w‖ ≤ C * t := by
  have h1 := theta_dLine hθ hψ hL hf
  obtain ⟨C, hC⟩ := theta_bounded hψ (theta_dLine hθ hψ hL h1)
  refine ⟨C, fun t ht w => ?_⟩
  have := taylor_bound (hasDerivAt_heisO hθ hψ hL hf w) (hasDerivAt_heisO hθ hψ hL h1 w) (C := C) (fun s => by
    unfold heisO
    rw [norm_mul, hψ.1.2.1, one_mul]
    exact hC _) ht
  rw [L.map_zero, heisO_zero, heisO_zero] at this
  exact this
end GlobalTheory.OrientedHeis
