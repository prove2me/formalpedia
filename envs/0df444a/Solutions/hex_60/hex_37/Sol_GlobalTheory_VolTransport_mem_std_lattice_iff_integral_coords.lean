-- Prove2me | solution 1 for GlobalTheory.VolTransport.mem_std_lattice_iff_integral_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:53:28.935975+00:00
-- url     : https://prove2.me/submissions/7863c1a0-651b-461e-93ef-f02fc494c900

import Mathlib
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VolTransport
open Formalism.UG
namespace GlobalTheory.VolTransport
theorem _root_.solution (D : D7) (V V' : HSp D) (e : V.V →ₗ[D.host.E] V'.V)
    (hL : ∀ x, x ∈ V.L0 → e x ∈ V'.L0) (x : Fin V.rank → D.host.E) (hx : x ∈ L0c D V) :
    LinearMap.toMatrix V.frame V'.frame e *ᵥ x ∈ L0c D V' := by
  have h1 := hL _ hx
  have h2 := LinearMap.toMatrix_mulVec_repr V.frame V'.frame e (∑ i, x i • V.frame i)
  rw [Module.Basis.repr_sum_self] at h2
  show ∑ i, (LinearMap.toMatrix V.frame V'.frame e *ᵥ x) i • V'.frame i ∈ V'.L0
  rw [h2, Module.Basis.sum_repr]
  exact h1
end GlobalTheory.VolTransport
