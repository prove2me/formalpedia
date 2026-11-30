-- Prove2me | solution 1 for GlobalTheory.VolTransport.conjA_finMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:01:27.680053+00:00
-- url     : https://prove2.me/submissions/095625b8-fb2f-4e6a-bb1b-97c889c2806e

import Mathlib
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_VolTransport_conjA_mat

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M N : ℕ} {J : Matrix (Fin M) (Fin M) E} {J' : Matrix (Fin N) (Fin N) E}
  {T : Matrix (Fin N) (Fin M) E} {T' : Matrix (Fin M) (Fin N) E}
omit [NumberField E]
namespace GlobalTheory.VolTransport
theorem _root_.solution (h : IsoPair (σ : E →+* E) J J' T T') (g : HA (AF F) σ J) :
    finMat σ J' (conjA h g) =
      T.map (inclR (F := F) (Af F)) * finMat σ J g * T'.map (inclR (F := F) (Af F)) := by
  unfold finMat
  rw [conjA_mat]
  have := fun {a b c : ℕ} (X : Matrix (Fin a) (Fin b) (AF F ⊗[F] E)) (Y : Matrix (Fin b) (Fin c) (AF F ⊗[F] E)) =>
    Matrix.map_mul (L := X) (M := Y)
      (f := (Algebra.TensorProduct.map (sndA F) (AlgHom.id F E)).toRingHom)
  refine (this _ _).trans ?_
  rw [this]
  rfl
end GlobalTheory.VolTransport
