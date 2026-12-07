-- Prove2me | solution 1 for GlobalTheory.KapOrb.SelfDualPull.exists_basis_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:54:47.747424+00:00
-- url     : https://prove2.me/submissions/abeb3741-f556-43ca-9c91-9a00af438d13

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_5c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittBasis
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedQuadraticNormsTraceUniformizerFactsStatement
import Definitions.hex_16.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEqIntegralCoords
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntegralHermitianCompletion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_LatticeIntegralCoordinates_lattice_eq_integral_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb GlobalTheory.KapOrb.SelfDualPull
namespace GlobalTheory.KapOrb.SelfDualPull
theorem _root_.solution : ∀ (K : GlobalTheory.UnitLemma.UQ) (V : Type) [AddCommGroup V] [Module K.E V] [Module K.O V] [IsScalarTower K.O K.E V] [FiniteDimensional K.E V] (L : Submodule K.O V), L.FG → Submodule.span K.E (L : Set V) = ⊤ → ∃ b : Module.Basis (Fin (Module.finrank K.E V)) K.E V, ∀ y, y ∈ L ↔ ∀ i, b.repr y i ∈ (algebraMap K.O K.E).range := by
  first
  | exact @_root_.GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords
  | exact _root_.GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords
  | (apply _root_.GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords <;> assumption)
  | (intros; apply _root_.GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords <;> assumption)
  | (intros; apply @_root_.GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.LatticeIntegralCoordinates.lattice_eq_integral_coords ..)
end GlobalTheory.KapOrb.SelfDualPull
