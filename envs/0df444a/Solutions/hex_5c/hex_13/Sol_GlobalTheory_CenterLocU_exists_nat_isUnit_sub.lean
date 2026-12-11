-- Prove2me | solution 1 for GlobalTheory.CenterLocU.exists_nat_isUnit_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T21:00:30.655776+00:00
-- url     : https://prove2.me/submissions/2c9d580b-b24b-4d36-bcc2-7e818359b48a

import Mathlib
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_6f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterLocalUnitaryGroupFinitePlaceScalar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.CenterLocU
open Matrix Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CenterLocU
theorem _root_.solution (K : Type) [Field K] [CharZero K] [Algebra K A] [FiniteDimensional K A]
    (B : Matrix n n A) : ∃ m : ℕ, m ≠ 0 ∧ IsUnit ((m : A) • (1 : Matrix n n A) - B) := by
  let L : Module.End K (n → A) := (Matrix.mulVecLin B).restrictScalars K
  have hfin : {m : ℕ | L.HasEigenvalue (m : K)}.Finite :=
    (Module.End.finite_hasEigenvalue L).preimage Nat.cast_injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, by omega, ?_⟩
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  let T : Module.End K (n → A) :=
    (Matrix.mulVecLin (((N + 1 : ℕ) : A) • (1 : Matrix n n A) - B)).restrictScalars K
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hT : (((N + 1 : ℕ) : A) • (1 : Matrix n n A) - B) *ᵥ x = 0 := hx
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hT
    have hev : L.HasEigenvalue ((N + 1 : ℕ) : K) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hx0⟩
      rw [Module.End.mem_eigenspace_iff]
      show B *ᵥ x = ((N + 1 : ℕ) : K) • x
      rw [← hT, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    have := hN hev
    omega
  exact LinearMap.injective_iff_surjective.1 hinj
end GlobalTheory.CenterLocU
