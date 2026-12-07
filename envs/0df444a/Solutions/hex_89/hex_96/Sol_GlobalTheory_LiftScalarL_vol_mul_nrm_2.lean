-- Prove2me | solution 2 for GlobalTheory.LiftScalarL.vol_mul_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:15:30.215235+00:00
-- url     : https://prove2.me/submissions/e9d7462e-8e13-4b79-89b3-9a06d94a0a6c

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyDefiniteMass
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockNormMinorProductDeltaAtEmbeddingPosStatement
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Theorems.hex_09.hex_89.Thm_GlobalTheory_LiftScalarL_dOff_mul
import Theorems.hex_69.hex_d6.Thm_GlobalTheory_AdelicScalar_dLoc_bound
import Theorems.hex_86.hex_43.Thm_GlobalTheory_AdelicScalar_dOff_bound
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_AdelicScalar_isOpen_level
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_30.hex_a1.Thm_GlobalTheory_VolIndex_vol_eq_index_mul_mass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.LiftScalarL
theorem _root_.solution {i : Fin D.R.m} (hp : (Vc D i).IsPosDef) {t P m} {ν : Measure (GA D (Vc D i))} {𝓕 : Set (GA D (Vc D i))}
    (hν : IsMeasDef (Vc D i) (levV R i t P m) ν 𝓕) (hle : levV R i t P m ≤ GlobalTheory.Mass.Levels.latLev (Vc D i)) {n : ℝ}
    (hn : (((levV R i t P m).relIndex (GlobalTheory.Mass.Levels.latLev (Vc D i)) : ℕ) : ℝ) * n = ∏ v ∈ finS R t, (dLoc D v)⁻¹) :
    (ν 𝓕).toReal * n / dOff D (finS R t) =
      GlobalTheory.Mass.unitaryMass D.sp.cm.sig (Vc D i).gram (GlobalTheory.Mass.Levels.latStab (Vc D i)) / dOff D ∅ := by
  have h1 := (dLoc_bound (D := D) (finS R t)).1
  have h2 := (dOff_bound (D := D) (finS R t)).1
  rw [Finset.prod_inv_distrib] at hn
  have h0 : (levV R i t P m).relIndex (GlobalTheory.Mass.Levels.latLev (Vc D i)) ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hn
    exact (inv_pos.2 h1).ne hn
  rw [GlobalTheory.VolIndex.vol_eq_index_mul_mass D _ _ ν 𝓕 (D.sp.V_sig _) hp hle h0 (isOpen_level _ _ _) hν, ← dOff_mul (finS R t),
    mul_right_comm, hn]
  field_simp
end GlobalTheory.LiftScalarL
