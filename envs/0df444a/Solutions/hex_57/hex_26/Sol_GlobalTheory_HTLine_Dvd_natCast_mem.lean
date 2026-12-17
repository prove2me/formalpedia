-- Prove2me | solution 1 for GlobalTheory.HTLine.Dvd.natCast_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:02:55.664263+00:00
-- url     : https://prove2.me/submissions/d09ea735-639d-4899-a5fe-a300300d33fe

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_25.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvdStatement
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointOfIntegralPointStatement
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Dvd
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
namespace GlobalTheory.HTLine.Dvd
theorem _root_.solution {D : Type} [CommRing D] [IsDomain D] [CharZero D] (σ : D →+* R) (hσ : σ.Flat) {n : ℕ} (hn : n ≠ 0) :
    (n : R) ∈ nonZeroDivisors R := by
  letI := σ.toAlgebra
  have : Module.Flat D R := hσ
  have hr : (n : D) ∈ nonZeroDivisors D := mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hn)
  have reg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) hr
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => reg ?_
  change (n : D) • x = (n : D) • 0
  rw [Algebra.smul_def, smul_zero]
  have e : algebraMap D R (n : D) = (n : R) := map_natCast _ n
  rw [e, mul_comm, hx]
end GlobalTheory.HTLine.Dvd
