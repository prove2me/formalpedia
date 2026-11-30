-- Prove2me | solution 1 for GlobalTheory.St.G.Unimod.mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:33.216614+00:00
-- url     : https://prove2.me/submissions/c1580a6f-fe02-40b9-bb59-342faf5c06a6

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
variable {A : Type} [CommRing A] {n : ℕ} (c : A →+* A)
namespace GlobalTheory.St.G.Unimod
theorem _root_.solution {O : Subring A} {P : Matrix (Fin n) (Fin n) A} (hP : ∀ i j, P i j ∈ O)
    {x : Fin n → A} (hx : ∀ i, x i ∈ O) (i : Fin n) : (P *ᵥ x) i ∈ O := by
  rw [Matrix.mulVec, dotProduct]
  exact O.sum_mem fun j _ => mul_mem (hP i j) (hx j)
end GlobalTheory.St.G.Unimod
