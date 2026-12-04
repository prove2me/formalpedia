-- Prove2me | solution 1 for GlobalTheory.Pst.tInv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:13:08.468277+00:00
-- url     : https://prove2.me/submissions/698dbfd2-8f38-4df1-9a73-abb71ba67385

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Theorems.hex_21.hex_be.Thm_GlobalTheory_Pst_isUnit_tB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (K : FinExt l)
namespace GlobalTheory.Pst
theorem _root_.solution : tInv P * P.tB = 1 := (isUnit_tB P).val_inv_mul
end GlobalTheory.Pst
