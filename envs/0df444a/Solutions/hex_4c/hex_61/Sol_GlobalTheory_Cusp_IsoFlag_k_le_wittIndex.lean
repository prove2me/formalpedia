-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.k_le_wittIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:39:47.535609+00:00
-- url     : https://prove2.me/submissions/64557356-c851-4aa5-8b10-492e10c13890

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_f0.hex_0a.Thm_GlobalTheory_Cusp_finrank_le_wittIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E)
variable {V}
namespace GlobalTheory.Cusp
namespace IsoFlag
theorem _root_.solution (𝔉 : IsoFlag V) : 𝔉.k ≤ wittIndex V := by
  have h : StrictMono fun i => Module.finrank E (𝔉.X i) := fun i j h => Submodule.finrank_lt_finrank_of_lt (𝔉.strictMono h)
  have : ∀ i : Fin (𝔉.k + 1), i.val ≤ Module.finrank E (𝔉.X i) := fun i =>
    Fin.induction (Nat.zero_le _) (fun i ih => Nat.succ_le_of_lt (ih.trans_lt (h i.castSucc_lt_succ))) i
  exact (this (Fin.last _)).trans (finrank_le_wittIndex 𝔉.iso)
end IsoFlag
end GlobalTheory.Cusp
