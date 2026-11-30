-- Prove2me | solution 1 for GlobalTheory.HerbDet.mem_preEig_of_proj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:10:16.096137+00:00
-- url     : https://prove2.me/submissions/22153331-a931-4ab6-851b-7a904c203ad0

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_c6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankAddValuationIntegerSubmoduleEqFinrankSpanStatement
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsLatticeFactsStatement
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValIntStatement
import Definitions.hex_f6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandDeterminantIdentityOfRelativeLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbDet
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
variable {S : Type} [Fintype S] [DecidableEq S] {a : S → Int0 v} {N : ℕ}
  {Fil : Submodule (RS a) (Fin N → RS a)} {τ : S}
namespace GlobalTheory.HerbDet
theorem _root_.solution
    (hE8 : (preEig a Fil τ).map (proj a Fil) = eigSub a τ ((Fin N → RS a) ⧸ Fil))
    (hE10 : Fil.restrictScalars (Int0 v) ≤ preEig a Fil τ) (z : Fin N → RS a)
    (hz : proj a Fil z ∈ eigSub a τ ((Fin N → RS a) ⧸ Fil)) : z ∈ preEig a Fil τ := by
  rw [← hE8] at hz
  obtain ⟨y, hy, hyz⟩ := hz
  have hzy : z - y ∈ Fil.restrictScalars (Int0 v) := by
    have h0 : proj a Fil (z - y) = 0 := by rw [map_sub, hyz, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).1 h0
  simpa using add_mem (hE10 hzy) hy
end GlobalTheory.HerbDet
