-- Prove2me | solution 1 for P2M_GlobalTheory_RegSch_Inhab_i__mem_c2b7307b2af2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:19.014838+00:00
-- url     : https://prove2.me/submissions/3200a43c-f71b-46a4-94b0-da90cf01b2e8

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_f9.hex_c5.Thm_GlobalTheory_RegSch_Inhab_mem_sumLattice
import Theorems.hex_cc.hex_69.Thm_GlobalTheory_RegSch_Inhab_eq_one_of_rat
import Theorems.hex_09.hex_d9.Thm_GlobalTheory_RegSch_Inhab_eq_zero_of_rat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}
namespace GlobalTheory.RegSch.Inhab
theorem _root_.solution {a : Fin T'.rank → D.host.E} (ha : a ∈ L') : d.i₀ *ᵥ a ∈ sumLattice d L' := by
  rw [mem_sumLattice, eq_one_of_rat d.p0_j0, eq_zero_of_rat d.pX_j0, eq_zero_of_rat d.pY_j0]
  exact ⟨zero_mem _, ha, zero_mem _⟩
end GlobalTheory.RegSch.Inhab
