-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcB.sh_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:37:17.965005+00:00
-- url     : https://prove2.me/submissions/832d05fc-d9e6-4b93-a4ab-5da788598aec

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Theorems.hex_3c.hex_67.Thm_GlobalTheory_CompanionTheory_PcB_sh_mul
import Theorems.hex_c5.hex_c8.Thm_GlobalTheory_CompanionTheory_PcB_sh_zero
import Theorems.hex_9b.hex_53.Thm_GlobalTheory_CompanionTheory_PcB_mem_GF
import Theorems.hex_d0.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_neg__ed70c0e3614a
import Theorems.hex_63.hex_b3.Thm_GlobalTheory_CompanionTheory_PcB_sh_mat_rat
import Theorems.hex_56.hex_86.Thm_GlobalTheory_CompanionTheory_FourierN_blk4_map_alt
import Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_halfTr
import Theorems.hex_ee.hex_bb.Thm_GlobalTheory_CompanionTheory_FourierN_exists_compact_cover
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective continuous_halfTr blk4_map_alt exists_compact_cover)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.PcB
theorem _root_.solution (M : Maps D hn) (X : Matrix (Fin ρ) (Fin p) D.host.E) : M.sh (rat X) ∈ GF D n := by
  have hinv : (M.sh (rat X))⁻¹ = M.sh (rat (-X)) := by
    rw [inv_eq_iff_mul_eq_one, sh_mul, rat_neg', add_neg_cancel, sh_zero]
  refine mem_GF _ _ (blk4 (bl hn 1 (-X) 0 1) 0 0 (bl hn 1 0 (-(-X)ᴴ) 1)) (sh_mat_rat M X) ?_
  rw [hinv]
  exact sh_mat_rat M (-X)
end GlobalTheory.CompanionTheory.PcB
