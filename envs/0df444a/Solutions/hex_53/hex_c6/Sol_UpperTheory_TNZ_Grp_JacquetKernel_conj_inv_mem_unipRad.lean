-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.JacquetKernel.conj_inv_mem_unipRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:43:16.150844+00:00
-- url     : https://prove2.me/submissions/c91bfa05-99d6-4f57-bd58-18465c4a645b

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_94.hex_4d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetKernel
import Theorems.hex_50.hex_0e.Thm_UpperTheory_TNZ_Grp_JacquetKernel_zEl_pow
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_ff.hex_f8.Thm_GlobalTheory_DepthZeroJac_mem_unipRad_of
import Theorems.hex_32.hex_b5.Thm_GlobalTheory_DepthZeroJac_sub_one_of_mem_unipRad
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_72.hex_6f.Thm_P2M_GlobalTheory_DepthZeroJac_conj__sub_apply_30899011365e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.JacquetKernel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp.JacquetKernel
theorem _root_.solution (ϖ : kˣ) (m : ℕ) {u : GL (Fin n) k} (hu : u ∈ unipRad k G.e) :
    (G.zEl ϖ ^ m)⁻¹ * u * G.zEl ϖ ^ m ∈ unipRad k G.e := by
  rw [zEl_pow]
  refine GlobalTheory.DepthZeroJac.mem_unipRad_of fun i j h => ?_
  rw [GlobalTheory.DepthZeroJac.conj'_sub_apply, GlobalTheory.DepthZeroJac.sub_one_of_mem_unipRad hu h, mul_zero, zero_mul]
end UpperTheory.TNZ.Grp.JacquetKernel
