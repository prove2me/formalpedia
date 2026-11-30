-- Prove2me | solution 1 for GlobalTheory.SepReal.embLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:31:54.824756+00:00
-- url     : https://prove2.me/submissions/630849ed-3893-4d25-90c0-570e9a24a35e

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Theorems.hex_a0.hex_91.Thm_GlobalTheory_SepReal_embL_smul
import Theorems.hex_94.hex_15.Thm_GlobalTheory_SepReal_embH_mem
import Theorems.hex_2d.hex_b5.Thm_GlobalTheory_SepReal_embH_inv
import Theorems.hex_59.hex_1a.Thm_GlobalTheory_SepReal_colLen_mul
import Theorems.hex_cb.hex_92.Thm_GlobalTheory_SepReal_embL_lie
import Theorems.hex_14.hex_f1.Thm_GlobalTheory_SepReal_stab
import Theorems.hex_3f.hex_53.Thm_GlobalTheory_SepReal_hsn_embH
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_SepReal_hsn_embL
import Theorems.hex_63.hex_5f.Thm_GlobalTheory_SepReal_colLen_le
import Theorems.hex_b7.hex_0c.Thm_GlobalTheory_SepReal_one_le_colLen
import Theorems.hex_31.hex_74.Thm_GlobalTheory_SepReal_hsn_inv
import Theorems.hex_f2.hex_9a.Thm_GlobalTheory_SepReal_hsn_mul
import Theorems.hex_2b.hex_1d.Thm_GlobalTheory_SepReal_embH_cont
import Theorems.hex_d2.hex_fc.Thm_GlobalTheory_SepReal_exp_embL
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_SepReal_embH_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}
namespace GlobalTheory.SepReal
theorem _root_.solution : EmbLaws := by
  intro n e ε ε' hs
  have hmem : ∀ h ∈ UJset ε', embH e h ∈ UJset ε := fun h hh => embH_mem e hs hh
  refine ⟨hmem, embH_mul e, embH_cont e, fun h hh => embH_inv e hmem hh, colLen_mul e, fun g hg hc => stab e hs hg hc,
    fun X hX => embL_lie e hs hX, fun t X => ?_, hsn_embH e, hsn_embL e, colLen_le e,
    fun g hg => ⟨one_le_colLen e hs.1 hg, hsn_inv hg⟩, hsn_mul⟩
  rw [← embL_smul, exp_embL]
end GlobalTheory.SepReal
