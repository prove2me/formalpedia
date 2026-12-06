-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.Desc.IT.absNorm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:36:53.789225+00:00
-- url     : https://prove2.me/submissions/4ae72dec-b3af-4cbb-a871-7405e578518b

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
import Theorems.hex_48.hex_12.Thm_PositivityTheory_Rg_BcB_Desc_IT_liesOver_of_mem
import Theorems.hex_92.hex_ec.Thm_Formalism_BasicNotions_liesOver_of_mem
import Theorems.hex_e6.hex_19.Thm_Formalism_MainNotions_J_liesOver_of_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.IT
variable {K : Type} [Field K] [NumberField K]
namespace PositivityTheory.Rg.BcB.Desc.IT
theorem _root_.solution (P : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (hm : (p : 𝓞 K) ∈ P.asIdeal) :
    ∃ f, 1 ≤ f ∧ Ideal.absNorm P.asIdeal = p ^ f := by
  haveI := liesOver_of_mem P hp hm
  have h1 := Ideal.absNorm_eq_pow_inertiaDeg' P.asIdeal hp
  refine ⟨_, ?_, h1⟩
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [h0, pow_zero, Ideal.absNorm_eq_one_iff] at h1
  exact P.isPrime.ne_top h1
end PositivityTheory.Rg.BcB.Desc.IT
