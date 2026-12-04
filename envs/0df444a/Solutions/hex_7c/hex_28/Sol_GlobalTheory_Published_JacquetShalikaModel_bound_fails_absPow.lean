-- Prove2me | solution 1 for GlobalTheory.Published.JacquetShalikaModel.bound_fails_absPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:26.052176+00:00
-- url     : https://prove2.me/submissions/b5116dac-58be-4b27-8eb7-c11e6e46b243

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_72.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsUnitaryAbsPow_0c90422010a3e15b
import Theorems.hex_d9.hex_0a.Thm_GlobalTheory_CuspRep_CG_hasSat_ofChar
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_HeckeGal_Model_absPow_isAbsPow
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.JacquetShalikaModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.Published.JacquetShalikaModel
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) :
    ∃ B, (CG.ofChar (absPow E (1 / 2))).HasSat w B ∧
      ¬ ∀ α ∈ B, (Ideal.absNorm w.asIdeal : ℝ) ^ (-(1 / 2) : ℝ) < ‖(α : ℂ)‖ := by
  have h := absPow_isAbsPow E (1 / 2)
  refine ⟨_, CG.hasSat_ofChar (h.1 w), fun hh => ?_⟩
  have h1 := hh _ (Multiset.mem_singleton_self _)
  have hq : 1 < Ideal.absNorm w.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [h.2.1 w, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hq), Complex.neg_re, Complex.ofReal_re] at h1
  exact lt_irrefl _ h1
end GlobalTheory.Published.JacquetShalikaModel
