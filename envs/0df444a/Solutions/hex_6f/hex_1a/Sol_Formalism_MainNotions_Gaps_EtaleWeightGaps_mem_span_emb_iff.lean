-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_span_emb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:51:49.005942+00:00
-- url     : https://prove2.me/submissions/9f634292-641c-4f0c-b7fa-50ae8b502962

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Theorems.hex_f5.hex_86.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_span_subtype_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {X}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {ka : WeightFamilies.Wt D j} {M : Submodule (𝓞 B.KO) X.Forms} (hM : M ≤ X.Msup ka) (f : ↥(Vw X la N ka)) :
    f ∈ Submodule.span (Op X la N) {f : ↥(Vw X la N ka) | ∃ F ∈ M, (f : Rp X la N) = emb X la N F} ↔
      (f : Rp X la N) ∈ upO X la N M := by
  rw [mem_span_subtype_iff (R := Op X la N) (Vw X la N ka)]
  have h : ((↑) '' {f : ↥(Vw X la N ka) | ∃ F ∈ M, (f : Rp X la N) = emb X la N F} : Set (Rp X la N)) =
      emb X la N '' (M : Set X.Forms) := by
    ext x
    constructor
    · rintro ⟨f, ⟨F, hF, hf⟩, rfl⟩; exact ⟨F, hF, hf.symm⟩
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨F', _, rfl⟩ := hM hF
      exact ⟨⟨_, emb_mem_Vw X la N ka F'⟩, ⟨_, hF, rfl⟩, rfl⟩
  rw [h]
  rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
