-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.inW_loc_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:03:38.109072+00:00
-- url     : https://prove2.me/submissions/a23c1797-6966-46e5-9701-917b49975b15

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_f8.hex_a2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_loc_span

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (N : Submodule (𝓞 B.KO) X.Forms) (hN : N ≤ X.Msup ka) (hfg : N.FG) :
    (T0.inW X ka la (X.loc la N)).FG := by
  have hle : X.loc la N ≤ (T0.WL X ka la).restrictScalars (X.Ol la) := by
    unfold Formalism.MainNotions.WeightAlgebra.PJ.loc
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact Submodule.subset_span ⟨n, hN hn, rfl⟩
  apply Submodule.fg_of_fg_map_injective ((T0.WL X ka la).subtype.restrictScalars (X.Ol la)) Subtype.val_injective
  show (Submodule.map _ (Submodule.comap _ (X.loc la N))).FG
  rw [Submodule.map_comap_eq, inf_eq_right.mpr (fun x hx => ⟨⟨x, hle hx⟩, rfl⟩)]
  obtain ⟨S, hS⟩ := hfg
  rw [← hS, loc_span]
  exact Submodule.fg_span (S.finite_toSet.image _)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
