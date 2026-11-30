-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.MW_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:35.81674+00:00
-- url     : https://prove2.me/submissions/a1d6bcc4-e77c-43a6-9971-0ca4c6228ff2

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_08.hex_a1.Thm_Formalism_MainNotions_Gaps_T0_LocDat_InTie_toW
import Theorems.hex_b2.hex_3c.Thm_Formalism_MainNotions_Gaps_T0_LocDat_Ok_toW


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
theorem _root_.solution : T0.MW X ka la = Submodule.span (X.Ol la) (Set.range (toW X la ka)) := by
  have hle : X.loc la (X.Msup ka) ≤ (T0.WL X ka la).restrictScalars (X.Ol la) := by
    unfold Formalism.MainNotions.WeightAlgebra.PJ.loc
    rw [Submodule.span_le]
    intro x hx
    exact Submodule.subset_span hx
  apply Submodule.map_injective_of_injective (f := (T0.WL X ka la).subtype.restrictScalars (X.Ol la))
    Subtype.val_injective
  show Submodule.map _ (Submodule.comap _ (X.loc la (X.Msup ka))) = _
  rw [Submodule.map_comap_eq, inf_eq_right.mpr (fun x hx => ⟨⟨x, hle hx⟩, rfl⟩), Submodule.map_span]
  unfold Formalism.MainNotions.WeightAlgebra.PJ.loc
  congr 1
  ext y
  constructor
  · rintro ⟨G, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨toW X la ka ⟨F, hF⟩, ⟨⟨F, hF⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
    exact ⟨X.inc ka F, ⟨F, F.2, rfl⟩, rfl⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
