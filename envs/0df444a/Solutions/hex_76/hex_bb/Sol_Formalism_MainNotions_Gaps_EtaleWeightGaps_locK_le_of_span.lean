-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.locK_le_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:48:32.743461+00:00
-- url     : https://prove2.me/submissions/3ca61f49-d294-48b9-8f30-d05e93a98c52

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl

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
theorem _root_.solution (N : Submodule (𝓞 B.KO) (B.Cusp j ka))
    (hsp : Submodule.span B.KO (N : Set (B.Cusp j ka)) = ⊤) :
    X.locK la (X.Msup ka) ≤ X.locK la (X.emb ka N) := by
  unfold Formalism.MainNotions.WeightAlgebra.PJ.locK
  rw [Submodule.span_le]
  rintro _ ⟨G, ⟨F, -, rfl⟩, rfl⟩
  have hF : F ∈ Submodule.span B.KO (N : Set (B.Cusp j ka)) := by
    rw [hsp]
    trivial
  have h1 : X.bc la (X.inc ka F) ∈ Submodule.span B.KO ((X.bc la ∘ₗ X.inc ka) '' (N : Set (B.Cusp j ka))) := by
    rw [← Submodule.map_span]
    exact ⟨F, hF, rfl⟩
  have h2 := Submodule.span_le_restrictScalars B.KO (X.Kl la)
    ((X.bc la ∘ₗ X.inc ka) '' (N : Set (B.Cusp j ka))) h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨X.inc ka n, ⟨n, hn, rfl⟩, rfl⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
