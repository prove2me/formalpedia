-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.mem_intPol_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:49:01.448213+00:00
-- url     : https://prove2.me/submissions/456a2ac2-a517-4a1b-b00b-095c228b0700

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_8e.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_MemIntPolOfCoeff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {σ : Type} (P : MvPolynomial σ (KK O))
    (h : ∀ μ, ∃ c : O, P.coeff μ = algebraMap O (KK O) c) : P ∈ IntPol O σ := by
  have hx : P ∈ Set.range (MvPolynomial.map (algebraMap O (KK O))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨μ, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    obtain ⟨c, hc⟩ := h μ
    exact ⟨c, hc.symm⟩
  obtain ⟨Q, rfl⟩ := hx
  exact ⟨Q, rfl⟩
end Formalism.MainNotions.ColumnSystems.Pf
