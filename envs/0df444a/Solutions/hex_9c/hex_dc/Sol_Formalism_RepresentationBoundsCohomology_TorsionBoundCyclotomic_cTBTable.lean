-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cTBTable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:02:15.05548+00:00
-- url     : https://prove2.me/submissions/d44c40b6-0846-42ef-bdb4-e837b6e5ab19

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Theorems.hex_12.hex_bc.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_aCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatCTBTable := by
  intro ℓ hℓ s m e gK U
  have := Fact.mk hℓ
  have h1 : cLL ℓ m U 0 ((e : ℤ) + 1) (ℓ ^ (m - s)) = (m - s) + cM ℓ m U 0 ((e : ℤ) + 1) := by
    unfold cLL; rw [padicValNat.prime_pow]
  refine ⟨h1, ?_⟩
  have h2 := (aCount ℓ hℓ s e).2.2
  unfold cTB cTBof
  omega
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
