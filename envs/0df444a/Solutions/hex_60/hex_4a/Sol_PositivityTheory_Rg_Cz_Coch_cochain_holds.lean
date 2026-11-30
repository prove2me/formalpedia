-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.Coch.cochain_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:50:52.38341+00:00
-- url     : https://prove2.me/submissions/6e9811fc-2389-4ce0-8c37-c41ee24b55dc

import Definitions.hex_97.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_EtaExpand
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_4f.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_CochainHolds
import Theorems.hex_62.hex_3f.Thm_PositivityTheory_Rg_Cz_Coch_om_ne
import Theorems.hex_93.hex_c4.Thm_PositivityTheory_Rg_Cz_Coch_om_cochain
import Theorems.hex_43.hex_11.Thm_PositivityTheory_Rg_Cz_Coch_om_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.Coch
open PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] {q N : ℕ}
namespace PositivityTheory.Rg.Cz.Coch
theorem _root_.solution : Cochain := by
  intro E _ _ _ a M _ _ _ _ ρ q N lab tl η h1 h2 h3
  exact ⟨om tl η, om_ne tl η h1 h3, om_cochain lab tl ρ η h2, fun p p' h X => om_swap tl η p p' h X⟩
end PositivityTheory.Rg.Cz.Coch
