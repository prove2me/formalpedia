-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Asm.suppU_of_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:48:03.663051+00:00
-- url     : https://prove2.me/submissions/186ebcec-85d2-4543-b9dc-77ab31e5d970

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_73.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_Bez2
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_ContinuousHom
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Asm
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (η : (Sp k n → ℂ) →ₗ[ℂ] ℂ)
    (hH : ∀ U : Set (Sp k n), IsOpen U → (∀ p ∈ U, p.2 ≠ 0 ∧ p.1 ∉ ZN Z ∩ Bz Z) → Kills η U) :
    SuppU η ((ZN Z ∩ Bz Z) ×ˢ Set.univ) := by
  intro f hf h0
  obtain ⟨⟨hlc, hcs⟩, hsu⟩ := hf
  have hopen : IsOpen (Function.support f) := (hlc.isClosed_fiber 0).isOpen_compl
  exact hH _ hopen (fun p hp => ⟨hsu hp, fun hmem => hp (h0 p ⟨hmem, Set.mem_univ _⟩)⟩) f
    ⟨⟨hlc, hcs⟩, subset_rfl⟩
end PositivityTheory.RgUd.TP.Nil.Asm
