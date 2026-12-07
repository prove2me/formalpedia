-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FinConv.ev_position
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:34:35.297296+00:00
-- url     : https://prove2.me/submissions/129bc4a7-534e-4a2d-9fd2-cd8b4363b322

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.FinConv
theorem _root_.solution {S : Set (Pl E)} (Q : Pl E → Prop) (hQ : ∀ᶠ w in cofinite, Q w) {P : Slot S → Prop}
    (h : ∀ i, Q i.pl → P i) : ∀ᶠ i in cofinite, P i := by
  rw [Filter.eventually_cofinite] at hQ ⊢
  refine (((hQ.preimage Subtype.val_injective.injOn).image (Sum.inl : {w // w ∈ S} → Slot S)).union
    ((hQ.preimage Subtype.val_injective.injOn).image
      (Sum.inr : {w // w ∈ S ∧ IsSplitAt w} → Slot S))).subset ?_
  intro i hi
  cases i with
  | inl w => exact Or.inl ⟨w, fun hq => hi (h _ hq), rfl⟩
  | inr w => exact Or.inr ⟨w, fun hq => hi (h _ hq), rfl⟩
end PositivityTheory.Rg.BcB.F.FinConv
