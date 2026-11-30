-- Prove2me | solution 1 for GlobalTheory.LocalH1Finiteness.norm_toLL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:05:26.432523+00:00
-- url     : https://prove2.me/submissions/34debc9c-1526-4cf2-9021-d3c07e24981a

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Theorems.hex_88.hex_91.Thm_GlobalTheory_mem_integralClosure_padicInt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.LocalH1Finiteness
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : _root_.Formalism.BasicNotions.LocBridge l E Ω Gw O)
namespace GlobalTheory.LocalH1Finiteness
namespace _root_.GlobalTheory.LocalH1Finiteness
theorem _root_.solution (x : O) : ‖Bw.toLL x‖ ≤ 1 :=
  (_root_.GlobalTheory.mem_integralClosure_padicInt_iff (Bw.LL : IntermediateField ℚ_[l] (PadicAlgCl l)) _).1
    (Bw.eO x).2
end _root_.GlobalTheory.LocalH1Finiteness
end GlobalTheory.LocalH1Finiteness
