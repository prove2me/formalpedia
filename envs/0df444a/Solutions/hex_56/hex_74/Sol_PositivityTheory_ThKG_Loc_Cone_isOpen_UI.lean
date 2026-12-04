-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.isOpen_UI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:18:14.013599+00:00
-- url     : https://prove2.me/submissions/bd009743-0a49-43b5-a7db-71587fb0555b

import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_5c.hex_9e.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubTate
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrdLEqNegLog
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpow
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f2.hex_ea.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ContinuousFc
import Theorems.hex_3c.hex_1c.Thm_PositivityTheory_ThKG_Loc_Cone_continuous_fc
import Theorems.hex_8b.hex_7e.Thm_PositivityTheory_ThKG_Loc_Cone_mem_UI_iff
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub GlobalTheory.Doubling
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
attribute [local instance] id_lc id_sc id_borel
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution : IsOpen (UI F E : Set (AE F E)ˣ) := by
  have h : IsOpen {a : FiniteAdeleRing (𝓞 E) E | ∀ w, a w ∈ HeightOneSpectrum.adicCompletionIntegers E w} :=
    RestrictedProduct.isOpen_forall_mem fun w => Valued.isOpen_integer _
  have h1 := h.preimage (continuous_fc (F := F))
  have : (UI F E : Set (AE F E)ˣ) = (Units.val ⁻¹' (fc F E ⁻¹' {a | ∀ w, a w ∈ HeightOneSpectrum.adicCompletionIntegers E w})) ∩ ((fun l : (AE F E)ˣ => ((l⁻¹ : (AE F E)ˣ) : AE F E)) ⁻¹'
      (fc F E ⁻¹' {a | ∀ w, a w ∈ HeightOneSpectrum.adicCompletionIntegers E w})) := Set.ext fun l => mem_UI_iff l
  rw [this]
  exact (h1.preimage Units.continuous_val).inter (h1.preimage Units.continuous_coe_inv)
end PositivityTheory.ThKG.Loc.Cone
