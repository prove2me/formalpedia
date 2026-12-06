-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.neg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:16.422423+00:00
-- url     : https://prove2.me/submissions/012ae41f-9832-4404-9219-38203775e6dd

import Definitions.hex_88.hex_20.Def_Development_WeilBound_ThetaLifts_LatticeBasics_Unfold0
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_57.hex_c3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_UnipUGood
import Definitions.hex_9c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingZeroMeanNormalizedSubgroup
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSetIntegralFundamentalDomainEqZeroByOrbits
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (he : ∀ h h', IsEmb h h' (e (h, h'))) (q : Cos σ Y) : Neg e q ↔ ¬ ∃ δ, Quotient.mk _ (ratE he δ) = q :=
  not_congr ⟨fun ⟨δ, h1, h2⟩ => ⟨⟨δ, h1⟩, ((cos_eq (a := ratE he ⟨δ, h1⟩) (b := q.out)).2 h2).trans q.out_eq⟩,
    fun ⟨δ, h⟩ => ⟨δ, δ.2, (cos_eq (a := ratE he δ) (b := q.out)).1 (h.trans q.out_eq.symm)⟩⟩
end GlobalTheory.ThK.Dbl
