-- Prove2me | solution 1 for GlobalTheory.NormalFramePeriod.per_flagN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:42:23.146147+00:00
-- url     : https://prove2.me/submissions/c1d66015-491c-4559-b515-be5f41baf7f5

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_ff.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselCharacterLocalElementEqSimpleEntrySum
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_b3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslationInvariant
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupSemidirectProductRational
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_a0.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsMulRightInvariantOfLattice
import Definitions.hex_31.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralMulRightN
import Theorems.hex_c4.hex_68.Thm_GlobalTheory_NormalFramePeriod_inner_N
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormalFramePeriod
variable {D : D7}
namespace GlobalTheory.NormalFramePeriod
theorem _root_.solution {ρ : ℕ} (B : BesLev D ρ) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (φ : GA D B.A → ℂ) (f : GA D B.V → ℂ) (hf : ∀ γ ∈ GQ B.V, ∀ g, f (γ * g) = f g)
    {x : GA D B.V} (hx : x ∈ flagN B.d) :
    B.per ψ φ (rTrans x f) = psiBes ψ B.d 1 (vecB B.o B.ζ) x * B.per ψ φ f := by
  unfold BesLev.per besPer
  simp_rw [inner_N B ψ hψ.1 φ f hf hx]
  exact integral_const_mul _ _
end GlobalTheory.NormalFramePeriod
