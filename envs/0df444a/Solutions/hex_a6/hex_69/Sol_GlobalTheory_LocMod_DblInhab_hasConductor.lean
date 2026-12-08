-- Prove2me | solution 1 for GlobalTheory.LocMod.DblInhab.hasConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:27:09.71565+00:00
-- url     : https://prove2.me/submissions/2487d68d-3324-4254-a773-0a43c024dc69

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInjectiveModel
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlacesStatement
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAllStatement
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOffStatement
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleStep
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_LocMod_DblInhab_sec_mul_pr
import Theorems.hex_4b.hex_d0.Thm_GlobalTheory_LocMod_DblInhab_sec_mem_idAt
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_LocMod_DblInhab_sec_mem_intAt
import Theorems.hex_3e.hex_0c.Thm_GlobalTheory_LocMod_DblInhab_pr_le_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel
open GlobalTheory.LocMod Filter
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.DblInhab
open GlobalTheory.FinPl (SplitPt Pl idAt intAt)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (q : SplitPt D k)
namespace GlobalTheory.LocMod.DblInhab
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ}
    (hc : ∀ s ∈ idAt D (· = q.v), (∀ o ∈ intAt D (· = q.v), psiE ψ (s * o) = 1) ↔ s ∈ intAt D (· = q.v))
    (h1 : ∀ a ∈ intAt D (· = q.v), incA D D.host.xi0 * a ∈ intAt D (· = q.v))
    (h2 : ∀ a ∈ intAt D (· = q.v), incA D D.host.xi0⁻¹ * a ∈ intAt D (· = q.v))
    {ψk : AddChar k Circle} (hk : (ofSplit q).IsChar ψ ψk) : HasConductor ψk 1 := by
  have hk' : ∀ x, (ψk x : ℂ) = psiE ψ (incA D D.host.xi0 * q.sec x) := hk
  intro x
  rw [Units.val_one, map_one]
  refine ⟨fun h => ?_, fun h y hy => Circle.ext ?_⟩
  · have hs := (hc _ (Ideal.mul_mem_left _ (incA D D.host.xi0) (sec_mem_idAt q x))).1 fun o ho => by
      rw [mul_assoc, ← sec_mul_pr, ← hk', h _ (by rw [map_mul]; exact mul_le_of_le_one_right' (pr_le_one q ho)), Circle.coe_one]
    have := h2 _ hs
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (GlobalTheory.Unf.Inhab.cmHost_imaginaryGenerator_ne_zero D), map_one, one_mul] at this
    exact (sec_mem_intAt q x).1 this
  · have hs := h1 _ ((sec_mem_intAt q y).2 (hy.trans h))
    have := (hc _ hs.1).2 hs _ ((sec_mem_intAt q 1).2 (map_one _).le)
    rw [mul_assoc, ← sec_mul_pr, q.pr_sec, mul_one] at this
    rw [hk', this, Circle.coe_one]
end GlobalTheory.LocMod.DblInhab
