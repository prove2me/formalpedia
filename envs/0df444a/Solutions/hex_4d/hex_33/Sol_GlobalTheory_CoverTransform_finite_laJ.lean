-- Prove2me | solution 1 for GlobalTheory.CoverTransform.finite_laJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:50.459511+00:00
-- url     : https://prove2.me/submissions/4805b17b-4c0a-4381-86d8-5a098b8e2a5e

import Mathlib
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_20.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ConstantUniqueOfEqProduct
import Definitions.hex_56.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHalfOfSmul
import Theorems.hex_38.hex_63.Thm_GlobalTheory_CoverTransform_pd_mem_half
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_LevelCoverDatum_pd_pos
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CoverTransform
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.CoverTransform
theorem _root_.solution (d : DeltaDat Xo c n) (h : d.IsLev) : Finite (LaJ Xo c d) := by
  have hp := GlobalTheory.LevelCoverDatum.pd_pos d h
  have hb : d.I.map (H.bar : 𝓞 E →+* 𝓞 E) ≠ ⊥ := by
    intro e
    have := pd_mem_half d h
    rw [e, Ideal.mem_bot] at this
    exact hp.ne' (by exact_mod_cast this)
  have := (d.I.map (H.bar : 𝓞 E →+* 𝓞 E)).finiteQuotientOfFreeOfNeBot hb
  have := Dw.fin
  exact Submodule.finite_quotient_smul _ (N := (⊤ : Submodule (𝓞 E) Dw.La)) Module.Finite.fg_top
end GlobalTheory.CoverTransform
