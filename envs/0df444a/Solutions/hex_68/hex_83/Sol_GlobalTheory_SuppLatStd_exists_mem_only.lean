-- Prove2me | solution 1 for GlobalTheory.SuppLatStd.exists_mem_only
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:05:03.546765+00:00
-- url     : https://prove2.me/submissions/37e34bb7-6bd5-4afc-834d-48be2ba9b44d

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuation
import Definitions.hex_28.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElemStdLatticeSandwichSplitSupport
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.SuppLatStd
namespace GlobalTheory.SuppLatStd
theorem _root_.solution {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E)) :
    ∃ b : 𝓞 E, b ≠ 0 ∧ b ∈ Q.asIdeal ∧ ∀ P : Ideal (𝓞 E), P.IsPrime → b ∈ P → P = Q.asIdeal := by
  have hQ0 : Q.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 E)) := mem_nonZeroDivisors_of_ne_zero Q.ne_bot
  have hH : Fintype.card (ClassGroup (𝓞 E)) ≠ 0 := Fintype.card_ne_zero
  have hp : (Q.asIdeal ^ Fintype.card (ClassGroup (𝓞 E))).IsPrincipal := by
    refine (ClassGroup.mk0_eq_one_iff (pow_mem hQ0 _)).1 ?_
    have : (⟨Q.asIdeal ^ Fintype.card (ClassGroup (𝓞 E)), pow_mem hQ0 _⟩ : nonZeroDivisors (Ideal (𝓞 E))) =
        ⟨Q.asIdeal, hQ0⟩ ^ Fintype.card (ClassGroup (𝓞 E)) := rfl
    rw [this, map_pow, pow_card_eq_one]
  obtain ⟨b, hb⟩ := hp.principal
  have hbm : b ∈ Q.asIdeal ^ Fintype.card (ClassGroup (𝓞 E)) := hb ▸ Submodule.mem_span_singleton_self b
  refine ⟨b, fun h0 => ?_, Ideal.pow_le_self hH hbm, fun P hP hbP => ?_⟩
  · rw [h0, Submodule.span_singleton_eq_bot.2 rfl] at hb
    exact pow_ne_zero _ Q.ne_bot hb
  · have hle : Q.asIdeal ^ Fintype.card (ClassGroup (𝓞 E)) ≤ P := by
      rw [hb]; exact (Ideal.span_singleton_le_iff_mem P).2 hbP
    exact (Q.isMaximal.eq_of_le hP.ne_top (hP.le_of_pow_le hle)).symm
end GlobalTheory.SuppLatStd
