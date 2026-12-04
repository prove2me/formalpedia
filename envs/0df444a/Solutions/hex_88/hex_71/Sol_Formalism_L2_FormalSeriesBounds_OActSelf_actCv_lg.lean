-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.actCv_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:09:05.987045+00:00
-- url     : https://prove2.me/submissions/9f57d547-5a40-4db6-b626-e4f311b3e7db

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Theorems.hex_c9.hex_36.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_actCv_comp
import Theorems.hex_7f.hex_32.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_along_Cmul
import Theorems.hex_82.hex_23.Thm_Formalism_L2_FormalSeriesBounds_OActLog_log_endo
import Theorems.hex_29.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_OAct_uncurry_linear_combination
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable (Y : FBChart C V O dd) (β : O) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ)
include hγ
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution (i : Fin dd) :
    alongCv (actCv Y β γ) (un1 (Y.lg i)) = ∑ j, linM (Y.B.A.act β) i j • alongCv γ (un1 (Y.lg j)) := by
  have hSγ : HasSubst γ := hasSubst_of_constantCoeff_zero fun j => (hγ j).1
  rw [actCv_comp Y β hγ, show ev (n := 1) ![Y.B.A.act β] (Y.lg i) = comp1 Y.lg (Y.B.A.act β) i from rfl,
    log_endo Y.B.G Y.lg Y.lg_lin Y.lg_add (Y.B.A.act β) (Y.B.A.const β) (Y.B.A.hom β) i, uncurry_linear_combination]
  have e : alongCv γ (∑ j, MvPowerSeries.C (linM (Y.B.A.act β) i j) * un1 (Y.lg j)) =
      ∑ j, alongCv γ (MvPowerSeries.C (linM (Y.B.A.act β) i j) * un1 (Y.lg j)) := by
    unfold alongCv
    rw [← coe_substAlgHom hSγ, map_sum]
  rw [e]
  exact Finset.sum_congr rfl fun j _ => along_Cmul hγ _ _
end Formalism.L2.FormalSeriesBounds.OActSelf
