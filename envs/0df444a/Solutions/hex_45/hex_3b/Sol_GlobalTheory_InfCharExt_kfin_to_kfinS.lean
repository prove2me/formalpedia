-- Prove2me | solution 1 for GlobalTheory.InfCharExt.kfin_to_kfinS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:22:07.105663+00:00
-- url     : https://prove2.me/submissions/2ff2af39-85dc-4a66-b183-092673acab8c

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtensionStatement
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShiftStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_df.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfinitesimalCharacterExtension
import Theorems.hex_b7.hex_57.Thm_GlobalTheory_InfCharExt_kset_sub_ujset
import Theorems.hex_8a.hex_ac.Thm_GlobalTheory_InfCharExt_ext_eq_on_su

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.InfCharExt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.InfCharExt
theorem _root_.solution {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hE : Ext ε m π' π) {v : H} (hv : IsKFin ε π v) : IsKFinS ε π' v := by
  obtain ⟨S, hS, hvS, hst⟩ := hv
  refine ⟨S, hS, hvS, ?_⟩
  intro g hg x hx
  have hgS : g ∈ SUset ε := ⟨kset_sub_ujset ε g hg.1, hg.2⟩
  rw [← ext_eq_on_su hE g hgS]
  exact hst g hg.1 x hx
end GlobalTheory.InfCharExt
