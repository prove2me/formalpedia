-- Prove2me | solution 1 for GlobalTheory.DatumLaw.ent_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:21:11.851178+00:00
-- url     : https://prove2.me/submissions/ccb2ebf0-f247-482b-ab5a-776b3395f515

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_1c.hex_8d.Thm_GlobalTheory_DatumLaw_entB_eq_co
import Theorems.hex_28.hex_f3.Thm_GlobalTheory_DatumLaw_co_mid
import Theorems.hex_a8.hex_10.Thm_GlobalTheory_DatumLaw_bv_mid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {k₀ n c : ℕ} {ex : ℕ → ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution (hk : k₀ ≤ n) {D : ℕ → Prop} [DecidablePred D] {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hg : g ∈ stabL E (n + c) (midL P k₀ n c ex D)) {p p' : ℕ} (hp : p < n + c) (hp' : p' < n + c) (hD : D p) (hD' : ¬ D p') :
    IntAt P (entB (qOf P) k₀ c n c n ex ex g.toLinearMap p p' / (qOf P : E)) := by
  rw [entB_eq_co]
  exact co_mid hk ((hg _).2 (bv_mid hk hp' hD')) hp hD
end GlobalTheory.DatumLaw
