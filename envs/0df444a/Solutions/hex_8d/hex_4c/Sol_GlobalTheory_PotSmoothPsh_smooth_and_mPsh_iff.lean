-- Prove2me | solution 1 for GlobalTheory.PotSmoothPsh.smooth_and_mPsh_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:40.791482+00:00
-- url     : https://prove2.me/submissions/be732abd-8dd0-4462-a3e0-2d0ac1d9d38b

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Theorems.hex_fa.hex_5d.Thm_GlobalTheory_PotSmoothPsh_mSmooth_of_isPot
import Theorems.hex_38.hex_ce.Thm_GlobalTheory_PotSmoothPsh_mPsh_iff_isPsh
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
namespace GlobalTheory.PotSmoothPsh
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y),
    e = Y.dim → ∀ (Δ : Y.Dv) (a : Fin (M.n + 1)) (m : (cxSt F).Met Y (I.ε a) Δ) (Q : LocPot (M.X a)),
    IsPot (I.pt a) m Q → IsPotential (M.A a) Q →
    (cxSt F).mSmooth Y (I.ε a) Δ m ∧ ((cxSt F).mPsh Y (I.ε a) Δ m 0 ↔ IsPsh (M.A a) Q) := by
  intro F _ _ Y e M I he Δ a m Q hQ hQ'
  subst he
  have hm := mSmooth_of_isPot I a hQ hQ'
  exact ⟨hm, mPsh_iff_isPsh I a hm hQ hQ'⟩
end GlobalTheory.PotSmoothPsh
