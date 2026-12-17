-- Prove2me | solution 1 for GlobalTheory.T.metric_smooth_psh_iff_potential_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:31:16.231459+00:00
-- url     : https://prove2.me/submissions/08e99b7a-c1fc-4dec-9748-f5b446e6e96f

import Mathlib
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_4a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPshStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_8d.hex_4c.Thm_GlobalTheory_PotSmoothPsh_smooth_and_mPsh_iff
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y), e = Y.dim → ∀ (Δ : Y.Dv) (a : Fin (M.n + 1)) (m : (cxSt F).Met Y (I.ε a) Δ) (Q : LocPot (M.X a)), IsPot (I.pt a) m Q → IsPotential (M.A a) Q → (cxSt F).mSmooth Y (I.ε a) Δ m ∧ ((cxSt F).mPsh Y (I.ε a) Δ m 0 ↔ IsPsh (M.A a) Q) := by
  first | exact @GlobalTheory.PotSmoothPsh.smooth_and_mPsh_iff | exact GlobalTheory.PotSmoothPsh.smooth_and_mPsh_iff | (intros; apply GlobalTheory.PotSmoothPsh.smooth_and_mPsh_iff <;> assumption)
end _root_.GlobalTheory.T
