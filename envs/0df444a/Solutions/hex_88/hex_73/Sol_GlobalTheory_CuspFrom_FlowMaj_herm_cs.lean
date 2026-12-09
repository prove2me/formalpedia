-- Prove2me | solution 1 for GlobalTheory.CuspFrom.FlowMaj.herm_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:40:15.531394+00:00
-- url     : https://prove2.me/submissions/3df023a0-838f-403a-9e95-8c99aec3e8d4

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_67.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicFlowMajorantCauchySchwarz
import Theorems.hex_66.hex_40.Thm_GlobalTheory_CuspFrom_FlowMaj_majForm_cs
import Theorems.hex_22.hex_6c.Thm_GlobalTheory_CuspFrom_FlowMaj_maj_jp
import Theorems.hex_d8.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Hf_eq_jp
import Theorems.hex_dd.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_jp_jp
import Theorems.hex_13.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMatrixMajorants_maj_jp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.FlowMaj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.CuspFrom.FlowMaj
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (v w : Fin r → ℂ) :
    ‖hermC τ.1 X.Gm v w‖ ^ 2 ≤ X.maj x τ v * X.maj x τ w := by
  have h := majForm_cs X hx τ (X.jp x τ v) w
  rwa [X.Hf_eq_jp, X.jp_jp hx, maj_jp X hx] at h
end GlobalTheory.CuspFrom.FlowMaj
