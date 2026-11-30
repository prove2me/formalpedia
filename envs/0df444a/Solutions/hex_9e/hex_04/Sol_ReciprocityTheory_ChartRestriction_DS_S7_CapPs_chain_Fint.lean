-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.CapPs.chain_Fint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:22.593131+00:00
-- url     : https://prove2.me/submissions/76a17325-8c5a-4f89-aa4c-04852cc48f48

import Definitions.hex_4b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiCapelliStatement
import Definitions.hex_67.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CapPhi
import Definitions.hex_b0.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ProdOfFnSmul
import Definitions.hex_d6.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasPsA
import Definitions.hex_f9.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsB
import Definitions.hex_f5.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ChainHSlice
import Theorems.hex_be.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_chainL_succ
import Theorems.hex_e3.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_chainH_succ
import Theorems.hex_8b.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_sm_chainH
import Theorems.hex_cb.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_S7_CapPs_Fint_opH
import Theorems.hex_9c.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_Fint
import Theorems.hex_b1.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_lhol_congr
import Theorems.hex_c2.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_sm_DH
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_isOpen_Uset
import Theorems.hex_cf.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_lhol_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.S7.CapPs
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ
local notation "𝕋" => Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ} [CompactSpace (KG ε)]
namespace ReciprocityTheory.ChartRestriction.DS.S7.CapPs
theorem _root_.solution (T : KType ε Λ) : ∀ {m : ℕ} (s : Fin m → ℂ × 𝕄) {g : 𝕋 → ℂ},
    ContDiffOn ℂ ∞ g (GPs.Wset n) → ∀ z ∈ Ps1.Uset ε,
      chainL s (GPs.Fint T g) z = GPs.Fint T (chainH s g) z
  | 0, s, g, _, z, _ => by simp [chainL, chainH]
  | m + 1, s, g, hg, z, hz => by
    rw [chainL_succ, chainH_succ]
    show (s 0).1 • chainL _ (GPs.Fint T g) z + Lhol (s 0).2 (chainL _ (GPs.Fint T g)) z =
      GPs.Fint T (fun p => (s 0).1 • chainH _ g p + GPs.DH (s 0).2 (chainH _ g) p) z
    rw [Fint_opH T (sm_chainH _ hg) (GPs.sm_DH _ (sm_chainH _ hg)) _ hz, solution T _ hg z hz,
      GPs.lhol_congr Ps1.isOpen_Uset (fun y hy => solution T _ hg y hy) _ hz,
      GPs.lhol_Fint T (sm_chainH _ hg) _ hz]
end ReciprocityTheory.ChartRestriction.DS.S7.CapPs
