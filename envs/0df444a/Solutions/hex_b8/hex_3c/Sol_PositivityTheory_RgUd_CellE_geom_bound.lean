-- Prove2me | solution 1 for PositivityTheory.RgUd.CellE.geom_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:07:48.02657+00:00
-- url     : https://prove2.me/submissions/30e02796-e005-4107-88ab-8747a7b913b0

import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_4b.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_PiTensorNontriviality_ExpLow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GroundTheory.Automorphic.Whittaker
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellE
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellE
theorem _root_.solution (b s : ℝ) (m : ℕ) (hm : 1 ≤ m) (hb0 : 0 < b) (hb1 : b < 1) (g : ℕ → ℝ) (hg : Summable g) (q : ℝ)
    (hq : 0 < q) (i₀ : ℕ) (hterm : ∀ i ≥ i₀, g i = (b ^ m * (b ^ ((m : ℝ) * s)) ^ 2) ^ i * q) : -1 / 2 < s := by
  set ρ : ℝ := b ^ m * (b ^ ((m : ℝ) * s)) ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hS' : Summable fun i : ℕ => ρ ^ (i + i₀) * q :=
    ((summable_nat_add_iff i₀).2 hg).congr fun i => hterm (i + i₀) (by omega)
  have hG : Summable fun i : ℕ => ρ ^ i := by
    have h2 : Summable fun i : ℕ => ρ ^ i * (ρ ^ i₀ * q) := hS'.congr fun i => by rw [pow_add]; ring
    exact (summable_mul_right_iff (by positivity)).1 h2
  have hρ1 : ρ < 1 := by
    have := summable_geometric_iff_norm_lt_one.1 hG
    rwa [Real.norm_eq_abs, abs_of_pos hρ0] at this
  have hρe : ρ = b ^ ((m : ℝ) * (1 + 2 * s)) := by
    rw [hρ, ← Real.rpow_natCast b m, ← Real.rpow_natCast (b ^ ((m : ℝ) * s)) 2, ← Real.rpow_mul hb0.le,
      ← Real.rpow_add hb0]
    congr 1
    push_cast
    ring
  rw [hρe, Real.rpow_lt_one_iff_of_pos hb0] at hρ1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rcases hρ1 with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (not_lt.2 hb1.le)
  · have : 0 < 1 + 2 * s := pos_of_mul_pos_right h hm0.le
    linarith
end PositivityTheory.RgUd.CellE
