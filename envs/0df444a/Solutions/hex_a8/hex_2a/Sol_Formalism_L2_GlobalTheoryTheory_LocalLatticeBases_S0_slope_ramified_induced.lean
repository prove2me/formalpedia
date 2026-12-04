-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slope_ramified_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:09.386991+00:00
-- url     : https://prove2.me/submissions/46da5f3a-d3e3-412e-b82b-cc16ed088c5a

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_8d.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_majorant_kronecker_map
import Theorems.hex_6e.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slope_eq_of_isometric_sum
import Theorems.hex_1f.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_induced_lattice_map_sz
import Theorems.hex_66.hex_c2.Thm_Formalism_L2_Col_T2_det_szGram_pos
import Theorems.hex_46.hex_94.Thm_Formalism_L2_Col_T2_kron_mu
import Theorems.hex_6a.hex_ab.Thm_Formalism_L2_Col_T2_kron_szVec_injective
import Theorems.hex_c5.hex_a0.Thm_Formalism_L2_Col_T2_nonempty_SzIdx
import Theorems.hex_20.hex_51.Thm_Formalism_L2_Col_T2_szVec_mul_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (B Wh : HLat K) (hB : FrameOK B) (hW : Wh.Good) (hW0 : Wh.L ≠ ⊥)
    (Ψ : ((∀ i, G i) → Wh.V) →ₗ[K] B.V) (hΨ : Function.Injective Ψ)
    (hmaj : ∀ v F F', majAt B.b B.X v (Ψ F) (Ψ F') = ∑ a, majAt Wh.b Wh.X v (F a) (F' a))
    (hL : B.L = (T2.piL (∀ i, G i) Wh.L).map (Ψ.restrictScalars (𝓞 K)))
    (U : Submodule K B.V) (hU : U = (RamFun.ramFun K G Wh.V).map Ψ) (h2 : ∀ i, 1 < Fintype.card (G i)) :
    (withL B (B.L ⊓ U.restrictScalars (𝓞 K))).mu =
      B.mu - Real.log (((T2.szGram G).det : ℤ) : ℝ) / (Fintype.card (T2.SzIdx G) : ℝ) := by
  have := T2.nonempty_SzIdx G h2
  haveI : Nonempty (∀ i, G i) := ⟨1⟩
  have hinj : Function.Injective (Ψ ∘ₗ T2.kronMap K Wh.V (T2.szVec G)) :=
    hΨ.comp (T2.kron_szVec_injective G)
  have e1 := T2.kron_mu B Wh hB hW hW0 (Ψ ∘ₗ T2.kronMap K Wh.V (T2.szVec G)) hinj
    (T2.szVec G * (T2.szVec G).transpose) (by rw [T2.szVec_mul_transpose]; exact T2.det_szGram_pos G)
    (majorant_kronecker_map B Wh Ψ hmaj (T2.szVec G))
  rw [induced_lattice_map_sz G B Wh Ψ hΨ hL U hU, T2.szVec_mul_transpose] at e1
  rw [e1, slope_eq_of_isometric_sum B Wh hB hW hW0 Ψ hΨ hmaj hL]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
