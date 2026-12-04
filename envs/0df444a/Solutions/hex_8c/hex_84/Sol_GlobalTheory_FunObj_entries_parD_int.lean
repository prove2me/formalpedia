-- Prove2me | solution 1 for GlobalTheory.FunObj.entries_parD_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:59:25.617325+00:00
-- url     : https://prove2.me/submissions/37017519-83af-4c13-8fb9-94e0fa6fc438

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_5b.hex_de.Thm_Formalism_HermitianLattices_WeilRepresentation_CocycleEighthPower_t_odd
import Theorems.hex_23.hex_85.Thm_GlobalTheory_SignedHC_GridData_entries_parD
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
import Theorems.hex_d4.hex_ba.Thm_GlobalTheory_SignedHC_GridData_mem_lows
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.FunObj
theorem _root_.solution {i j : ℕ} {x : ℚ} (hx : x ∈ entries ((Γ).parD i j)) : ∃ z : ℤ, x = z := by
  have hb : ∀ (c : ℤ) (n : ℕ) (y : ℚ), Odd n → y ∈ TPar.block (c : ℚ) n → ∃ z : ℤ, y = z := by
    intro c n y hn hy
    obtain ⟨a, -, rfl⟩ := mem_block.1 hy
    obtain ⟨u, rfl⟩ := hn
    exact ⟨c + u - a, by push_cast; ring⟩
  rw [GridData.entries_parD] at hx
  rcases mem_union.1 hx with hx | hx
  · rcases mem_union.1 hx with hx | hx
    · rcases mem_union.1 hx with hx | hx
      · obtain ⟨i, -, -, rfl⟩ := GridData.mem_cloud.1 hx
        exact ⟨_, rfl⟩
      · obtain ⟨i, -, -, rfl⟩ := GridData.mem_lows.1 hx
        exact ⟨-(Γ).b i, by push_cast; rfl⟩
    · obtain ⟨u, -, hx⟩ := mem_biUnion.1 hx
      have hx' : x ∈ TPar.block ((-(Γ).e u : ℤ) : ℚ) D.R.t := by
        rw [Int.cast_neg]
        exact hx
      exact hb _ _ _ D.R.t_odd hx'
  · obtain ⟨u, -, hx⟩ := mem_biUnion.1 hx
    exact hb _ _ _ (odd_sLen D) hx
end GlobalTheory.FunObj
