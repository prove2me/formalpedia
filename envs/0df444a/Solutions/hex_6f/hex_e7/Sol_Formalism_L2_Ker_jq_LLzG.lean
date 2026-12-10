-- Prove2me | solution 1 for Formalism.L2.Ker.jq_LLzG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T04:46:52.745222+00:00
-- url     : https://prove2.me/submissions/33079ecd-b6be-4535-b23b-0f2ec8529856

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_56.hex_52.Thm_Formalism_L2_Ker_fE_val
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_Col_ciIntAt_one
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_cb.hex_95.Thm_Formalism_L2_Col_ciRed_of_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {k₀ kj n c : ℕ} (h : k₀ ≤ n) (hk : k₀ ≤ kj)
    {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ LocE.JQ P q kj n c) :
    LLz (kj + c) ((redMQ P g.toLinearMap).submatrix (fE k₀ c n h) (fE k₀ c n h)) := by
  intro i j hi hj
  have hi1 : kj ≤ (fE k₀ c n h i).1 ∧ (fE k₀ c n h i).1 < n := by
    have := i.2
    rw [fE_val]
    unfold LocE.fIdx
    split_ifs <;> omega
  have hj1 : ¬ (kj ≤ (fE k₀ c n h j).1 ∧ (fE k₀ c n h j).1 < n) := by
    have := j.2
    rw [fE_val]
    unfold LocE.fIdx
    split_ifs <;> omega
  have h1 : (Pi.single (fE k₀ c n h j) 1 : Sp E (n + c)) ∈ LocE.parL P q kj n c := by
    unfold LocE.parL
    rw [ciMem_sclLat]
    intro l
    by_cases hl : l = fE k₀ c n h j
    · rw [hl, Pi.single_eq_same, if_neg hj1, zpow_zero, inv_one, one_mul]
      exact ciIntAt_one
    · rw [Pi.single_eq_of_ne hl, mul_zero]
      exact ciIntAt_zero
  have h2 := (hg.2 _).2 h1
  unfold LocE.parL at h2
  rw [ciMem_sclLat] at h2
  have h3 := h2 (fE k₀ c n h i)
  beta_reduce at h3
  rw [if_pos hi1, zpow_one, inv_mul_eq_div] at h3
  exact (ciRed_of_div hq hq0 h3).2
end Formalism.L2.Ker
