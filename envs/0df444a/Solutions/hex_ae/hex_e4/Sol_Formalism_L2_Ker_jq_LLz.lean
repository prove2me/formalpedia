-- Prove2me | solution 1 for Formalism.L2.Ker.jq_LLz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:41:02.097346+00:00
-- url     : https://prove2.me/submissions/c8de6310-2bd0-4226-bf63-e042067ea547

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_6f.hex_22.Thm_Formalism_L2_Col_ciInX_apply
import Theorems.hex_24.hex_ca.Thm_Formalism_L2_Col_ciInX_castAdd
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
theorem _root_.solution {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {kj n c : ℕ} {g : Sp E n ≃ₗ[E] Sp E n}
    {rr : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hr : rr ∈ LocE.JQ P q kj n c)
    (hrg : ∀ x, rr (Loc.inX E n c x) = Loc.inX E n c (g x)) : LLz kj (redMQ P g.toLinearMap) := by
  intro i j hi hj
  have h1 : Loc.inX E n c (Pi.single j 1) ∈ LocE.parL P q kj n c := by
    unfold LocE.parL
    rw [ciMem_sclLat]
    intro l
    rw [ciInX_apply]
    by_cases hl : l.1 < n
    · rw [dif_pos hl]
      by_cases hlj : (⟨l.1, hl⟩ : Fin n) = j
      · have h2 : ¬ (kj ≤ l.1 ∧ l.1 < n) := by
          have h3 : l.1 = j.1 := congrArg Fin.val hlj
          omega
        rw [if_neg h2, hlj, Pi.single_eq_same, zpow_zero, inv_one, one_mul]
        exact ciIntAt_one
      · rw [Pi.single_eq_of_ne hlj, mul_zero]
        exact ciIntAt_zero
    · rw [dif_neg hl, mul_zero]
      exact ciIntAt_zero
  have h2 := (hr.2 _).2 h1
  rw [hrg] at h2
  unfold LocE.parL at h2
  rw [ciMem_sclLat] at h2
  have h3 := h2 (Fin.castAdd c i)
  beta_reduce at h3
  rw [ciInX_castAdd] at h3
  have h4 : (kj ≤ (Fin.castAdd c i).1 ∧ (Fin.castAdd c i).1 < n) := ⟨hi, i.2⟩
  rw [if_pos h4, zpow_one, inv_mul_eq_div] at h3
  exact (ciRed_of_div hq hq0 h3).2
end Formalism.L2.Ker
