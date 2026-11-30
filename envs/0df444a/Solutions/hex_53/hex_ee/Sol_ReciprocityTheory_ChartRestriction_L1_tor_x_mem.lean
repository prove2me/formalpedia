-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.tor_x_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:02:26.366165+00:00
-- url     : https://prove2.me/submissions/5354b803-e07b-47dc-a96d-fac04623ffe6

import Mathlib
import Definitions.hex_39.hex_ff.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorTwo
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift
import Definitions.hex_33.hex_f3.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorContr
import Definitions.hex_8d.hex_a9.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorClose
import Definitions.hex_6b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorMain
import Theorems.hex_34.hex_f4.Thm_ReciprocityTheory_ChartRestriction_L1_tor_norm_mult_lt
import Theorems.hex_f9.hex_36.Thm_ReciprocityTheory_ChartRestriction_L1_tor_x_step
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_ec.hex_78.Thm_ReciprocityTheory_ChartRestriction_L1_formalGroup_pow_tendsto_zero
import Theorems.hex_c4.hex_20.Thm_ReciprocityTheory_ChartRestriction_L1_good_coeff
import Theorems.hex_9c.hex_a1.Thm_ReciprocityTheory_ChartRestriction_L1_good_model
import Theorems.hex_4f.hex_12.Thm_ReciprocityTheory_ChartRestriction_L1_inSub_nsmul
import Theorems.hex_02.hex_df.Thm_ReciprocityTheory_ChartRestriction_L1_inSub_px
import Theorems.hex_c8.hex_c9.Thm_ReciprocityTheory_ChartRestriction_L1_integral_of_not_mem_formalGroup
import Theorems.hex_b2.hex_6b.Thm_ReciprocityTheory_ChartRestriction_L1_tor_lift
import Theorems.hex_28.hex_ab.Thm_ReciprocityTheory_ChartRestriction_L1_tor_y_unit
import Theorems.hex_26.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_torsion_not_mem_formalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (h : GoodPair l g2 g3) (P : (shortW g2 g3).toAffine.Point) (N : ℕ) (hN0 : 0 < N)
    (hN : ¬ l ∣ N) (hNP : N • P = 0) (h2 : P + P ≠ 0) : px _ P ∈ MaximalUnramifiedExtension l := by
  obtain ⟨hW, hΔ⟩ := good_model h
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact h2 (by simp)
  have hPE : ¬ InFormalGroupPoints P := torsion_not_mem_formalGroup h P N hN hNP hP0
  obtain ⟨_, hPx, _⟩ := integral_of_not_mem_formalGroup h P hPE
  obtain ⟨Q, hQ, hD⟩ := tor_lift h P hP0 hPx (tor_y_unit h P N hN hNP h2)
  have hcop : Nat.Coprime l N := ((Fact.out : l.Prime).coprime_iff_not_dvd).mpr hN
  have hM : ∀ k : ℕ, (l ^ N.totient) ^ k ≡ 1 [MOD N] := fun k => by
    simpa using (Nat.ModEq.pow_totient hcop).pow k
  have ht := formalGroup_pow_tendsto_zero _ hW hΔ _ hD (l ^ N.totient) (tor_norm_mult_lt N hN0)
  have hlim : Filter.Tendsto (fun k : ℕ => px _ ((l ^ N.totient) ^ k • Q)) Filter.atTop
      (nhds (px _ P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
    rw [norm_sub_rev]
    exact tor_x_step h P Q N hN hNP h2 hD _ (hM k)
  have hcl : IsClosed ((MaximalUnramifiedExtension l : Subfield ℂ_[l]) : Set ℂ_[l]) :=
    Subfield.isClosed_topologicalClosure _
  refine hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
  exact (inSub_px _ _ _ (inSub_nsmul _ _ (good_coeff h) _ Q hQ)).1
end ReciprocityTheory.ChartRestriction.L1
