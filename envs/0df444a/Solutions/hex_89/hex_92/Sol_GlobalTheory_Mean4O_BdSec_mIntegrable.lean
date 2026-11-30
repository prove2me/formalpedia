-- Prove2me | solution 1 for GlobalTheory.Mean4O.BdSec.mIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:08:32.802926+00:00
-- url     : https://prove2.me/submissions/19b87444-dfad-4035-81c1-773cfbc7c8c9

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_40.hex_9c.Thm_GlobalTheory_Mean4O_BdSec_mem_interior_iff
import Theorems.hex_56.hex_08.Thm_GlobalTheory_Mean4O_BdSec_local_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_6e.hex_6a.Thm_GlobalTheory_locallyIntegrableOn_log_norm_of_frequently_ne_zero
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_bdry_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
variable {r : X → ℝ}
namespace GlobalTheory.Mean4O.BdSec
theorem _root_.solution (hL : IsPotential A L) (hS : IsSection A L s) (hr : ∀ x, x ∉ bdry s → r x = rW L s x)
    (h : interior (bdry s) = ∅) {Φ : Fin e → LocPot X} (hΦ : ∀ i, IsPotential A (Φ i)) :
    MIntegrable A Φ (cut (bdry s) Set.univ r) := by
  intro j K hKt hK
  refine LocallyIntegrableOn.integrableOn_isCompact (fun y hy => ?_) hK
  set x := (A.chart j).symm y with hx
  have hO := (A.chart j).isOpen_inter_preimage_symm (L.isOpen_U x)
  have hm : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U x := ⟨hKt hy, L.mem_U _⟩
  obtain ⟨B, hBn, hB, hBc⟩ := local_compact_nhds (hO.mem_nhds hm)
  refine ⟨B, mem_nhdsWithin_of_mem_nhds hBn, ?_⟩
  obtain ⟨h1, h2⟩ := locallyIntegrableOn_log_norm_of_frequently_ne_zero volume hO (hS.1 x j).differentiableOn
    fun z hz hev => by
      have := (mem_interior_iff hS x j hz).2 (hev.mono fun _ h => not_not.1 h)
      rw [h] at this
      exact this
  have h3 := h2.integrableOn_compact_subset hB hBc
  have h4 : IntegrableOn (L.φ x ∘ (A.chart j).symm) B :=
    ((hL.1 x j).continuousOn.mono hB).integrableOn_compact hBc
  have h5 : IntegrableOn (fun _ => Real.exp 1) B := continuousOn_const.integrableOn_compact hBc
  have h6 : IntegrableOn (fun z => Real.exp 1 - 2 * (Real.log ‖s x ((A.chart j).symm z)‖ -
      L.φ x ((A.chart j).symm z))) B := h5.sub ((h3.sub h4).const_mul 2)
  refine (h6.mul_continuousOn ((locDensCont A Φ hΦ j).mono (hB.trans Set.inter_subset_left)) hBc).congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hB h1, ae_restrict_mem hBc.measurableSet] with z hz hzB
  have hzU := (hB hzB).2
  rw [cut, Set.indicator_of_mem (show _ ∈ Set.univ ∩ (bdry s)ᶜ from
    ⟨trivial, fun h => hz ((bdry_iff hS hzU).1 h)⟩), local_eq hS hr hzU hz]
end GlobalTheory.Mean4O.BdSec
