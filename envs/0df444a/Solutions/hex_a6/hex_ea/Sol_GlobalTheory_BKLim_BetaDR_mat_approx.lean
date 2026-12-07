-- Prove2me | solution 1 for GlobalTheory.BKLim.BetaDR.mat_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:48:02.566393+00:00
-- url     : https://prove2.me/submissions/f575438a-2a62-4b66-8341-3b3623b89829

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusRationalColumns
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDvdOfClosedDiscDvdEisensteinPow
import Definitions.hex_52.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCongrPowE
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfPropertiesStatement
import Definitions.hex_1f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvLiftStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBetaOfDiscCocycle
import Theorems.hex_11.hex_20.Thm_GlobalTheory_BKLim_WApprox_exists_congr_pow_E


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.BetaDR
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BKLim.BetaDR
theorem _root_.solution (bk : BK K) (m : ℕ) {d : ℕ} (x : Matrix (Fin d) (Fin d) (bk.DS bk.ρ₀)) :
    ∃ (k : ℕ) (s : Matrix (Fin d) (Fin d) bk.S), ∀ a b,
      toDisc l (X : bk.S) bk.ρ₀ bk.E ^ m ∣ (l : bk.DS bk.ρ₀) ^ k * x a b - toDisc l (X : bk.S) bk.ρ₀ (s a b) := by
  choose k s hs using fun p : Fin d × Fin d => GlobalTheory.BKLim.WApprox.exists_congr_pow_E l K bk m (x p.1 p.2)
  refine ⟨∑ p, k p, fun a b => (l : bk.S) ^ (∑ p, k p - k (a, b)) * s (a, b), fun a b => ?_⟩
  have hle : k (a, b) ≤ ∑ p, k p := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
  have hc' : ∑ p, k p - k (a, b) = c := by omega
  show toDisc l (X : bk.S) bk.ρ₀ bk.E ^ m ∣ (l : bk.DS bk.ρ₀) ^ (∑ p, k p) * x a b -
    toDisc l (X : bk.S) bk.ρ₀ ((l : bk.S) ^ (∑ p, k p - k (a, b)) * s (a, b))
  rw [hc', hc, pow_add, map_mul, map_pow, map_natCast]
  have h := dvd_mul_of_dvd_right (hs (a, b)) ((l : bk.DS bk.ρ₀) ^ c)
  convert h using 1
  ring
end GlobalTheory.BKLim.BetaDR
