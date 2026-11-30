-- Prove2me | solution 1 for PI.OrbJet.AU.kval_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:03:48.757362+00:00
-- url     : https://prove2.me/submissions/8132b54f-72be-443f-a52b-7e459febd07f

import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
import Theorems.hex_cb.hex_7e.Thm_PI_OrbJet_AU_Gxz_eq
import Theorems.hex_ab.hex_23.Thm_PI_OrbJet_AU_Gxz_supported
import Theorems.hex_bb.hex_6b.Thm_PI_OrbJet_AU_mem_orbit_unique
import Theorems.hex_0f.hex_6b.Thm_PI_OrbJet_OJ_applyAt0_prod
import Theorems.hex_7b.hex_b6.Thm_PI_OrbJet_OJ_applyAt0_rename
import Theorems.hex_e7.hex_0c.Thm_PI_OrbJet_OJ_norm_coeff_prod_le
import Theorems.hex_f6.hex_37.Thm_PI_OrbJet_OJ_norm_coeff_rename_le
import Theorems.hex_b5.hex_0c.Thm_PI_OrbJet_OJ_serIn_rename


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution {R : Finset (Pl D)} (hR : IsReps D p R) {N0 N1 : ℕ} (nu : Pl D → YoungDiagram)
    (F : Pl D → MvPowerSeries (ZMod (nP D p) × Fin N0 × Fin N1) ℂ_[p]) (β : Pl D → ℝ)
    (hF : ∀ r ∈ R, KvalGe N0 N1 p (fun s => nu (orbMap D p r s)) (F r) (β r)) :
    KvalGe N0 N1 p nu (∏ r ∈ R, MvPowerSeries.rename (pE D p r (Fin N0 × Fin N1)) (F r)) (∑ r ∈ R, β r) := by
  intro I m
  have hdisj : (R : Set (Pl D)).PairwiseDisjoint (fun r => Set.range (orbMap D p r)) := by
    intro r hr r' hr' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨s, rfl⟩ ⟨s', hs'⟩
    exact hne (mem_orbit_unique D p hR hr hr' s s' hs'.symm)
  have key := applyAt0_prod p R (fun r => Set.range (orbMap D p r)) hdisj
    (fun r => MvPowerSeries.rename (pE D p r (Fin N0 × Fin N1)) (F r))
    (fun r => MvPolynomial.rename (xzMap (N0 := N0) (N1 := N1) (orbE D p r))
      (Gxz N0 N1 (fun s => nu (orbMap D p r s)) (fun s => I (orbMap D p r s))))
    (fun r _ => serIn_rename (orbE D p r) (F r)) (fun r _ => Gxz_supported D p r _ _)
  beta_reduce at key
  rw [Gxz_eq D p hR, key]
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : (p : ℝ) ^ (-∑ r ∈ R, β r) = ∏ r ∈ R, (p : ℝ) ^ (-β r) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hpos]
  rw [hsum]
  refine norm_coeff_prod_le R (fun r _ => Real.rpow_nonneg hpos.le _) (fun r hr m' => ?_) m
  rw [applyAt0_rename]
  exact norm_coeff_rename_le _ _ (Real.rpow_nonneg hpos.le _) (fun m'' => hF r hr _ m'') m'
end PI.OrbJet.AU
