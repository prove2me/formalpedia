-- Prove2me | solution 1 for GlobalTheory.DetLineFlat.leviEq_zero_of_pshOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:41:53.979793+00:00
-- url     : https://prove2.me/submissions/bf460da7-5005-4a6f-8681-282d864c4321

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLineChernFormFlat
import Theorems.hex_ee.hex_4f.Thm_GlobalTheory_DetLineFlat_leviAt_eq_zero_of_null
import Theorems.hex_1f.hex_c9.Thm_GlobalTheory_DetLineFlat_leviAt_add_congr
import Theorems.hex_a2.hex_9d.Thm_GlobalTheory_DetLineFlat_isPotential_ofFun
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_62.hex_15.Thm_GlobalTheory_Mean4O_Deg_leviAt_const
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_14.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.DetLineFlat
namespace GlobalTheory.DetLineFlat
theorem _root_.solution {D : D7} {Y : DV.ShimX D.what₂.Tau} (T : Real0 Y) (B : ℝ) (c : Y.Comp) (u : Wt Y)
    (g : (T.M c).Fun) (hg : (T.M c).Smooth g) (σ : Fin ((T.M c).n + 1))
    (h₁ : ∀ x, x ∉ (T.M c).Z σ → g σ x = (T.F c).ph u σ x)
    (h₂ : ∀ x, x ∉ (T.M c).Z σ → (T.F c).ph (-u) σ x = -(T.F c).ph u σ x)
    (p₁ : PshOff ((T.M c).A σ) ((T.M c).Z σ) ((T.F c).th u σ + LocPot.ofFun ((T.F c).ph u σ)))
    (p₂ : PshOff ((T.M c).A σ) ((T.M c).Z σ) ((T.F c).th (-u) σ + LocPot.ofFun ((T.F c).ph (-u) σ))) :
    LeviEq ((T.M c).A σ) ((T.K B c).c1 (T.L B c u + (T.K B c).ar g) σ) (LocPot.ofFun fun _ => 0) := by
  intro j y hy w
  rw [Deg.leviAt_const]
  have hZ := ((T.M c).bd σ).1
  refine leviAt_eq_zero_of_null ((T.K B c).firstChern_isPotential _ σ) ((T.M c).bd σ).2.1 (fun j y hy hyZ w => ?_) j hy w
  have hgp : IsPotential ((T.M c).A σ) (LocPot.ofFun (g σ)) := isPotential_ofFun (hg σ)
  have hgn : IsPotential ((T.M c).A σ) ((LocPot.ofFun (g σ)).rsmul (-1)) := isPotentialRsmul _ _ _ hgp
  have a₁ := p₁ j y hy hyZ w
  have a₂ := p₂ j y hy hyZ w
  rw [← leviAt_add_congr _ hZ h₁ j hy hyZ, Deg.leviAt_add _ (T.th_pot c _ σ) hgp j hy] at a₁
  rw [leviAt_add_congr _ hZ (v := fun x => -1 * g σ x) (fun x hx => by rw [h₂ x hx, h₁ x hx, neg_one_mul]) j hy hyZ] at a₂
  change 0 ≤ leviAt _ ((T.F c).th (-u) σ + (LocPot.ofFun (g σ)).rsmul (-1)) j y w at a₂
  rw [Deg.leviAt_add _ (T.th_pot c _ σ) hgn j hy, Deg.leviAt_rsmul, ← T.c1_L B c (-u) σ j y hy w,
    ← neg_one_smul ℝ u, map_smul, (T.K B c).firstChern_smul_leviEq _ _ σ j y hy w, Deg.leviAt_rsmul, T.c1_L B c u σ j y hy w] at a₂
  rw [(T.K B c).isOneCochain_add _ _ σ j y hy w, Deg.leviAt_add _ ((T.K B c).firstChern_isPotential _ σ) ((T.K B c).firstChern_isPotential _ σ) j hy,
    T.c1_L B c u σ j y hy w, (T.K B c).c1_ar g hg σ j y hy w]
  linarith
end GlobalTheory.DetLineFlat
