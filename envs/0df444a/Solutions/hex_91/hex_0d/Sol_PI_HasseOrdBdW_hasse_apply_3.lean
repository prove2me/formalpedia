-- Prove2me | solution 3 for PI.HasseOrdBdW.hasse_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:15.740168+00:00
-- url     : https://prove2.me/submissions/47a823e7-6cf2-41af-87f1-9d5187d2c9df

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_70.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TayInvPow
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps MvPowerSeries
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
theorem solution (β : Idx D j N →₀ ℕ) (x : Lc X la w) :
    hasse X la w β x = MvPowerSeries.coeff β (tayLc X la w x) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold MvPowerSeries.coeff; try unfold tayLc; first | rfl | simp_all | ring | omega | grind | aesop)
