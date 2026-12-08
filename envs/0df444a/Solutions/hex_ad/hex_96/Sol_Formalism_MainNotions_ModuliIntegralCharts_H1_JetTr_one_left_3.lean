-- Prove2me | solution 3 for Formalism.MainNotions.ModuliIntegralCharts.H1.JetTr.one_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:55:31.008316+00:00
-- url     : https://prove2.me/submissions/9d23fe21-02cb-4e4e-8a29-491e4e8e6a2a

import Definitions.hex_22.hex_cf.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrA
import Definitions.hex_1d.hex_e2.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.JetTr
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
theorem solution {S : Scheme.{0}} {X : Over S} {G : Over S} [MonObj G] :
    (1 : X ⟶ G).left = X.hom ≫ η[G].left := by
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
  | (try unfold left; try unfold X.hom; first | rfl | simp_all | ring | omega | grind | aesop)
