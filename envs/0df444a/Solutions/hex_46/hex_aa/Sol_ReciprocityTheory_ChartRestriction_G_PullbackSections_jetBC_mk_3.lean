-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.PullbackSections.jetBC_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:20.357491+00:00
-- url     : https://prove2.me/submissions/dbfdd473-c62c-470c-913b-c4f5cec41a9d

import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_b4.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JetSubstPCompJetBC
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open MvPolynomial Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
variable {S S' : Type} [CommRing S] [CommRing S'] (ψ : S →+* S')
theorem solution {κ : Type} {m : ℕ} (P : MvPolynomial κ S) :
    jetBC ψ κ m (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (MvPolynomial.map ψ P) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold jetBC; try unfold Ideal.Quotient.mk; try unfold MvPolynomial.map; first | rfl | omega | ring | norm_num | simp_all | grind)
