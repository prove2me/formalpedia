-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.PullbackSections.jetBC_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:54:20.686603+00:00
-- url     : https://prove2.me/submissions/f2b14fe9-3f64-430f-bf08-7cc32c829f71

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
  first | rfl | exact Iff.rfl | (ext; rfl)
