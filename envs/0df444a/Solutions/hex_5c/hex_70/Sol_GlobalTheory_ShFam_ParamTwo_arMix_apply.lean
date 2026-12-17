-- Prove2me | solution 1 for GlobalTheory.ShFam.ParamTwo.arMix_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:26:40.95882+00:00
-- url     : https://prove2.me/submissions/1e7cf813-5ac1-4edd-b35f-ce42fab870f2

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Theorems.hex_6d.hex_71.Thm_GlobalTheory_ShFam_ParamTwo_mixEv_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_a5.hex_a3.Thm_ReciprocityTheory_L2DbarEstimates_I_polar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ)
variable (fl : s.Flag) {C : CxSt D.what₂.LL} (hm : ∀ k, Mets (fl.C k) C)
namespace GlobalTheory.ShFam.ParamTwo
theorem _root_.solution (Sx : Finset ℕ) (R : ℝ) (p : ℕ) (Q : MvPolynomial (Vm D.what₂.Tau N) ℝ) :
    (arIn s fl hm).arMix Sx R p Q = ∑ k, numL (polar fun w => (adlOf (fl.C k) (hm k) w).arTop)
      (Formalism.DegreeFormula.dimFl D.what₂.Tau N + 1) (mixE (S := S) Sx R p Q) := by
  rw [ArIn.arMix, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  exact congrArg (fun f : MvPolynomial (Vm D.what₂.Tau N) ℝ →ₐ[ℝ] MvPolynomial (Sym D.host.E →₀ ℤ) ℝ =>
    numL (polar fun w => (adlOf (fl.C k) (hm k) w).arTop) (Formalism.DegreeFormula.dimFl D.what₂.Tau N + 1) (f Q)) (mixEv_eq s fl hm Sx R p k)
end GlobalTheory.ShFam.ParamTwo
