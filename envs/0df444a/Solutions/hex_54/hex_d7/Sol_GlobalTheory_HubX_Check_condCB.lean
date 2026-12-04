-- Prove2me | solution 1 for GlobalTheory.HubX.Check.condCB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:56.614524+00:00
-- url     : https://prove2.me/submissions/d350d245-c805-4610-9de1-2c9e9e461c60

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
import Theorems.hex_66.hex_b2.Thm_GlobalTheory_HubX_Check_one_le_Lg
import Theorems.hex_6f.hex_74.Thm_GlobalTheory_HubX_Check_log_le_Lg
import Theorems.hex_34.hex_24.Thm_GlobalTheory_HubX_Check_one_le_b
import Theorems.hex_c5.hex_27.Thm_GlobalTheory_HubX_Check_sizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
variable {L : SizeData₂ D} {HW : HWOf D.loc} {R : KillingConditions.RowK} {X : KillingConditions.HubData D}
namespace GlobalTheory.HubX.Check
theorem _root_.solution (h : Canon L HW R X) : CondCB L X 80 := by
  intro i _ _ _
  rw [h.cB]
  have hb := one_le_b L
  have hf : ((⌊2 * L.sc.b⌋₊ : ℕ) : ℝ) ≤ 2 * L.sc.b := Nat.floor_le (by linarith)
  have hlog := log_le_Lg L (D.nd.l i) (2 * ⌊2 * L.sc.b⌋₊) (D.nd.lPrime i).out.two_le (by push_cast; linarith)
  obtain ⟨ht, hn, hv⟩ := sizes D
  have hL := one_le_Lg L
  unfold cBof GlobalTheory.HubLoc.cBnum
  push_cast
  generalize (Nat.log (D.nd.l i) (2 * ⌊2 * L.sc.b⌋₊) : ℝ) = a at *
  generalize (D.R.t : ℝ) = t at *
  generalize TwistedPlaces.large₂ L = y at *
  have hN : 1 ≤ (D.R.n : ℝ) * D.R.nV := one_le_mul_of_one_le_of_one_le hn hv
  have e : (80 : ℝ) * t * D.R.n * D.R.nV * y = 80 * (t * (D.R.n * D.R.nV) * y) := by ring
  have e2 : (4 : ℝ) * D.R.n * D.R.nV = 4 * (D.R.n * D.R.nV) := by ring
  rw [e, e2]
  generalize (D.R.n : ℝ) * D.R.nV = N at *
  have p1 : t * N * (4 + 2 * a) ≤ t * N * (14 * y) := by gcongr; linarith
  have p2 : 1 ≤ t * N := one_le_mul_of_one_le_of_one_le ht hN
  have p3 : y ≤ t * N * y := by nlinarith
  have p4 : t ≤ t * N := by nlinarith
  have p5 : t * N ≤ t * N * y := by nlinarith
  nlinarith
end GlobalTheory.HubX.Check
