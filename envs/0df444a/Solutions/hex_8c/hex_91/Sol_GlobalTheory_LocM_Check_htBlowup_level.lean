-- Prove2me | solution 1 for GlobalTheory.LocM.Check.htBlowup_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:15:24.049033+00:00
-- url     : https://prove2.me/submissions/9ed20b2a-ed6e-46bc-8fa2-b6ae53153948

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Theorems.hex_a0.hex_13.Thm_GlobalTheory_LocM_Check_blowUp_i
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Check
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
namespace GlobalTheory.LocM.Check
theorem _root_.solution (ct : At S κ p) {sh : ShfSt ct} {hq : HTpSt ct} (hm : HTmSt ct sh hq) {n m : ℕ} (hn : 3 ≤ n)
    (hm' : 3 ≤ m) {Z : ct.Mdl} (h₁ : hm.IsHTBlowup Z (ct.Xn n)) (h₂ : hm.IsHTBlowup Z (ct.Xn m)) : n = m := by
  obtain ⟨a, -, ha⟩ := (hm.IsHTBlowup_def n Z hn).1 h₁
  obtain ⟨b, -, hb⟩ := (hm.IsHTBlowup_def m Z hm').1 h₂
  have e : (ct.Xn n).i = (ct.Xn m).i := by rw [← blowUp_i ct _ (hm.htIdl a), ← ha, hb, blowUp_i]
  have h1 := (ct.B.lvl (some n)).2.2.1
  have h2 := (ct.B.lvl (some m)).2.2.1
  have h3 : (ct.B.X (some n)).i.l.A = (ct.B.X (some m)).i.l.A := congrArg (fun i : Idx A.H p => i.l.A) e
  rw [h1, h2] at h3
  exact Nat.pow_right_injective ct.hp.two_le (Nat.eq_of_mul_eq_mul_left κ.l.A_pos h3)
end GlobalTheory.LocM.Check
