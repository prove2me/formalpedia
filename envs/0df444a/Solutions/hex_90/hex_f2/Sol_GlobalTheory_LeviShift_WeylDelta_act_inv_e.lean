-- Prove2me | solution 1 for GlobalTheory.LeviShift.WeylDelta.act_inv_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:20:10.722854+00:00
-- url     : https://prove2.me/submissions/20da2d9a-2321-4617-a0a5-edffac33032e

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyUnipotentInvariant
import Definitions.hex_d1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylConjugateParabolicLogModulus
import Theorems.hex_e3.hex_0d.Thm_GlobalTheory_LeviShift_WeylDelta_coordR_smul
import Theorems.hex_c9.hex_2d.Thm_GlobalTheory_LeviShift_WeylDelta_act_rat_coordR
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_01.hex_1a.Thm_GlobalTheory_TruncKer_RadInv_ratAct_inv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab diagH)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.LeviShift GlobalTheory.LeviShift.WeylDelta
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
variable {u : SV (wittIndex V)} {π : Equiv.Perm (Fin (wittIndex V))} {w : GF V} {c : Fin (wittIndex V) → D.host.E}
namespace GlobalTheory.LeviShift.WeylDelta
theorem _root_.solution (hc : ∀ i, u i ≠ 0 → c i ≠ 0 ∧ ratAct D.sp.cm V w (bas Φ u i) = c i • Φ.e (π i))
    {l : Fin (wittIndex V)} (hl : u (π.symm l) ≠ 0) :
    act D.sp.cm V (rat V w)⁻¹ (coordR V (AF D.host.F) (Φ.e l)) =
      inclR (F := D.host.F) (AF D.host.F) (c (π.symm l))⁻¹ • coordR V (AF D.host.F) (bas Φ u (π.symm l)) := by
  obtain ⟨h0, h1⟩ := hc _ hl
  rw [Equiv.apply_symm_apply] at h1
  have e : Φ.e l = (c (π.symm l))⁻¹ • ratAct D.sp.cm V w (bas Φ u (π.symm l)) := by
    rw [h1, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [← map_inv, act_rat_coordR, e, map_smul, RadInv.ratAct_inv_apply, coordR_smul]
end GlobalTheory.LeviShift.WeylDelta
