-- Prove2me | solution 1 for GlobalTheory.ThetaSchurBdd.trig_approx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:04.678431+00:00
-- url     : https://prove2.me/submissions/10788a6c-a01c-4074-b3b3-5d268ddcb7d3

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_OrientedFormLaws_symplOH_laws
import Theorems.hex_98.hex_a0.Thm_GlobalTheory_RatAnnih_ratL_annihilator
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_67.hex_9a.Thm_GlobalTheory_WeilVacMove_symplOH_zero_right
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_trigPoly_dense_periodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaSchurBdd
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsStdChar D ψ (-1)) {q : WO S T → ℂ} (hq : Continuous q)
    (hqp : ∀ γ ∈ ratL T S, ∀ x, q (γ + x) = q x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset (ratL T S)) (c : ratL T S → ℂ), ∀ x, ‖q x - ∑ a ∈ s, c a * ψ (symplO S T x a)‖ ≤ δ := by
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hKc⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  haveI : BorelSpace (WO S T) := ⟨rfl⟩
  obtain ⟨l1, l2, -, l4, -⟩ := GlobalTheory.OrientedFormLaws.symplOH_laws D S T
  exact GlobalTheory.trigPoly_dense_periodic (WO S T) (ratL T S) K hK hKc (ratL T S)
    (fun γ x => ψ (symplO S T x γ))
    (fun γ => by
      have : Continuous fun x : WO S T => symplOH S T x (γ : WO S T) :=
        GlobalTheory.WeilVacMove.continuous_symplOH S T continuous_id' continuous_const
      simp only [← l4]
      exact hψ.1.1.comp (this.add this))
    (fun γ x y => by
      simp only [← l4, l1, AddChar.map_add_eq_mul]
      ring)
    (fun γ γ' x => by
      simp only [← l4, AddSubgroup.coe_add, l2, AddChar.map_add_eq_mul]
      ring)
    (fun x => by
      simp only [← l4, AddSubgroup.coe_zero, GlobalTheory.WeilVacMove.symplOH_zero_right, add_zero, AddChar.map_zero_eq_one])
    (fun γ x => hψ.1.2.1 _)
    (fun x => by
      rw [← GlobalTheory.RatAnnih.ratL_annihilator D ψ hψ S T x]
      exact ⟨fun h γ hγ => h ⟨γ, hγ⟩, fun h γ => h γ γ.2⟩)
    q hq hqp δ hδ
