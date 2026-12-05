-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Asm.asmLower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:50.334149+00:00
-- url     : https://prove2.me/submissions/98c09a94-0846-4ee9-8b1d-9ec8daf2a94e

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_GenericUnitary_isUnitarisable_of_equiv
import Theorems.hex_0f.hex_e0.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_nonempty_ind__equiv_multiProd_b60d07e468c3
import Theorems.hex_9d.hex_10.Thm_PositivityTheory_RgUd_Exp_Asm_asmGeneric
import Theorems.hex_d2.hex_09.Thm_PositivityTheory_RgUd_Exp_Asm_asmInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (hL : ExpLow k) (y z : IrrGL k) {N : ℕ} (hd2 : ∑ a, (![y, z] a).1 = N)
    (hG : IsGeneric (prodIrr ![y, z] hd2)) (hU : IsUnitarisable (prodIrr ![y, z] hd2)) (hy : 1 ≤ y.1)
    (ω : kˣ →* ℂˣ) (s : ℝ) (hm : 0 < z.1) (hω : HasCentralChar z.rep ω)
    (hn : ∀ w, ‖(ω w : ℂ)‖ = nabs k w ^ ((z.1 : ℝ) * s)) : -1 / 2 < s := by
  have h : y.1 + z.1 = N := (Fin.sum_univ_two _).symm.trans hd2
  have E : Nonempty ((ind₂ (stdSum h) (extTensor y.rep z.rep)).Equiv (prodIrr ![y, z] hd2)) :=
    GlobalTheory.CompanionTheory.BZSegComm.nonempty_ind₂_equiv_multiProd (d := fun a => (![y, z] a).1) hd2 h
      (fun a => (![y, z] a).rep)
  obtain ⟨E⟩ := E
  have hgu := asmInd h (asmGeneric hG E.symm) (GlobalTheory.GenericUnitary.isUnitarisable_of_equiv E.symm hU)
  exact hL y.1 z.1 _ _ y.rep z.rep ω s hy hm y.2.rep.smooth z.2.rep.smooth hgu.1 hgu.2 hω hn
