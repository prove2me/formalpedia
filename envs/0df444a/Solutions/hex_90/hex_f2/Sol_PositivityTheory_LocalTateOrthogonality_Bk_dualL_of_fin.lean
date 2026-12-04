-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Bk.dualL_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:05:06.320969+00:00
-- url     : https://prove2.me/submissions/6e0e4d61-3003-465e-81a8-e351ff2496f3

import Mathlib
import Definitions.hex_f6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2OfFiniteDuality
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_d6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ActQIsLocallyConstant
import Definitions.hex_66.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsTorRange
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_H2LineOfTateH2AndCoboundaries
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_T2SpaceOfLatticeNhdsBasis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
import Definitions.hex_1f.hex_95.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsDivClass
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_EquivariantB
import Definitions.hex_07.hex_a5.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_BkMain
import Theorems.hex_18.hex_65.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_ann_of_pairing
import Theorems.hex_2a.hex_d4.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_exists_pairing
import Theorems.hex_db.hex_00.Thm_GlobalTheory_CompanionTheory_LocDual_FinT_h1_lattice_finite_rank_eq
import Theorems.hex_c9.hex_8c.Thm_GlobalTheory_T_cup_flip_continuous_cocycle
import Theorems.hex_a2.hex_69.Thm_GlobalTheory_T_exists_dual_lattices
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
open ExactAnn
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l) (hZ : FinZQ ((D.loc l).PD K))
    (hTop : TopLine ((D.loc l).PD K)) (hNd : NondegL ((D.loc l).PD K)) : DualL ((D.loc l).PD K) := by
  intro LL _ _ _ O _ _ hO A A' P hP S S' hBS hSZ hBS' hSZ' horth hdim
  obtain ⟨-, hF⟩ := GlobalTheory.T.cup_flip_continuous_cocycle D l K LL O hO A A' P hP
  have hnd := hNd LL O hO A A' P hP
  obtain ⟨LA, LA', -⟩ := (GlobalTheory.T.exists_dual_lattices D l K).2 LL O hO A A' P hP
  have hE1 : Module.Finite LL (H1V A.ρ) := ((FinT.h1_lattice_finite_rank_eq D l K hZ).2 LL O hO A LA).1
  have hE2 : Module.Finite LL (H1V A'.ρ) := ((FinT.h1_lattice_finite_rank_eq D l K hZ).2 LL O hO A' LA').1
  by_cases hall : ∀ a ∈ continuousCocycles A.ρ, ∀ b ∈ continuousCocycles A'.ρ, CobL ((D.loc l).PD K) (cupL A'.ρ P a b)
  · exact ⟨fun a ha _ => hBS (hnd.1 a ha fun b hb => hall a ha b hb),
      fun b hb _ => hBS' (hnd.2 b hb fun a ha => hall a ha b hb)⟩
  push Not at hall
  obtain ⟨a0, ha0, b0, hb0, hz0⟩ := hall
  have : IsTopologicalRing LL := hO.2.2.2.1
  obtain ⟨Φ, hΦ⟩ := exists_pairing (continuousCocycles A.ρ) (continuousCocycles A'.ρ) (cocSub ((D.loc l).PD K) LL)
    (cobSub ((D.loc l).PD K) LL) (cupBil A'.ρ P)
    (fun a ha b hb => ⟨(hF a ha b hb).1, (hF a ha b hb).2.1⟩) (cupL A'.ρ P a0 b0) hz0
    (fun z hz => hTop LL O hO _ z (hF a0 ha0 b0 hb0).1 hz.1 (hF a0 ha0 b0 hb0).2.1 hz.2 hz0)
  have res := ann_of_pairing (continuousCocycles A.ρ) (B1 A.ρ) S (continuousCocycles A'.ρ) (B1 A'.ρ) S' Φ
    (fun a ha b => (hΦ a b).2 ((hF a a.2 b b.2).2.2.2 (Or.inl ha)))
    (fun b hb a => (hΦ a b).2 ((hF a a.2 b b.2).2.2.2 (Or.inr hb)))
    (fun a h => hnd.1 a a.2 fun b hb => (hΦ a ⟨b, hb⟩).1 (h _))
    (fun b h => hnd.2 b b.2 fun a ha => (hΦ ⟨a, ha⟩ b).1 (h _))
    hBS hSZ hBS' hSZ'
    (fun a b ha hb => (hΦ a b).2 (horth a ha b hb)) hdim
  exact ⟨fun a ha h => res.1 ⟨a, ha⟩ fun b hb => (hΦ _ _).2 (h b hb),
    fun b hb h => res.2 ⟨b, hb⟩ fun a ha => (hΦ _ _).2 (h a ha)⟩
end PositivityTheory.LocalTateOrthogonality.Bk
