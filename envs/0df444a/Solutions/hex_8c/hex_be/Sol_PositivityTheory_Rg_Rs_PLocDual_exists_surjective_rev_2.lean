-- Prove2me | solution 2 for PositivityTheory.Rg.Rs.PLocDual.exists_surjective_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:33:05.563238+00:00
-- url     : https://prove2.me/submissions/0bc386ab-732d-4797-9596-254ab5623e9f

import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_aa.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanContragredient
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseInvolutionApply
import Definitions.hex_de.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissible
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PLocDual
import Theorems.hex_d2.hex_51.Thm_PositivityTheory_Rg_Rs_PLocDual_contraMap_surjective
import Theorems.hex_b1.hex_c0.Thm_PositivityTheory_Rg_Rs_PLocDual_prodIrr_congr
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_06.hex_10.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_prodIrr
import Theorems.hex_07.hex_60.Thm_GlobalTheory_CompanionTheory_GKLocalProof_gkLocal
import Theorems.hex_78.hex_29.Thm_GlobalTheory_CompanionTheory_ThetaProd_prodIrr_comp_thetaW
import Theorems.hex_03.hex_cc.Thm_GlobalTheory_CompanionTheory_ThetaW_comp_thetaW_equiv_contra
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_CompanionTheory_Zcore_dualCl_dualCl
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_3a.hex_ca.Thm_GlobalTheory_DiscreteSpectrumCM_injective_of_irreducible
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL Zc Zc.Cos
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PLocDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 2000000
namespace PositivityTheory.Rg.Rs.PLocDual
theorem _root_.solution {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N)
    (σ : GlobalTheory.CuspRep.SmIrr (GL (Fin N) k)) (f : σ.ρ.IntertwiningMap (prodIrr x hd)) (hf : f ≠ 0) :
    ∃ hd' : ∑ a, (x (Fin.rev a)).1 = N,
      ∃ g : (prodIrr (fun a => x (Fin.rev a)) hd').IntertwiningMap σ.ρ, Function.Surjective g := by
  have hA : GlobalTheory.Published.IrreducibleAdmissibleGL := GlobalTheory.CompanionTheory.BZCuspPair.irrAdm
  have hGK : GKLocal k := GlobalTheory.CompanionTheory.GKLocalProof.gkLocal hA
  have hinj : Function.Injective f := GlobalTheory.DiscreteSpectrumCM.injective_of_irreducible σ.irred f fun e =>
    hf (Representation.IntertwiningMap.ext e)
  obtain ⟨hd1, ⟨E1⟩⟩ := GlobalTheory.CompanionTheory.ContraProd.contra_prodIrr hA x hd
  have hs := contraMap_surjective σ.smooth (isSmooth_prodIrr x hd) f hinj
  obtain ⟨E2⟩ := GlobalTheory.CompanionTheory.ThetaW.comp_thetaW_equiv_contra hGK N σ.ρ σ.smooth σ.irred
  let q : (prodIrr (fun a => dualCl (x a)) hd1).IntertwiningMap (σ.ρ.comp (thetaW k N)) :=
    (E2.symm.toIntertwiningMap.comp (GlobalTheory.ContraRefl.contraMap f)).comp E1.symm.toIntertwiningMap
  have hq : Function.Surjective q :=
    E2.symm.toLinearEquiv.surjective.comp (hs.comp E1.symm.toLinearEquiv.surjective)
  obtain ⟨hd2, ⟨E3⟩⟩ := GlobalTheory.CompanionTheory.ThetaProd.prodIrr_comp_thetaW hA hGK (fun a => dualCl (x a)) hd1
  have e : (fun a => dualCl (dualCl (x (Fin.rev a)))) = fun a => x (Fin.rev a) :=
    funext fun a => GlobalTheory.CompanionTheory.Zcore.dualCl_dualCl hA _
  have hd' : ∑ a, (x (Fin.rev a)).1 = N := by
    rw [← hd]; exact Equiv.sum_comp Fin.revPerm (fun a => (x a).1)
  obtain ⟨E4⟩ := prodIrr_congr e hd2 hd'
  exact ⟨hd', ((untwist q).comp E3.symm.toIntertwiningMap).comp E4.symm.toIntertwiningMap,
    (hq.comp E3.symm.toLinearEquiv.surjective).comp E4.symm.toLinearEquiv.surjective⟩
end PositivityTheory.Rg.Rs.PLocDual
