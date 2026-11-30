-- Prove2me | solution 1 for GlobalTheory.VacuumFrameCompare.local_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:00:59.900465+00:00
-- url     : https://prove2.me/submissions/ac114ac8-c5a2-47df-a515-696a6bb9c056

import Mathlib
import Definitions.hex_5a.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VacuumCharacterDeterminant
import Definitions.hex_cb.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GammaMembershipConditions
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_f6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOfOrth
import Theorems.hex_4d.hex_fe.Thm_GlobalTheory_VacuumFrameCompare_cut_val
import Theorems.hex_a3.hex_c9.Thm_GlobalTheory_VacuumFrameCompare_cut_inv
import Theorems.hex_34.hex_95.Thm_GlobalTheory_VacuumFrameCompare_cut_eq_one
import Theorems.hex_7a.hex_68.Thm_GlobalTheory_VacuumFrameCompare_cut_supp
import Theorems.hex_88.hex_58.Thm_GlobalTheory_VacuumFrameCompare_cut_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fb.hex_f7.Thm_GlobalTheory_PlaceModelSum_isSplitIdem_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open GlobalTheory.Ker GlobalTheory.IndefiniteRowSideFullHecke Filter Topology
open scoped TensorProduct ComplexConjugate ComplexOrder Classical ENNReal
open GlobalTheory GlobalTheory.VacuumFrameCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VacuumFrameCompare
theorem _root_.solution {χ : (AE D)ˣ →* Circle} (h : RealPointEmbeddings.UnramInert χ) {x : (AE D)ˣ}
    (hi : finPart D (x : AE D) ∈ intAE D) (hi' : finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D)
    (hs : ∀ e, IsSplitIdem D e → e * (x : AE D) = e) {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
    (hε : IsPlaceIdem D v ε) (hid : algebraMap (AF D.host.F) (AE D) ε * algebraMap (AF D.host.F) (AE D) ε =
      algebraMap (AF D.host.F) (AE D) ε) : χ (cut _ hid x) = 1 := by
  by_cases hsp : ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε
  · obtain ⟨e, he, h3⟩ := hsp
    rw [cut_eq_one hid h3 x (hs e he) (hs _ (GlobalTheory.PlaceModelSum.isSplitIdem_cA he)), map_one]
  · refine h ε ⟨⟨v, hε⟩, hsp⟩ _ (cut_supp hid x) ?_ ?_
    · rw [cut_val]; exact cut_int hε hi
    · rw [cut_inv]; exact cut_int hε hi'
end GlobalTheory.VacuumFrameCompare
