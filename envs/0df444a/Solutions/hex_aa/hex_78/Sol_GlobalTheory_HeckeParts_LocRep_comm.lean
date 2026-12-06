-- Prove2me | solution 1 for GlobalTheory.HeckeParts.LocRep.comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:43:31.840235+00:00
-- url     : https://prove2.me/submissions/c5ccad3c-ca3c-41c9-9f36-c39c6010c8bf

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_91.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomain
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModel
import Definitions.hex_7b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermitiStatement
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_HeckeParts_exists_locRep
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_96.hex_a0.Thm_GlobalTheory_HeckeParts_dcOp_comm_of_commute
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Bridge Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeParts
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {L : LevDat D.host.E ℂ V.rank}
namespace GlobalTheory.HeckeParts
namespace LocRep
theorem _root_.solution (hβ : IsBaseFrame V β Λ N) {P P' : Pl D.host.E} (hP : OffLevel L N P) {x y : GA D V}
    {A B : Finset (GA D V)} (h : LocRep (levG V β L) P x A) (h' : LocRep (levG V β L) P' y B) {F : GA D V → ℂ}
    (hF : RInv (levG V β L) F) : heckeLin V A (heckeLin V B F) = heckeLin V B (heckeLin V A F) := by
  obtain ⟨⟨e, he, hx, hA⟩, hd⟩ := h
  obtain ⟨⟨e', he', -, hB⟩, hd'⟩ := h'
  obtain ⟨hf, hc, -, -, hor⟩ := (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 P e _ (Or.inl ⟨he, rfl⟩)
  rcases hor P' e' _ (Or.inl ⟨he', rfl⟩) with h0 | ⟨h1, -⟩
  · exact dcOp_comm_of_commute (fun a ha b hb => ((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).1 _ hf hc).2.2 _ a b h0 (hA a ha) (hB b hb)) F
  · obtain ⟨A', ⟨e'', he'', -, hA'⟩, dA'⟩ := (exists_locRep hβ hP he hx).2
    obtain rfl := idem_unique V he he''
    refine (comm_card hβ hP he hA (fun b hb => ?_) hA' hd hd' dA' hF).1
    have := hB b hb
    unfold SuppAt at this ⊢
    rwa [h1] at this
end LocRep
end GlobalTheory.HeckeParts
