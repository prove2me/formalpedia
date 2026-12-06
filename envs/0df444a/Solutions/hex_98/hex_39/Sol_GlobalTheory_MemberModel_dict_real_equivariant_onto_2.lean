-- Prove2me | solution 2 for GlobalTheory.MemberModel.dict_real_equivariant_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:44:52.288491+00:00
-- url     : https://prove2.me/submissions/8e38cdd4-849e-46ef-8e1a-9bce20eb01b2

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingRuleTranslateStable
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemberDictionaryFramesOrthonormalUnit
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_f4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFiniteAdelicElementMarkingComponent
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_77.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemLevelKOfSameMarkAndFrame
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlagDomainModelsExponentsLevelM
import Definitions.hex_13.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointsAllNormalisationsFamilyUnif
import Definitions.hex_1d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUniformisationIsComplexUniformisation
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArithmeticGroupCuspCentreLattice
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_b1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDictionaryByMarkingRule
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_1d.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_AdelLeftInvAndContinuous
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_MemberModel_frame_rmul_lact
import Theorems.hex_9d.hex_33.Thm_GlobalTheory_MemberModel_dict_eq_of_mark
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7c.hex_08.Thm_GlobalTheory_Member_exists_finite_mark
import Theorems.hex_f1.hex_49.Thm_GlobalTheory_Member_fr_orthonormal_unit
import Theorems.hex_ba.hex_47.Thm_GlobalTheory_Member_mark_move
import Theorems.hex_59.hex_12.Thm_GlobalTheory_UnitFrames_frame_mul_triangular_orthonormal
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.MemberModel
namespace GlobalTheory.MemberModel
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (V : HSp D) (r : ℕ) (C : Ctx Xo c σ V r), C.OK → ∀ dict, C.IsDict dict → (∀ g, ∀ h ∈ GinfC V, ∃ γ' ∈ (C.M.X (dict g).1).Γ, dict (g * h) = ⟨(dict g).1, lact γ' (rmul (dict g).2 (archMat V C.th C.hr (fun k => C.fr 1 k) h (dict g).1))⟩) ∧ ∀ k, ∀ x ∈ (C.M.X k).dom, ∃ g, ∃ γ ∈ (C.M.X k).Γ, ∃ b ∈ Bor (C.M.X k).Ψ r, dict g = ⟨k, rmul (lact γ x) b⟩ := by
  intro D H Dw l Xo c σ V r C hC dict hd
  refine ⟨fun g h hh => ?_, fun k x hx => ?_⟩
  · obtain ⟨γ, hm, he⟩ := hd.1 g
    have hm2 := (GlobalTheory.Member.mark_move D H Dw l Xo c σ V r C hC g _ γ hm).2.2.1 h hh
    obtain ⟨δ, hδ, e⟩ := dict_eq_of_mark D H Dw l Xo c σ V r C hC dict hd (g * h) _ γ hm2
    refine ⟨δ, hδ, ?_⟩
    rw [e, ← mul_assoc, (GlobalTheory.Member.fr_orthonormal_unit D H Dw l Xo c σ V r C hC (γ * g) _).2.2.2.2.2.1 h, ← he]
  · obtain ⟨x₀, b, hb, ho, hx₀⟩ := (GlobalTheory.UnitFrames.frame_mul_triangular_orthonormal D.host.E r
      (C.M.X k).p0 (C.M.X k).Ψ (C.M.X k).Gm (C.M.X k).Gm_herm).1 x hx
    obtain ⟨u, hu, hux⟩ := (GlobalTheory.Member.fr_orthonormal_unit D H Dw l Xo c σ V r C hC 1 k).2.2.2.2.2.2 x₀ ho
    obtain ⟨f, hf, hm⟩ := GlobalTheory.Member.exists_finite_mark D H Dw l Xo c σ V r C hC k
    have hm2 := (GlobalTheory.Member.mark_move D H Dw l Xo c σ V r C hC f k 1 hm).2.2.1 u hu
    obtain ⟨δ, hδ, e⟩ := dict_eq_of_mark D H Dw l Xo c σ V r C hC dict hd (f * u) k 1 hm2
    refine ⟨f * u, δ, hδ, b, hb, ?_⟩
    rw [e, one_mul, ← (GlobalTheory.UnitarySplit.real_finite_split D V).2.1 u hu f hf,
      (GlobalTheory.Member.fr_orthonormal_unit D H Dw l Xo c σ V r C hC u k).2.2.2.2.1 f hf, hux, hx₀, frame_rmul_lact]
end GlobalTheory.MemberModel
