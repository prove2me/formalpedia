-- Prove2me | solution 1 for GlobalTheory.MarkDet.exists_finCong_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:12:35.124603+00:00
-- url     : https://prove2.me/submissions/7680fa80-6e7a-4cce-916e-7a909fef2928

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_4b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneAddSubOne
import Theorems.hex_d1.hex_03.Thm_GlobalTheory_MarkDet_det_sub_one_of_cong
import Theorems.hex_37.hex_39.Thm_GlobalTheory_MarkDet_finCong_of_marks
import Theorems.hex_b1.hex_d9.Thm_GlobalTheory_MarkDet_gLat_eq_of_finCong
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MarkDet
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix
open GlobalTheory.CompRat
set_option maxHeartbeats 800000
namespace GlobalTheory.MarkDet
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (V : HSp D) (r : ℕ) (C : Ctx Xo c σ V r), C.OK → ∀ h h' γ γ' k, C.Mark h k γ → C.Mark h' k γ' → ∃ u : GA D V, gLat V u = latHat V ∧ FinCong V l.M u ∧ finHom V (γ' * h') = finHom V (γ * h) * finHom V u ∧ ∃ w ∈ GlobalTheory.AdLat.hat1 D.host.F (Set.range (algebraMap (𝓞 D.host.E) D.host.E)), ((Matrix.GeneralLinearGroup.det (finHom V (u)) : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ) : (Af D.host.F ⊗[D.host.F] D.host.E)) - 1 = (l.M : ℕ) • w := by
  intro D H Dw l Xo c σ V r C hC h h' γ γ' k hm hm'
  obtain rfl : V.rank = r := C.hr
  obtain ⟨-, hΛ, hk⟩ := hm
  obtain ⟨-, hΛ', hk'⟩ := hm'
  have hL : (C.M.X k).Λ = latG V (γ * h) := SetLike.ext' (hΛ.trans (Set.image_id _))
  have hL' : (C.M.X k).Λ = latG V (γ' * h') := SetLike.ext' (hΛ'.trans (Set.image_id _))
  have hu : FinCong V l.M ((γ * h)⁻¹ * (γ' * h')) := by
    refine finCong_of_marks l V _ _ (hL.symm.trans hL') fun a ha => ?_
    rw [← hC.iota.emb.2, ← Submodule.map_top, ← Submodule.map_smul''] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    obtain ⟨w, hw, e⟩ := hk b hb
    obtain ⟨w', hw', e'⟩ := hk' b hb
    exact ⟨_, w, hw, w', hw', e, e'⟩
  refine ⟨_, gLat_eq_of_finCong hu, hu, by rw [← map_mul, mul_inv_cancel_left], ?_⟩
  obtain ⟨h1, -, h3, h4, -⟩ := latHat_eq_hat_and_gram D V
  unfold FinCong at hu
  rw [h1] at hu
  exact det_sub_one_of_cong D.host.F (latC V) h3 h4 l.M (by have := l.three_le; omega) _ hu
end GlobalTheory.MarkDet
