-- Prove2me | solution 1 for GlobalTheory.TwistTie.congOne_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:07:40.875662+00:00
-- url     : https://prove2.me/submissions/87bdbfc3-aeba-4c98-8b36-f47d3601a826

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DetSubMemOfConj
import Definitions.hex_96.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdealStatement
import Definitions.hex_b4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsometryAgreeing
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FunctionFieldAlgClosedLevel
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentWeight
import Definitions.hex_5a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryOfTraceEq
import Definitions.hex_6b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOneStatement
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Theorems.hex_5a.hex_b0.Thm_GlobalTheory_TwistTie_gLat_one
import Theorems.hex_fe.hex_15.Thm_GlobalTheory_TwistTie_sub_eq_nsmul_of_split
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_a8.hex_95.Thm_GlobalTheory_AdLat_cap_fv_add
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_AdLat_cap_fv_nsmul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_7a.hex_fe.Thm_GlobalTheory_CharFin_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_8d.hex_ef.Thm_GlobalTheory_CharRead_det_cong_one
import Theorems.hex_07.hex_fb.Thm_GlobalTheory_CharRead_finCong_of_marks
import Theorems.hex_82.hex_82.Thm_GlobalTheory_CharacterFunction_natCast_mem_half
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_b5.hex_10.Thm_GlobalTheory_IdeleParts_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_df.hex_15.Thm_GlobalTheory_KS_InvHom_inv_one
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top
import Theorems.hex_e9.hex_56.Thm_GlobalTheory_LevelGroupTest_natCast_mem_half
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_58.hex_ee.Thm_GlobalTheory_MarkCoset_latG_spec
import Theorems.hex_37.hex_39.Thm_GlobalTheory_MarkDet_finCong_of_marks
import Theorems.hex_8c.hex_72.Thm_GlobalTheory_Member_AALev_gLat_one
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_ObjRigid_exists_eq_nsmul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_be.hex_cb.Thm_GlobalTheory_ShortMove_exists_eq_nsmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_37.hex_bd.Thm_GlobalTheory_T_completedLattice_eq_adelicCompletion_and_gram
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwistTie
open GlobalTheory.Member GlobalTheory.CharacterFunction
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000
namespace GlobalTheory.TwistTie
theorem _root_.solution (V : HSp D) (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)) (hio : LatEmb V io)
    {l l₂ : Level H} {p : ℕ} {I : Ideal (𝓞 D.host.E)} (hM : l₂.M = l.M * p) (hcop : p.Coprime l.M)
    (hMb : l₂.Mb = l.Mb * I) (s : Dw.La →ₗ[𝓞 D.host.E] Dw.La)
    (hs : ∀ a, s a - a ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)) (u : GA D V) (hu : gLat V u = latHat V)
    (h : ∀ a ∈ Mfr l₂ • (⊤ : Submodule (𝓞 D.host.E) Dw.La), ∃ w ∈ latGHat V 1,
      (finHom V u).1.mulVec (finVec V (io a)) - finVec V (io (s a)) = l₂.M • w) :
    CongOne l.M (Matrix.GeneralLinearGroup.det (finHom V u)) := by
  have hκ : latGHat V u = latGHat V 1 := by unfold latGHat; rw [hu, gLat_one]
  have hlat : latG V 1 = latG V u := by unfold latG; rw [hu, gLat_one]
  have hmem : ∀ a, finVec V (io a) ∈ latGHat V 1 := fun a =>
    ((GlobalTheory.MarkCoset.latG_spec D V 1).1 _).1 (hio.2 ▸ LinearMap.mem_range_self io a)
  have hadd : ∀ x y, finVec V (x + y) = finVec V x + finVec V y := GlobalTheory.AdLat.cap_fv_add D.host.F
  have hsm : ∀ (n : ℕ) x, finVec V (n • x) = n • finVec V x := GlobalTheory.AdLat.cap_fv_nsmul D.host.F
  have hpI : (p : 𝓞 D.host.E) ∈ I.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) := by
    have := Ideal.mem_map_of_mem (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) (natCast_mem_half hM hMb)
    rwa [map_natCast] at this
  obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hc : FinCong V l.M (1⁻¹ * u) := by
    refine GlobalTheory.CharRead.finCong_of_marks l V io hio 1 u hlat (fun a => finVec V (io a)) (fun a _ => ⟨0, zero_mem _, by
      rw [map_one, Units.val_one, Matrix.one_mulVec, smul_zero, sub_self]⟩) fun a ha => ?_
    have hb : α • a ∈ Mfr l • (⊤ : Submodule (𝓞 D.host.E) Dw.La) := zsmul_mem ha α
    have hsplit : a = p • (α • a) + l.M • (β • a) := by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ α, mul_comm _ β, hαβ, one_smul]
    generalize α • a = b at hb hsplit
    generalize β • a = e at hsplit
    have hb₂ : p • b ∈ Mfr l₂ • (⊤ : Submodule (𝓞 D.host.E) Dw.La) := by
      rw [Mfr, hMb, Ideal.map_mul, mul_comm, Submodule.mul_smul, ← Nat.cast_smul_eq_nsmul (𝓞 D.host.E)]
      exact Submodule.smul_mem_smul hpI hb
    obtain ⟨w, hw, ew⟩ := h _ hb₂
    obtain ⟨z, hz⟩ := GlobalTheory.ShortMove.exists_eq_nsmul l (hs (p • b))
      (sub_mem (GlobalTheory.LevStab.map_mem_smul_top _ s (nsmul_mem hb p)) (nsmul_mem hb p))
    have hue : (finHom V u).1 *ᵥ finVec V (io e) ∈ latGHat V 1 :=
      hκ ▸ ((GlobalTheory.MarkCoset.latG_spec D V u).2 _).2 ⟨_, hmem e, rfl⟩
    refine ⟨finVec V (io e) - (finHom V u).1 *ᵥ finVec V (io e) - finVec V (io z) - p • w,
      hκ ▸ sub_mem (sub_mem (sub_mem (hmem e) hue) (hmem z)) (nsmul_mem hw p), ?_⟩
    rw [sub_eq_iff_eq_add'.1 hz, hM] at ew
    exact sub_eq_nsmul_of_split (fun x => finVec V (io x)) (finHom V u).1.mulVecLin.toAddMonoidHom
      (fun x y => by rw [map_add, hadd]) (fun n x => by rw [map_nsmul, hsm]) hsplit ew
  rw [inv_one, one_mul] at hc
  obtain ⟨k1, -, k3, k4, -⟩ := GlobalTheory.T.completedLattice_eq_adelicCompletion_and_gram D V
  obtain ⟨w, hw, e⟩ := GlobalTheory.CharRead.det_cong_one D.host.F (latC V) k3 k4 l.M (by have := l.three_le; omega)
    (finHom V u).1 (by rw [← k1]; exact hc)
  exact ⟨w, GlobalTheory.IdeleParts.integralFiniteAdeles_eq_adelicCompletion_integers D ▸ hw, e⟩
end GlobalTheory.TwistTie
