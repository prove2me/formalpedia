-- Prove2me | solution 1 for GlobalTheory.AdTh.GenConst.exists_root_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:46:27.788511+00:00
-- url     : https://prove2.me/submissions/e1730354-9150-4734-87d0-e16fa842adf6

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReadingEqThP
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_0d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIsNabUncond
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticFibreDescriptionUniqueStatement
import Definitions.hex_d5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelOneThetaNeZeroOnIdealHalfLatticeStatement
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowGeneratorEqConstMulVacuumTheta
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_03.hex_39.Thm_GlobalTheory_Dict_DualMark_dual_marking
import Theorems.hex_a1.hex_15.Thm_GlobalTheory_Dict_MarkLift_modN_of_mem_bar
import Theorems.hex_c8.hex_e6.Thm_GlobalTheory_Dict_MarkLift_modN_of_mem_half
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_70.hex_58.Thm_GlobalTheory_LevelFibre_level_split
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_T_exists_levelOne_theta_ne_zero_on_ideal_half_lattice
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.GenConst
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped ComplexConjugate Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ}
variable {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
namespace GlobalTheory.AdTh.GenConst
theorem _root_.solution {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r}
    (hs : IsSympl X bas) {w : E} {L : Lt E r} (hL : SelfD X L) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    {mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hmk : IsMark l L mk) {n N : ℕ}
    {Y : (Fin n → LevQ Dw l) → Matrix (Fin n) (Fin r) E} (hY : IsRoots l L mk N Y) {ϑ : (Fin g → ℂ) → ℂ}
    (h : IsTheta1 X bas idx w x L ϑ) (h0 : ϑ ≠ 0) : ∃ q, ∀ b, ϑ (pv X idx x (Y q b)) ≠ 0 := by
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  have hM0 : (l.M : E) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨-, -, h1, h2, -⟩ := DualMark.dual_marking E H Dw l r X L mk _ hL hmk (Complex.isPrimitiveRoot_exp l.M hM.ne')
  obtain ⟨u, hu, hne⟩ := GlobalTheory.T.exists_levelOne_theta_ne_zero_on_ideal_half_lattice E r X g bas idx hs w L hL x hx (Mfr l) l.M (le_trans (by norm_num) l.three_le)
    (by rw [h1, h2]) ϑ h h0
  obtain ⟨a, ha, t, ht, rfl⟩ := hmk.surj u hu
  refine ⟨fun _ => Submodule.Quotient.mk a, fun b hb => hne ?_⟩
  obtain ⟨⟨a', ha', hq, hy⟩, -⟩ := hY (fun _ => Submodule.Quotient.mk a) b
  obtain ⟨s, hs', s', hs'', hss⟩ := LevelFibre.level_split l
  obtain ⟨b₁, -, hb₁⟩ := MarkLift.modN_of_mem_half l hs' (Submodule.sub_mem _ ha' ha)
  obtain ⟨b₂, hb₂⟩ := MarkLift.modN_of_mem_bar l hs'' ((Submodule.Quotient.eq _).1 hq)
  have e₀ : mk a' = mk a + l.M • mk (b₁ + b₂) := by
    rw [← map_nsmul, smul_add, ← hb₁, ← hb₂, ← add_smul, hss, one_smul, ← map_add, add_sub_cancel]
  set y := Y (fun _ => Submodule.Quotient.mk a) b
  have hv : y - (l.M : E)⁻¹ • mk a' + mk (b₁ + b₂) - t ∈ L := L.sub_mem (L.add_mem hy (hmk.mem _)) ht
  have e₁ : (l.M : E)⁻¹ • (mk a + l.M • t) + (y - (l.M : E)⁻¹ • mk a' + mk (b₁ + b₂) - t) = y := by
    rw [e₀, smul_add, smul_add, ← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E, inv_smul_smul₀ hM0,
      inv_smul_smul₀ hM0]
    abel
  have e₂ := congrFun (h.2 _ hv) (pv X idx x ((l.M : E)⁻¹ • (mk a + l.M • t)))
  have hadd : ∀ u v, pv X idx x u + pv X idx x v = pv X idx x (u + v) := fun u v => by
    rw [pv, pv, pv, per_add]; rfl
  rw [← e₂, Pi.smul_apply, fock, hadd, e₁, hb, mul_zero, smul_zero]
end GlobalTheory.AdTh.GenConst
