-- Prove2me | solution 1 for GlobalTheory.GoodPos.line_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:28.752608+00:00
-- url     : https://prove2.me/submissions/9e7ce649-b5c8-4729-ac09-db35b78bf08b

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_d3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmulColMul
import Theorems.hex_b7.hex_bb.Thm_GlobalTheory_GoodPos_inU_inv
import Theorems.hex_17.hex_c7.Thm_GlobalTheory_GoodPos_patch
import Theorems.hex_54.hex_60.Thm_GlobalTheory_GoodPos_inv_same
import Theorems.hex_a3.hex_c4.Thm_GlobalTheory_GoodPos_line_coord
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_GoodPos_line_gen
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_GoodPos_orth_line
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3b.hex_26.Thm_GlobalTheory_FinPl_AeUnit_eventually_incA_mul_mem_intAt
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_59.hex_7c.Thm_GlobalTheory_LatAlmostStd_eventually_latV_iff
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.GoodPos
variable {D : D7}
namespace GlobalTheory.GoodPos
theorem _root_.solution {X T L : HSp D} (o : OrthDec X T L) {ζ : Fin L.rank → D.host.E} (hζ : IsLineVec L ζ) {Λ : Lat X}
    (hΛ : Submodule.IsLattice D.host.E Λ) (ΛT : Lat T) (P : Pl D → Prop)
    (h : ∀ x, ¬ P x → ∃ ΛL : Lat L, IsSelfDualC L ΛL ∧ OrthAt o Λ ΛT ΛL x) :
    ∃ μ : (AE D)ˣ, ∀ x, ¬ P x → ∀ a ∈ idAt D (· = x),
      a • ratV (vecB o ζ) ∈ latV X Λ (· = x) ↔ ((μ⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x) := by
  have h1 : ∀ x, ∃ u : (AE D)ˣ, ¬ P x → ∀ a ∈ idAt D (· = x),
      a • ratV (vecB o ζ) ∈ latV X Λ (· = x) ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x) := fun x => by
    by_cases hx : P x
    · exact ⟨1, fun h' => absurd hx h'⟩
    · obtain ⟨ΛL, hL, ho⟩ := h x hx
      obtain ⟨e, he, hg⟩ := line_gen hζ hL.1 x
      exact ⟨inU e he, fun _ a ha => by rw [← orth_line o ho, hg a ha, inU_inv]⟩
  choose u hu using h1
  have hz : vecB o ζ ≠ 0 := fun h0 => by
    obtain ⟨i₀, -, hi⟩ := line_coord hζ
    have : o.qB *ᵥ vecB o ζ = ζ := by rw [vecB, mulVec_mulVec, o.qB_iB, one_mulVec]
    rw [h0, mulVec_zero] at this
    exact hi (congrFun this i₀).symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hz
  have hev : ∀ᶠ x : Pl D in cofinite, ∀ a ∈ idAt D (· = x),
      a • ratV (vecB o ζ) ∈ latV X Λ (· = x) ↔ a ∈ intAt D (· = x) := by
    filter_upwards [GlobalTheory.LatAlmostStd.eventually_latV_iff D X Λ hΛ,
      eventually_all.2 fun i => AeUnit.eventually_incA_mul_mem_intAt D (vecB o ζ i),
      AeUnit.eventually_incA_mul_mem_intAt D (vecB o ζ i₀)⁻¹] with x h1 h2 h3 a _
    rw [h1]
    refine ⟨fun H => ?_, fun H i => ?_⟩
    · have := h3 _ (H i₀)
      change incA D (vecB o ζ i₀)⁻¹ * (a * incA D (vecB o ζ i₀)) ∈ _ at this
      rwa [mul_comm a, ← mul_assoc, ← RingHom.map_mul, inv_mul_cancel₀ hi₀, RingHom.map_one, one_mul] at this
    · change a * incA D (vecB o ζ i) ∈ _
      rw [mul_comm]; exact h2 i a H
  have hfin := eventually_cofinite.1 hev
  obtain ⟨μ, m1, m2⟩ := patch hfin.toFinset u 1
  refine ⟨μ, fun x hx a ha => ?_⟩
  by_cases hS : x ∈ hfin.toFinset
  · rw [inv_same (m1 x hS) a ha]; exact hu x hx a ha
  · rw [inv_same (m2 x hS) a ha, inv_one, Units.val_one, one_mul]
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hS
    exact hS a ha
end GlobalTheory.GoodPos
