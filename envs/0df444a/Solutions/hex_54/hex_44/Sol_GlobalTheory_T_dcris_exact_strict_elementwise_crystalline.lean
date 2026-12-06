-- Prove2me | solution 1 for GlobalTheory.T.dcris_exact_strict_elementwise_crystalline
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:27:21.526872+00:00
-- url     : https://prove2.me/submissions/9a789ceb-be32-454d-8091-57382ea1038a

import Mathlib
import Definitions.hex_64.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisExactStrictElementwiseCrystalline
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_6d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisExactStrictElementwiseCrystallineStatement
import Theorems.hex_98.hex_e7.Thm_GlobalTheory_Per_CrysSubQuot_crys_sub_quot
import Theorems.hex_56.hex_54.Thm_GlobalTheory_Per_DcrisExact_mapVB_act
import Theorems.hex_b0.hex_fb.Thm_GlobalTheory_Per_DcrisExact_mapVB_eq_rTensor
import Theorems.hex_96.hex_02.Thm_GlobalTheory_Per_DcrisExact_mapVB_mem_Dcris
import Theorems.hex_6a.hex_a8.Thm_GlobalTheory_Per_DcrisExact_mapVB_mem_FilCris
import Theorems.hex_06.hex_4f.Thm_GlobalTheory_Per_DdREqDcris_map_Dcris_eq_DdR
import Theorems.hex_cb.hex_37.Thm_GlobalTheory_T_dcris_strict_hodgeFiltration_unramified
import Theorems.hex_f1.hex_e1.Thm_P2M_GlobalTheory_Per_DcrisExact_mem_Dcris__5cde72b8e938
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.Per.DcrisExact
open GlobalTheory.Per.DcrisExact
theorem exactStrict (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (hT : LocTied l P AI)
    (K LL : FinExt l) : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict (P.PD K) ↥LL.1 := by
  intro hb V₀ _ _ _ _ _ ρ₀ V₁ _ _ _ _ _ ρ₁ V₂ _ _ _ _ _ ρ₂ ι π hι hπ hinj hsurj hex hc₀ hc₁ hc₂
  have hE : Function.Exact (ι.restrictScalars ℚ_[l]) (π.restrictScalars ℚ_[l]) := by
    rw [LinearMap.exact_iff]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.restrictScalars_apply]
    have := congrArg (fun S : Submodule ↥LL.1 V₁ => x ∈ S) hex
    simpa using this
  have hexT := rTensor_exact P.R.B (f := ι.restrictScalars ℚ_[l]) (g := π.restrictScalars ℚ_[l]) hE hsurj
  have hinjT : Function.Injective ((ι.restrictScalars ℚ_[l]).rTensor P.R.B) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hinj
  have hS := GlobalTheory.T.dcris_strict_hodgeFiltration_unramified l P AI hT K LL hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ hx
    apply hinjT
    rw [← mapVB_eq_rTensor, hx, map_zero]
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mapVB_mem_Dcris _ ρ₀ ρ₁ ι hι hx, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, mapVB_eq_rTensor, mapVB_eq_rTensor,
        ← LinearMap.rTensor_comp_apply]
      have : (π.restrictScalars ℚ_[l]).comp (ι.restrictScalars ℚ_[l]) = 0 := by
        ext v
        exact hE.apply_apply_eq_zero v
      rw [this, LinearMap.rTensor_zero, LinearMap.zero_apply]
    · rintro y ⟨hy, hk⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, mapVB_eq_rTensor] at hk
      obtain ⟨x, hx⟩ := (hexT y).mp hk
      rw [← mapVB_eq_rTensor] at hx
      refine ⟨x, ?_, hx⟩
      have hy' := (mem_Dcris' _ ρ₁ y).1 hy
      rw [SetLike.mem_coe, mem_Dcris']
      intro g
      apply hinjT
      rw [← mapVB_eq_rTensor, ← mapVB_eq_rTensor, mapVB_act _ ρ₀ ρ₁ ι hι, hx, hy' g]
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact mapVB_mem_Dcris _ ρ₁ ρ₂ π hπ hx
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := ((GlobalTheory.Per.CrysSubQuot.crys_sub_quot l P AI hT K LL V₁ ρ₁ V₂ ρ₂ π hπ).2
        hsurj hc₁).2 y hy
      exact ⟨x, hx, hxy⟩
  · intro a
    refine ⟨(hS V₁ ρ₁ V₂ ρ₂ π hπ).1 hsurj hc₁ a, ?_⟩
    apply le_antisymm
    · intro x hx
      exact ⟨hx.1, mapVB_mem_FilCris _ ρ₀ ρ₁ ι hι a hx⟩
    · rintro x ⟨hx, hf⟩
      exact (hS V₀ ρ₀ V₁ ρ₁ ι hι).2 hinj a x hx hf
end GlobalTheory.Per.DcrisExact
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.Per.DcrisExact
theorem fontaine_dcris : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm11 D := by
  intro D l _ K LL
  refine ⟨exactStrict l (D.loc l) (D.locA l) (D.locT l) K LL, ?_, ?_⟩
  · intro V₀ _ _ _ _ _ ρ₀ V₁ _ _ _ _ _ ρ₁ V₂ _ _ _ _ _ ρ₂ ι π hι hπ hinj hsurj _ hc₁
    exact ⟨(GlobalTheory.Per.CrysSubQuot.crys_sub_quot l (D.loc l) (D.locA l) (D.locT l) K LL V₀ ρ₀ V₁ ρ₁ ι hι).1
        hinj hc₁,
      ((GlobalTheory.Per.CrysSubQuot.crys_sub_quot l (D.loc l) (D.locA l) (D.locT l) K LL V₁ ρ₁ V₂ ρ₂ π hπ).2
        hsurj hc₁).1⟩
  · intro hb V _ _ _ _ _ ρ hc
    exact GlobalTheory.Per.DdREqDcris.map_Dcris_eq_DdR l (D.loc l) (D.locA l) (D.locT l) K LL hb V ρ hc
end GlobalTheory.Per.DcrisExact
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.ramifiedCoefficientChains_adm11 : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm11 D := by
  first | exact @GlobalTheory.Per.DcrisExact.fontaine_dcris | exact GlobalTheory.Per.DcrisExact.fontaine_dcris | (intros; apply GlobalTheory.Per.DcrisExact.fontaine_dcris <;> assumption)
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory
theorem dcris_exact_strict_elementwise : ∀ D : D7, Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D := by
  intro D l _ K LL
  have hA := (GlobalTheory.T.ramifiedCoefficientChains_adm11 D l K LL).1
  intro hbij V₀ V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ₀ ρ₁ ρ₂ ι π _ _ _ _ _ _ _ _ _ hιe hπe hinj hsurj
    hker c₀ c₁ c₂
  obtain ⟨h1, h2, h3, h4⟩ :=
    hA hbij V₀ ρ₀ V₁ ρ₁ V₂ ρ₂ ι π hιe hπe hinj hsurj hker.symm c₀ c₁ c₂
  refine ⟨h1, ?_, h3, fun a => (h4 a).1, ?_⟩
  · intro x hx hπx
    exact Submodule.mem_map.mp (h2.ge ⟨hx, hπx⟩)
  · intro a y hy hyF
    exact (h4 a).2.ge ⟨hy, hyF⟩
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D := by
  first | exact @GlobalTheory.dcris_exact_strict_elementwise | exact GlobalTheory.dcris_exact_strict_elementwise | (intros; apply GlobalTheory.dcris_exact_strict_elementwise <;> assumption)
