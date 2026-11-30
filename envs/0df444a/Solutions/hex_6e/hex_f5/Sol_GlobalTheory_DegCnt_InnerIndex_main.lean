-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:02:54.843966+00:00
-- url     : https://prove2.me/submissions/aa2fe5d5-7947-4fad-8ed0-8a578533bce1

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
import Theorems.hex_b3.hex_94.Thm_GlobalTheory_DegCnt_InnerIndex_core
import Theorems.hex_7b.hex_31.Thm_GlobalTheory_DegCnt_InnerIndex_flag_rad
import Theorems.hex_8a.hex_bf.Thm_GlobalTheory_DegCnt_InnerIndex_finrank_Xa_le
import Theorems.hex_5e.hex_66.Thm_GlobalTheory_DegCnt_FrameCramer_Dl_swap
import Theorems.hex_40.hex_16.Thm_GlobalTheory_DegCnt_Kill_Dj_ne
import Theorems.hex_b5.hex_33.Thm_GlobalTheory_DegCnt_Kill_X_le
import Theorems.hex_f0.hex_fa.Thm_GlobalTheory_DegCnt_Kill_Xa_le
import Theorems.hex_05.hex_c3.Thm_GlobalTheory_DegCnt_Kill_c_ne
import Theorems.hex_3c.hex_c1.Thm_GlobalTheory_DegCnt_Kill_iso_Xa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → (idx (latL N.F N.F' Λ) (lamOne N.F N.F' Λ) : ℝ) * cardB N.F N.F' Λ = delBar N.F N.F' Λ ∧ idx (latL N.F' N.F Λ) (lamOne N.F N.F' Λ) = idx (latL N.F N.F' Λ) (lamOne N.F N.F' Λ) ∧ lamOne N.F N.F' Λ ≤ latL N.F N.F' Λ ⊓ latL N.F' N.F Λ ∧ idx (latL N.F N.F' Λ ⊓ latL N.F' N.F Λ) (lamOne N.F N.F' Λ) ≤ cardB N.F N.F' Λ ∧ GenBy (latL N.F N.F' Λ) (lamOne N.F N.F' Λ) N.j := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ _ hT
  have s' : ∀ a : Fin r, N.j ≤ a.val → ∃ c : K, N.F'.e a.castSucc = c • N.F.e a.castSucc :=
    fun a ha => ⟨N.c, N.same a.castSucc ha⟩
  have s : ∀ a : Fin r, N.j ≤ a.val → ∃ c : K, N.F.e a.castSucc = c • N.F'.e a.castSucc :=
    fun a ha => ⟨N.c⁻¹, by rw [N.same a.castSucc ha, smul_smul, inv_mul_cancel₀ (Kill.c_ne N), one_smul]⟩
  have hD' : Dl N.F' N.F N.j (N.j_le.trans (Nat.le_succ r)) ≠ 0 := by
    rw [FrameCramer.Dl_swap]
    exact star_ne_zero.2 (Kill.Dj_ne N)
  have hY : N.F.X = N.F.Xa N.j ⊔ N.F.X ⊓ N.F'.X := by
    refine le_antisymm (fun x hx => ?_) (sup_le (Kill.Xa_le _ _) inf_le_left)
    obtain ⟨y, hy, i, hi, hi', rfl⟩ := Kill.X_le N.F N.F' N.j s x hx
    exact Submodule.add_mem_sup hy ⟨hi, hi'⟩
  obtain ⟨h1, h2, h3, h4, t, h5, h6⟩ := core H (Λ := Λ) (fun _ hx _ hy => Kill.iso_Xa N.F hx hy)
    (fun _ hx _ hy => Kill.iso_Xa N.F' hx hy) (flag_rad N.F N.F' N.j_le (Kill.Dj_ne N) s)
    (flag_rad N.F' N.F N.j_le hD' s') hK hT.1.1 hY (M := lamI N.F N.F' Λ) (L := latL N.F N.F' Λ)
    (L' := latL N.F' N.F Λ) (Λ₁ := lamOne N.F N.F' Λ) (A := latA0 N.F N.F' Λ) (A' := latA0 N.F' N.F Λ)
    rfl rfl (by rw [latL, uPerp, sup_comm N.F'.X]; rfl) rfl rfl (by rw [latA0, II, inf_comm N.F'.X]; rfl)
  exact ⟨h1, h2, h3, h4, t, h5.trans (finrank_Xa_le N.F N.j_le), h6⟩
end GlobalTheory.DegCnt.InnerIndex
