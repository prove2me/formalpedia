-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.filVB_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:58.540596+00:00
-- url     : https://prove2.me/submissions/baf0504c-5876-4aa3-853b-d3ac104e3bc0

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_39.hex_8c.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filB_anti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option linter.unusedVariables false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
section Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
end Ser
section Cnt
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
end Cnt
section Quo
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
end Quo
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
section Fil
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
private theorem tmul_mem_FilV_of_mem_Fil (a : ℤ) (x : V) {y : BdR} (hy : y ∈ PD.Fil a) :
    x ⊗ₜ[Qp] y ∈ Formalism.WeaklyAdmissibleFiltrations.FilV PD (LL := LL) (V := V) a := by
  refine LinearMap.mem_range.mpr ⟨x ⊗ₜ[Qp] (⟨y, hy⟩ : (PD.Fil a).restrictScalars Qp), ?_⟩
  rw [AlgebraTensorModule.map_tmul]
  rfl
end Fil
end Formalism.MainNotions.N.Ln34.CrystallineExponents
end
end

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution : Antitone (FilV PD (LL := LL) (V := V)) := by
  intro a b hab z hz
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
  clear hz
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul x y =>
    rw [AlgebraTensorModule.map_tmul]
    exact tmul_mem_FilV_of_mem_Fil PD a _ (filB_anti PD hab y.2)
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
end Formalism.MainNotions.N.Ln34.CrystallineExponents
