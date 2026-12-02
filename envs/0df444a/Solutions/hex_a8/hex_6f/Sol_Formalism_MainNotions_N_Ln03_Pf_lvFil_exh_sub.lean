-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvFil_exh_sub
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:20:00.094089+00:00
-- url     : https://prove2.me/submissions/fccf3263-4f4f-484c-afd5-2c5f8f5288a1

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
theorem _root_.solution (ℓ : Submodule LL (V ⊗[Qp] B)) [FiniteDimensional LL ℓ] :
    ∃ lo : ℤ, ∀ x ∈ ℓ, ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) lo  := by
  have hle : ∀ a : ℤ, FilV PD (LL := LL) (V := V) (a + 1) ≤ FilV PD (LL := LL) (V := V) a := by
    intro a
    unfold FilV
    rintro _ ⟨y, rfl⟩
    refine ⟨AlgebraTensorModule.map (LinearMap.id : V →ₗ[LL] V)
      (Submodule.inclusion (show (PD.Fil (a + 1)).restrictScalars Qp ≤ (PD.Fil a).restrictScalars Qp from PD.Fil_anti a)) y, ?_⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hanti : Antitone (FilV PD (LL := LL) (V := V)) := antitone_int_of_succ_le hle
  have hexh : ∀ y : V ⊗[Qp] BdR, ∃ a : ℤ, y ∈ FilV PD (LL := LL) (V := V) a := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | tmul v x =>
      obtain ⟨a, ha⟩ := PD.Fil_exh x
      refine ⟨a, ?_⟩
      unfold FilV
      exact ⟨v ⊗ₜ[Qp] (⟨x, ha⟩ : (PD.Fil a).restrictScalars Qp), by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨min a b, Submodule.add_mem _ (hanti (min_le_left a b) ha) (hanti (min_le_right a b) hb)⟩
  let bs := Module.finBasis LL ℓ
  choose a ha using fun i => hexh (ιV PD (LL := LL) (V := V) (bs i : V ⊗[Qp] B))
  refine ⟨-(∑ i, |a i|), ?_⟩
  intro x hx
  have hx'' : x = ∑ i, (bs.repr ⟨x, hx⟩ i) • (bs i : V ⊗[Qp] B) := by
    have h2 : ((⟨x, hx⟩ : ℓ) : V ⊗[Qp] B) = ((∑ i, (bs.repr ⟨x, hx⟩ i) • bs i : ℓ) : V ⊗[Qp] B) := by
      rw [bs.sum_repr]
    rw [Submodule.coe_sum] at h2
    simpa only [Submodule.coe_smul] using h2
  rw [hx'', map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hlo : -(∑ j, |a j|) ≤ a i := by
    have h1 : |a i| ≤ ∑ j, |a j| := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    have h2 := neg_abs_le (a i)
    linarith
  exact hanti hlo (ha i)

