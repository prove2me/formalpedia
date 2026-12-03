-- Prove2me | solution 1 for Formalism.MainNotions.N.KDim.low_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:51:12.16562+00:00
-- url     : https://prove2.me/submissions/f9e235d0-42ed-4de1-b10f-55f6669c7f01

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Theorems.hex_09.hex_63.Thm_Formalism_MainNotions_N_KDim_filV_mono
import Theorems.hex_d4.hex_9c.Thm_Formalism_MainNotions_N_KDim_exists_low_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KDim
open Formalism.MainNotions.N.KHf
open Classical
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)
namespace Formalism.MainNotions.N.KDim
theorem _root_.solution (τ : K →ₐ[Qp] LL) (hfin : FiniteDimensional LL ↥(DdRE PD ρ τ)) :
    ∃ lo : ℤ, lo ≤ 0 ∧ ∀ a, a ≤ lo → FildR PD ρ τ a = DdRE PD ρ τ := by
  let b := Module.finBasis LL ↥(DdRE PD ρ τ)
  obtain ⟨lo, hlo, hs⟩ := exists_low_finset PD (LL := LL)
    (Finset.univ.image (fun j => ((b j : ↥(DdRE PD ρ τ)) : TensorProduct Qp V BdR)))
  refine ⟨lo, hlo, fun a ha => ?_⟩
  have hb : ∀ j, ((b j : ↥(DdRE PD ρ τ)) : TensorProduct Qp V BdR) ∈ FilV PD (LL := LL) a := fun j =>
    filV_mono PD ha (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  unfold FildR
  apply inf_eq_left.mpr
  intro y hy
  have hspan : Submodule.span LL (Set.range b) ≤ (FilV PD (LL := LL) a).comap (DdRE PD ρ τ).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hb j
  rw [b.span_eq] at hspan
  exact hspan (Submodule.mem_top (x := (⟨y, hy⟩ : ↥(DdRE PD ρ τ))))
end Formalism.MainNotions.N.KDim
