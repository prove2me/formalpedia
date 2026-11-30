-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.mult_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:06:38.147147+00:00
-- url     : https://prove2.me/submissions/6a4799fd-0398-4f71-a4cc-cb09a092fa2e

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Theorems.hex_5b.hex_22.Thm_Formalism_MainNotions_N_K_TBa_fildR_anti
import Theorems.hex_79.hex_29.Thm_Formalism_MainNotions_N_K_TBa_fd_fildR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  (ρ : Representation LL G V)
variable [FiniteDimensional LL ↥(DdR PD ρ)]
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution (τ : K →ₐ[Qp] LL) (a : ℤ) (h : IsJumpV PD ρ τ a) : 0 < multV PD ρ τ a := by
  haveI := fd_fildR PD ρ τ a
  have h1 : FildR PD ρ τ (a + 1) < FildR PD ρ τ a := lt_of_le_of_ne (fildR_anti PD ρ τ a) h
  have h2 := Submodule.finrank_lt_finrank_of_lt h1
  unfold multV
  omega
end Formalism.MainNotions.N.K.TBa
