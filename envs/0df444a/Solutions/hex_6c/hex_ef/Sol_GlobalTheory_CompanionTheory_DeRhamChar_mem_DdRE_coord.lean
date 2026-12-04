-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DeRhamChar.mem_DdRE_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:20:45.37012+00:00
-- url     : https://prove2.me/submissions/f10400e3-b512-43c2-bf1a-2eb35467d551

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_75.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneNotMemFilOne
import Theorems.hex_26.hex_f1.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_actVdR
import Theorems.hex_da.hex_7a.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_mulVdR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_b4.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_injective
import Theorems.hex_23.hex_04.Thm_GlobalTheory_CompanionTheory_DeRhamChar_ev_smul
import Theorems.hex_be.hex_03.Thm_GlobalTheory_CompanionTheory_DeRhamChar_mem_DdRE_iff
import Theorems.hex_39.hex_4e.Thm_GlobalTheory_CompanionTheory_DeRhamChar_mem_DdR_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeRhamChar
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cmp.JumpDict GlobalTheory.Cmp.SmallJumps
open scoped Classical
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL Om : Type} [Field LL] [Algebra Qp LL] [Field Om] [Algebra Qp Om] [Algebra Om BdR]
    [IsScalarTower Qp Om BdR]
    (act : G →* (Om ≃ₐ[Qp] Om))
variable [FiniteDimensional Qp LL] [Algebra.IsSeparable Qp LL] [IsAlgClosed Om]
namespace GlobalTheory.CompanionTheory.DeRhamChar
theorem _root_.solution (hact : ∀ g x, PD.actdR g (algebraMap Om BdR x) = algebraMap Om BdR (act g x))
    {ρ : Representation LL G (Fin 1 → LL)} {χ : G →* LLˣ}
    (hρ : ∀ g v, ρ g v = ((χ g : LLˣ) : LL) • v) (τ : K →ₐ[Qp] LL) (z : (Fin 1 → LL) ⊗[Qp] BdR) :
    z ∈ DdRE PD ρ τ ↔ IsInv PD act χ (fun σ => ev σ z) ∧ IsE (τ := τ) (Om := Om) (BdR := BdR) (fun σ => ev σ z) := by
  rw [mem_DdRE_iff, mem_DdR_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun g σ => ?_, fun c σ => ?_⟩
    · rw [← ev_actVdR PD act hact hρ, h1]
    · rw [← ev_mulVdR, h2, ev_smul]
  · rintro ⟨h1, h2⟩
    refine ⟨fun g => ev_injective (Om := Om) fun σ => ?_, fun c => ev_injective (Om := Om) fun σ => ?_⟩
    · rw [ev_actVdR PD act hact hρ]; exact h1 g σ
    · rw [ev_mulVdR, ev_smul]; exact h2 c σ
end GlobalTheory.CompanionTheory.DeRhamChar
