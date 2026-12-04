-- Prove2me | solution 1 for GlobalTheory.Per.DcrisExact.mapVB_mem_FilCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:46.210789+00:00
-- url     : https://prove2.me/submissions/75cfad46-3088-4331-af36-b45a4df683e2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisStrictHodgeFiltrationUnramifiedStatement
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_11.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineDcris
import Theorems.hex_96.hex_02.Thm_GlobalTheory_Per_DcrisExact_mapVB_mem_Dcris
import Theorems.hex_e0.hex_04.Thm_P2M_GlobalTheory_Per_DcrisExact__V_mapVB_1b6fe987700d
import Theorems.hex_bf.hex_68.Thm_GlobalTheory_Per_DcrisExact_map_mem_FilV
import Theorems.hex_92.hex_ca.Thm_GlobalTheory_JumpDescent_map_mem_FilV
import Theorems.hex_13.hex_c7.Thm_GlobalTheory_Per_CrisStrict_map_mem_FilV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DcrisExact
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {W : Type} [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
namespace GlobalTheory.Per.DcrisExact
theorem _root_.solution (ρ : Representation LL G V) (σ : Representation LL G W) (f : V →ₗ[LL] W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) (a : ℤ) {x : V ⊗[Qp] B} (hx : x ∈ FilCris PD ρ a) :
    Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL f x ∈ FilCris PD σ a := by
  refine ⟨mapVB_mem_Dcris PD ρ σ f hf hx.1, ?_⟩
  show ιV PD (LL := LL) (V := W) (Formalism.MainNotions.RamifiedCoefficientChains.mapVB (B := B) LL f x) ∈ FilV PD (LL := LL) (V := W) a
  rw [ιV_mapVB]
  exact map_mem_FilV PD f a hx.2
end GlobalTheory.Per.DcrisExact
