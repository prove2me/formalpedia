-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.fT_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T13:18:40.843541+00:00
-- url     : https://prove2.me/submissions/31bfab99-1d0b-41c4-8f0d-03d9c62c8094

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_ab.hex_41.Thm_GlobalTheory_Mem_Col2_Reside_mem_dual
import Theorems.hex_a9.hex_e6.Thm_GlobalTheory_Mem_Col2_Reside_mem_base
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution (c : 𝒪v) (hcM : ∀ m : M, c • m = 0) (x : baseDualV hc n ST v) (s : Rv) (hs : ιv (star pE) * s ∈ 𝒪v)
    (e : x.1 (lastIdx n) = c.1 * s) : fT x = 0 := by
  have ht : (Pi.single (lastIdx n) s : Fin n → Rv) ∈ baseDualV hc n ST v := by
    rw [mem_dual hc n v h]
    exact ⟨fun i hi => by rw [Pi.single_eq_of_ne hi]; exact zero_mem _, by rw [Pi.single_eq_same]; exact hs⟩
  let t : baseDualV hc n ST v := ⟨_, ht⟩
  have hx := (mem_dual hc n v h x.1).1 x.2
  have hy : fT (x - c • t) = 0 := by
    refine hL _ ((mem_base n v h _).2 ⟨fun i hi => ?_, ?_⟩)
    · show x.1 i - c.1 * (Pi.single (lastIdx n) s : Fin n → Rv) i ∈ 𝒪v
      rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hx.1 i hi
    · show ιv pE⁻¹ * (x.1 (lastIdx n) - c.1 * (Pi.single (lastIdx n) s : Fin n → Rv) (lastIdx n)) ∈ 𝒪v
      rw [Pi.single_eq_same, e, sub_self, mul_zero]
      exact zero_mem _
  have e2 : fT x = fT (x - c • t) + c • fT t := by rw [← map_smul, ← map_add, sub_add_cancel]
  rw [e2, hy, hcM, add_zero]
end GlobalTheory.Mem.Col2.Reside
