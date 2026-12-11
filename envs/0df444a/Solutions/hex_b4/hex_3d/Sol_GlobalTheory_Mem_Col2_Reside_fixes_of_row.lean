-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.fixes_of_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:02:01.920476+00:00
-- url     : https://prove2.me/submissions/65001366-e4e2-487d-9f27-1eadf3bf3301

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_1e.hex_f5.Thm_GlobalTheory_Mem_Col2_Reside_sig_sig
import Theorems.hex_ab.hex_41.Thm_GlobalTheory_Mem_Col2_Reside_mem_dual
import Theorems.hex_47.hex_00.Thm_GlobalTheory_Mem_Col2_Reside_fT_of_last
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_29.hex_a2.Thm_Formalism_L2_Col_rll_inv_entry
import Theorems.hex_43.hex_fb.Thm_Formalism_L2_Col_rll_sigV_incl
import Theorems.hex_31.hex_2b.Thm_Formalism_L2_Col_rll_sigV_mem
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual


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
theorem _root_.solution (hq : ∀ m : M, (⟨ιv (star pE), rll_incl_int v (cO E π)⟩ : 𝒪v) • m = 0) {g : GL (Fin n) Rv}
    (hU : g ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F))
    (hg : g ∈ stabGL (baseDualV hc n ST v)) (h1 : rowLocalCondition n π v g) (h2 : rowLocalCondition n π v g⁻¹) :
    g ∈ stabFun (baseDualV hc n ST v) fT := by
  refine ⟨hg, fun x => ?_⟩
  have hx := (mem_dual hc n v h x.1).1 x.2
  have h0 : fT (⟨(g : Matrix (Fin n) (Fin n) Rv) *ᵥ x.1, (hg x.1).1 x.2⟩ - x) = 0 := by
    refine fT_of_last hc n v h fT hL hq _ ?_
    have e : ((g : Matrix (Fin n) (Fin n) Rv) *ᵥ x.1 - x.1) = ((g : Matrix (Fin n) (Fin n) Rv) - 1) *ᵥ x.1 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    show ((g : Matrix (Fin n) (Fin n) Rv) *ᵥ x.1 - x.1) (lastIdx n) ∈ 𝒪v
    rw [e]
    show ∑ j, ((g : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j - (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j) * x.1 j ∈ 𝒪v
    refine sum_mem fun j _ => ?_
    by_cases hj : j = lastIdx n
    · subst hj
      obtain ⟨s, hs, e1⟩ := h2.2 (lastIdx n)
      have e2 : ((g⁻¹ : GL (Fin n) Rv) : Matrix (Fin n) (Fin n) Rv) (lastIdx n) (lastIdx n) =
          sigR hc.sig (v.adicCompletion F) ((g : Matrix (Fin n) (Fin n) Rv) (lastIdx n) (lastIdx n)) := rll_inv_entry hc n v hU _ _
      rw [e2, Matrix.one_apply_eq] at e1
      have e3 := congrArg (sigR hc.sig (v.adicCompletion F)) e1
      rw [map_sub, sig_sig, map_one, map_mul, rll_sigV_incl] at e3
      rw [Matrix.one_apply_eq, e3, mul_right_comm, mul_comm]
      exact mul_mem (rll_sigV_mem hc v hs) hx.2
    · exact mul_mem (sub_mem (h1.1 _ _) (by rw [Matrix.one_apply_ne (Ne.symm hj)]; exact zero_mem _)) (hx.1 j hj)
  rw [map_sub, sub_eq_zero] at h0
  exact h0
end GlobalTheory.Mem.Col2.Reside
