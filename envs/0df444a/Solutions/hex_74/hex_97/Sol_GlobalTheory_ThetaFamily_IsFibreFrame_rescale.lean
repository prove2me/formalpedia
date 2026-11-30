-- Prove2me | solution 1 for GlobalTheory.ThetaFamily.IsFibreFrame.rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:27.511792+00:00
-- url     : https://prove2.me/submissions/82e9e9bb-1a4c-4ca0-94e0-847d2c3be633

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
import Theorems.hex_e9.hex_a7.Thm_GlobalTheory_ThetaFamily_exists_sec_const_mul
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Topology
open Filter
open GlobalTheory GlobalTheory.ThetaFamily
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G}
variable {y : Sp ℂ ⟶ S} {e : (Fin g → ℂ) → (Sp ℂ ⟶ G.left)} {θ θ' : (Fin g → ℂ) → ℂ} {fr : L.L.ι → (Fin g → ℂ) → ℂ}
namespace GlobalTheory.ThetaFamily
namespace IsFibreFrame
theorem _root_.solution (h : IsFibreFrame L y e θ fr) {ρ : (Fin g → ℂ) → ℂ} (hd : Differentiable ℂ ρ)
    (h0 : ∀ z, ρ z ≠ 0) (hρ : ∀ z, ρ z * θ z = θ' z) :
    IsFibreFrame L y e θ' (fun j z => fr j z * (ρ 0 * (ρ z)⁻¹)) := by
  obtain ⟨h1, h2, h3, h4, s, h5⟩ := h
  refine ⟨fun j => (h1 j).mul ((differentiable_const _).mul (hd.inv h0)).differentiableOn,
    fun j z hz => mul_ne_zero (h2 j z hz) (mul_ne_zero (h0 _) (inv_ne_zero (h0 _))),
    fun j j' z hz => by simp only [h3 j j' z hz, _root_.mul_assoc],
    fun j hj => by simp only [mul_inv_cancel₀ (h0 0), _root_.mul_one, h4 j hj], ?_⟩
  obtain ⟨t, ht⟩ := exists_sec_const_mul (pullback.snd G.hom y) s (ρ 0)
  refine ⟨t, fun j z x x1 x2 hz => ?_⟩
  have hz' : ⊤ ≤ (x ≫ pullback.fst G.hom y) ⁻¹ᵁ L.L.U j := by rw [x1]; exact hz
  rw [ht (fun _ => j) x x2 (fun p hp => mem_pull.2 (hz' hp)), h5 j z x x1 x2 hz, ← hρ]
  have := h0 z
  field_simp
end IsFibreFrame
end GlobalTheory.ThetaFamily
