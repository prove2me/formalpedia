-- Prove2me | solution 1 for GlobalTheory.Dict.Patch.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:04:48.682314+00:00
-- url     : https://prove2.me/submissions/f22c3669-14fb-49bb-9701-1bc3f7ea8b37

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticeDiagonalUnitaryPatchedStandard
import Theorems.hex_6f.hex_e0.Thm_GlobalTheory_Dict_Patch_exists_nat_coprime
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_Dict_Patch_int_congr
import Theorems.hex_5b.hex_0b.Thm_GlobalTheory_Dict_Patch_patch
import Theorems.hex_0b.hex_a3.Thm_GlobalTheory_Dict_Patch_moved
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_SW_Base_isIntegral_cc
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Patch
open GlobalTheory.SW.Base
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {n : ℕ}
namespace GlobalTheory.Dict.Patch
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n r M : ℕ) (𝔍 𝔞 : Ideal (𝓞 E)) (α : 𝓞 E), 0 < M → (M : 𝓞 E) ∈ 𝔍 → IsCoprime 𝔍 (conjI 𝔍) → α ≠ 0 → Ideal.span {α} = 𝔍 * 𝔞 → IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)}) → ∀ h : Matrix (Fin n) (Fin n) E, h = Matrix.diagonal (fun k : Fin n => if (k : ℕ) < r then 1 else cc (α : E) / (α : E)) → ccT h * h = 1 ∧ ∀ Λ ∈ Vset E n M, ∃ Λ' ∈ Vset E n M, ∃ Λ'' ∈ Vset E n 1, Moves h Λ Λ'' ∧ (𝔍 * conjI 𝔍) • Λ'' ≤ Λ' ∧ (𝔍 * conjI 𝔍) • Λ' ≤ Λ'' := by
  intro E _ _ _ n r M 𝔍 𝔞 α hM hMJ _ hα hsp hco h hh
  have hα' : (α : E) ≠ 0 := by exact_mod_cast hα
  have hcα : cc (α : E) ≠ 0 := by simpa [cc] using hα'
  set d : Fin n → E := fun k : Fin n => if (k : ℕ) < r then 1 else cc (α : E) / (α : E) with hdd
  have hcd : ∀ k, cc (d k) = if (k : ℕ) < r then 1 else (α : E) / cc (α : E) := fun k => by
    simp only [hdd]; split_ifs <;> simp [cc]
  have hd : ∀ k, cc (d k) * d k = 1 := fun k => by
    rw [hcd]; simp only [hdd]; split_ifs
    · simp
    · field_simp
  refine ⟨?_, ?_⟩
  · ext i j
    subst hh
    rw [Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [ccT, hd]
    · simp [ccT, Matrix.one_apply, hij, Matrix.diagonal_apply, Ne.symm hij, cc]
  rintro Λ ⟨hfg, hsd, s, hs, hsM, hΛS, hSΛ⟩
  obtain ⟨A, hA, hAsd, mA⟩ := moved d hd Λ hfg hsd
  have h𝔞 : 𝔞 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hsp
    exact hα hsp
  obtain ⟨a, ha0, haM, ha⟩ := exists_nat_coprime 𝔞 M h𝔞 hco
  have cnat : ∀ k : ℕ, IsIntegral ℤ (k : E) := fun k => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := E) (x := (k : ℤ))
  have q1 : ∀ j ∈ 𝔍, IsIntegral ℤ ((j : E) * a / α) := fun j hj => by
    have : j * a ∈ Ideal.span {α} := hsp ▸ Ideal.mul_mem_mul hj ha
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 this
    have e : (j : E) * a / α = z := by
      rw [div_eq_iff hα']; exact_mod_cast congrArg (fun u : 𝓞 E => (u : E)) hz.symm
    rw [e]; exact z.isIntegral_coe
  have q2 : ∀ j ∈ conjI 𝔍, IsIntegral ℤ ((j : E) * a / cc (α : E)) := fun j hj => by
    induction hj using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, e⟩ := hx
      have := isIntegral_cc (q1 b hb)
      rw [e]; simpa [cc] using this
    | zero => simpa using isIntegral_zero
    | add x y _ _ hx hy =>
      refine int_congr (hx.add hy) ?_
      push_cast; ring
    | smul c x _ hx =>
      refine int_congr (c.isIntegral_coe.mul hx) ?_
      rw [smul_eq_mul]; push_cast; ring
  have p1 : ∀ j ∈ 𝔍, ∀ k, IsIntegral ℤ ((j : E) * a * d k) := fun j hj k => by
    simp only [hdd]; split_ifs
    · rw [_root_.mul_one]; exact j.isIntegral_coe.mul (cnat a)
    · refine int_congr ((q1 j hj).mul (isIntegral_cc α.isIntegral_coe)) ?_
      ring
  have p2 : ∀ j ∈ conjI 𝔍, ∀ k, IsIntegral ℤ ((j : E) * a * cc (d k)) := fun j hj k => by
    rw [hcd]; split_ifs
    · rw [_root_.mul_one]; exact j.isIntegral_coe.mul (cnat a)
    · refine int_congr ((q2 j hj).mul α.isIntegral_coe) ?_
      ring
  have hMJ' : (M : 𝓞 E) ∈ conjI 𝔍 := Ideal.subset_span ⟨M, hMJ, by simp [cc]⟩
  have h1 : ∀ j ∈ 𝔍, ∀ v ∈ A, (j : E) • ((s * a : ℕ) : E) • v ∈ stdL E n := fun j hj v hv => by
    have := (mem_stdL _).1 (hΛS _ ((mA v).1 hv))
    refine (mem_stdL _).2 fun k => ?_
    refine int_congr ((p1 j hj k).mul (this k)) ?_
    simp only [Pi.smul_apply, smul_eq_mul]; push_cast
    linear_combination (-((j : E) * a * s * v k)) * hd k
  have h2 : ∀ j ∈ conjI 𝔍, ∀ v ∈ stdL E n, (j : E) • ((s * a : ℕ) : E) • v ∈ A := fun j hj v hv => by
    have := hSΛ (fun k => (j : E) * a * cc (d k) * v k)
      ((mem_stdL _).2 fun k => (p2 j hj k).mul ((mem_stdL _).1 hv k))
    rw [mA]
    convert this using 1
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have ht : 0 < s * a := Nat.mul_pos hs ha0
  obtain ⟨C, hC, c1, c2⟩ := patch ht (Nat.Coprime.mul_left hsM haM) 𝔍 (conjI 𝔍) hMJ hMJ' A hA hAsd h1 h2
  refine ⟨C, hC, A, ⟨hA, hAsd, M * (s * a), Nat.mul_pos hM ht, Nat.coprime_one_right _, fun v hv => ?_,
    fun v hv => ?_⟩, fun v => ?_, c1, c2⟩
  · rw [Nat.cast_mul, mul_smul]; simpa using h1 _ hMJ v hv
  · rw [Nat.cast_mul, mul_smul]; simpa using h2 _ hMJ' v hv
  · rw [mA, hh]
    have : (fun k => cc (d k) * (Matrix.diagonal d *ᵥ v) k) = v := by
      ext k; rw [Matrix.mulVec_diagonal, ← _root_.mul_assoc, hd, _root_.one_mul]
    rw [this]
end GlobalTheory.Dict.Patch
