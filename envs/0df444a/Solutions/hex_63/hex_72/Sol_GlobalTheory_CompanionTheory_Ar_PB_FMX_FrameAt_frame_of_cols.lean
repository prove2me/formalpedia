-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.frame_of_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:15:50.15437+00:00
-- url     : https://prove2.me/submissions/f7209c54-a44e-432d-9051-613a41b0a669

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_2a.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_det_mem
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_mul_entry_mem
import Theorems.hex_82.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_exists_left_inv
import Theorems.hex_49.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_isFrameAt_matrix_comb
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_PB_colFrame_mul
import Theorems.hex_a9.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_colFrame_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type}
    [AddCommGroup E] [Module Ω E] {κ : Type} {x : κ → Ω} {L : Lat ξ E} {r n m : ℕ} {φ : Fin n → Module.Dual Ω E}
    (hg : IsTwistGen ξ x L m φ) {q : Cpt ξ} {c : κ} (hc : InChart ξ x c q) {b e : Fin r → E}
    (hb : L.IsFrameAt b q) (he : LinearIndependent Ω e)
    (hs : Submodule.span Ω (Set.range e) = Submodule.span Ω (Set.range b)) {T : Matrix (Fin r) (Fin r) Ω}
    (hT : ColFac (regAt ξ q) (Matrix.of (fun j a => φ j (e a)) * T) (x c ^ m)) :
    L.IsFrameAt (colFrame e T) q := by
  obtain ⟨U, U', hU, hU', hUU, hAT⟩ := hT
  have hX : x c ^ m ≠ 0 := pow_ne_zero _ hc.1
  have hbmem : ∀ k, b k ∈ Submodule.span Ω (Set.range e) := fun k => hs ▸ Submodule.subset_span ⟨k, rfl⟩
  have hemem : ∀ k, e k ∈ Submodule.span Ω (Set.range b) := fun k => hs ▸ Submodule.subset_span ⟨k, rfl⟩
  choose f hf using fun k => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hbmem k)
  choose g hg' using fun k => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hemem k)
  let P : Matrix (Fin r) (Fin r) Ω := Matrix.of fun l k => f k l
  let Q : Matrix (Fin r) (Fin r) Ω := Matrix.of fun l k => g k l
  have hbP : colFrame e P = b := funext hf
  have heQ : colFrame b Q = e := funext hg'
  have hPQ : P * Q = 1 := by
    have h1 : colFrame e (P * Q) = colFrame e (1 : Matrix (Fin r) (Fin r) Ω) := by rw [colFrame_mul, hbP, heQ, colFrame_one]
    ext a k
    have h2 := Fintype.linearIndependent_iff.1 he (fun a => (P * Q) a k - (1 : Matrix (Fin r) (Fin r) Ω) a k)
      (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 (congrFun h1 k)) a
    exact sub_eq_zero.1 h2
  let M := Q * T
  have hTM : T = P * M := by
    show T = P * (Q * T)
    rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hframe : colFrame e T = colFrame b M := by rw [hTM, colFrame_mul, hbP]
  let C : Matrix (Fin n) (Fin r) Ω := Matrix.of fun j k => φ j (b k) / x c ^ m
  have hbL : ∀ k, b k ∈ L q := fun k => by rw [hb.2]; exact Submodule.subset_span ⟨k, rfl⟩
  have hC : ∀ j k, C j k ∈ regAt ξ q := fun j k => hg.1 j q c hc (b k) (hbL k)
  have hAP : (Matrix.of (fun j a => φ j (e a))) * P = (x c ^ m) • C := by
    ext j k
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    show ∑ l, φ j (e l) * f k l = x c ^ m * (φ j (b k) / x c ^ m)
    rw [mul_div_cancel₀ _ hX, ← hf k, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]
  choose G hGr hGC using fun a => exists_left_inv hg hc hb a
  let Gm : Matrix (Fin r) (Fin n) Ω := Matrix.of G
  have hGC' : Gm * C = 1 := by
    ext a k
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hGC a k
  have hCM : C * M = U := by
    have h1 : (x c ^ m) • (C * M) = (x c ^ m) • U := by
      rw [← Matrix.smul_mul, ← hAP, Matrix.mul_assoc, ← hTM, hAT]
    exact smul_right_injective _ hX h1
  have hMU : M = Gm * U := by rw [← hCM, ← Matrix.mul_assoc, hGC', Matrix.one_mul]
  have hMreg : ∀ a k, M a k ∈ regAt ξ q := fun a k => by
    rw [hMU]
    exact mul_entry_mem _ hGr hU a k
  have hDreg : ∀ a k, (U' * C) a k ∈ regAt ξ q := mul_entry_mem _ hU' hC
  have hdet : (U' * C).det * M.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_assoc, hCM, hUU, Matrix.det_one]
  have hu : unitAt ξ q M.det := by
    refine ⟨fun h0 => ?_, det_mem _ _ hMreg, ?_⟩
    · rw [h0, mul_zero] at hdet
      exact zero_ne_one hdet
    · rw [← eq_inv_of_mul_eq_one_left hdet]
      exact det_mem _ _ hDreg
  rw [hframe]
  exact isFrameAt_matrix_comb X Ω ξ E L r b q M hb hMreg hu
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
