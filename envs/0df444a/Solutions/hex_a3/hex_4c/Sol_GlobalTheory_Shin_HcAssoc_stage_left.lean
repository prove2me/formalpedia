-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.stage_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:37:06.409446+00:00
-- url     : https://prove2.me/submissions/3fbcf7e8-c96f-40f8-a73e-b5e9fc0ff915

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_be.hex_36.Thm_GlobalTheory_Shin_HcAssoc_hcT_conj
import Theorems.hex_26.hex_f8.Thm_GlobalTheory_Shin_HcAssoc_hcT_sum
import Theorems.hex_67.hex_8b.Thm_GlobalTheory_Shin_HcAssoc_hcT_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution [Fintype F] {m c n : ℕ} (hn : n = m + c) (k : ℂ) (φ Fm : GL (Fin m) F → ℂ)
    (γ : GL (Fin c) F → ℂ) (hF : ∀ u, Fm u = k * ∑ h : GL (Fin m) F, φ (h⁻¹ * u * h)) (x : GL (Fin n) F) :
    hcT m c (fun u v => Fm u * γ v) n x =
      k * (Nat.card (GL (Fin m) F) : ℂ) * hcT m c (fun u v => φ u * γ v) n x := by
  have e : (fun (u : GL (Fin m) F) (v : GL (Fin c) F) => Fm u * γ v) =
      fun u v => ∑ h : GL (Fin m) F, k * (φ (h⁻¹ * u * h) * γ ((1 : GL (Fin c) F)⁻¹ * v * 1)) := by
    funext u v
    rw [hF]
    simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [e, hcT_sum]
  rw [Finset.sum_congr rfl fun h _ =>
    (show hcT m c (fun u v => k * (φ (h⁻¹ * u * h) * γ ((1 : GL (Fin c) F)⁻¹ * v * 1))) n x =
      k * hcT m c (fun u v => φ u * γ v) n x from
      (hcT_smul k _ x).trans (congrArg _ (hcT_conj hn (fun u v => φ u * γ v) h 1 x)))]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring
end GlobalTheory.Shin.HcAssoc
