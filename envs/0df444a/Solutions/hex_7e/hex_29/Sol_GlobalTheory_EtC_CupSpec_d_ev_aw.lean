-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.d_ev_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:45.312164+00:00
-- url     : https://prove2.me/submissions/7cdeb872-8fb8-4732-9d7d-18d4d8d46149

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_06.hex_17.Thm_GlobalTheory_EtC_CupSpec_sg_add
import Theorems.hex_ca.hex_6b.Thm_GlobalTheory_EtC_CupSpec_sg_neg
import Theorems.hex_6b.hex_4d.Thm_GlobalTheory_EtC_CupSpec_sg_one
import Theorems.hex_c5.hex_b1.Thm_GlobalTheory_EtC_CupSpec_sg_sq
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_EtC_CupSpec_ev_aw
import Theorems.hex_84.hex_6e.Thm_GlobalTheory_EtC_CupSpec_d_pv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {k n₁ m₁ k₁ : ℤ} {hk : n + m = k} (hn : n + 1 = n₁) (hm : m + 1 = m₁) (hk₁ : k + 1 = k₁)
    {a : Cochain ((chains R).obj E) I n} {b : Cochain ((chains R).obj E) J m} {c : Cochain ((chains R).obj E) K k}
    {c₁ c₂ : Cochain ((chains R).obj E) K k₁} {e₁ : n₁ + m = k₁} {e₂ : n + m₁ = k₁} (hc : μ.IsAW hk a b c)
    (h₁ : μ.IsAW e₁ (δ n n₁ a) b c₁) (h₂ : μ.IsAW e₂ a (δ m m₁ b) c₂) (N : ℕ) (w w' : ℤ) (h : -(N : ℤ) + k = w)
    (h' : -(N : ℤ) + k₁ = w') (x : Sx E N U) :
    Sec.map (K.d w w') (ev c N w h U x) + sg k₁ • rem μ a b w' x = ev c₁ N w' h' U x + sg n • ev c₂ N w' h' U x := by
  rw [ev_aw μ hc, ev_aw μ h₁, ev_aw μ h₂, rem, Sec.map, map_sum, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨p, r⟩ hq
  have hN : p + r = N := by simpa using hq
  dsimp only
  have hd := d_pv μ hn hm a b w w' (by omega) p r (cl x 0 p) (cl x p r) (by omega)
  rw [Sec.map] at hd
  rw [map_zsmul, hd]
  clear hd
  subst hn hm hk hk₁
  have e : sg ((m + 1) * p) = sg (m * p) * sg p := by rw [add_mul, one_mul, sg_add]
  rw [e]
  simp only [sg_add, sg_neg, sg_one]
  have q1 := sg_sq m
  have q2 := sg_sq n
  have q3 := sg_sq p
  generalize sg m = α at *
  generalize sg n = β at *
  generalize sg p = γ at *
  generalize sg (m * p) = ε at *
  match_scalars
  · ring
  · linear_combination (-(β * ε)) * q1
  · ring
  · ring
end GlobalTheory.EtC.CupSpec
