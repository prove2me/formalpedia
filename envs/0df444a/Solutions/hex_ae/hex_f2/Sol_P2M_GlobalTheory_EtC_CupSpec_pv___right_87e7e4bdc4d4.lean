-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_CupSpec_pv___right_87e7e4bdc4d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:06.169551+00:00
-- url     : https://prove2.me/submissions/d8a94cbb-4ce6-4858-99b1-239fa1d4aa60

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul
import Theorems.hex_b9.hex_f0.Thm_GlobalTheory_EtC_CupSpec_pv_eq
import Theorems.hex_cf.hex_fa.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
import Theorems.hex_5a.hex_73.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9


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
theorem _root_.solution {m₁ : ℤ} (hm : m + 1 = m₁) (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m)
    (w : ℤ) (p r : ℕ) (y : Sx E p U) (z : Sx E r U) (s t t' : ℤ) (hs : -(p : ℤ) + n = s)
    (ht : -(r : ℤ) + m = t) (ht' : t + 1 = t') (h : s + t' = w) :
    μ.mul U s t' w h (ev a p s hs U y) (Sec.map (J.d t t') (ev b r t ht U z)) =
      pv μ a (δ m m₁ b) w p r y z - sg m₁ • bdR (pv μ a b w) p r y z := by
  rw [pv_eq μ a _ w p r y z s t' hs (by omega) h]
  cases r with
  | zero => rw [ev_δ_zero hm b U t t' ht, bdR, smul_zero, sub_zero]
  | succ r =>
    rw [ev_δ_succ hm b U r t t' ht, bdR, map_add, sg_smul, map_zsmul, map_sum, eq_sub_iff_add_eq]
    refine congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_zsmul, pv_eq μ a b w p r y _ s t' hs (by omega) h]
end GlobalTheory.EtC.CupSpec
