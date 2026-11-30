-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.d_pv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:47.656117+00:00
-- url     : https://prove2.me/submissions/03bfbf3e-155b-4ced-a784-dce19f450fac

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul
import Theorems.hex_b9.hex_f0.Thm_GlobalTheory_EtC_CupSpec_pv_eq
import Theorems.hex_f2.hex_98.Thm_P2M_GlobalTheory_EtC_CupSpec_pv___left_df65c3a70c19
import Theorems.hex_ae.hex_f2.Thm_P2M_GlobalTheory_EtC_CupSpec_pv___right_87e7e4bdc4d4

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
theorem _root_.solution {n₁ m₁ : ℤ} (hn : n + 1 = n₁) (hm : m + 1 = m₁) (a : Cochain ((chains R).obj E) I n)
    (b : Cochain ((chains R).obj E) J m) (w w' : ℤ) (hw : w + 1 = w') (p r : ℕ) (y : Sx E p U) (z : Sx E r U)
    (h : (-(p : ℤ) + n) + (-(r : ℤ) + m) = w) :
    Sec.map (K.d w w') (pv μ a b w p r y z) =
      (pv μ (δ n n₁ a) b w' p r y z - sg n₁ • bdL (pv μ a b w') p r y z) +
        sg (-(p : ℤ) + n) • (pv μ a (δ m m₁ b) w' p r y z - sg m₁ • bdR (pv μ a b w') p r y z) := by
  subst hw
  rw [pv_eq μ a b w p r y z _ _ rfl rfl h, μ.leibniz, pv_δ_left μ hn a b _ p r y z _ _ _ rfl rfl rfl,
    pv_δ_right μ hm a b _ p r y z _ _ _ rfl rfl rfl, sg_smul]
end GlobalTheory.EtC.CupSpec
