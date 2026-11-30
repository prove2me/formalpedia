-- Prove2me | solution 1 for GlobalTheory.PBFc.d_xv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:11:17.058431+00:00
-- url     : https://prove2.me/submissions/4b05bc51-fba4-4a3f-b224-57b25ceff58c

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
import Theorems.hex_e6.hex_fd.Thm_GlobalTheory_PBFc_xv_eq
import Theorems.hex_d1.hex_54.Thm_P2M_GlobalTheory_PBFc_xv___left_f3b13436dad5
import Theorems.hex_8b.hex_4c.Thm_P2M_GlobalTheory_PBFc_xv___right_cf165f22daba
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
variable {E B : Spc} {U : Scheme.{0}} {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}
namespace GlobalTheory.PBFc
theorem _root_.solution {n₁ m₁ : ℤ} (hn : n + 1 = n₁) (hm : m + 1 = m₁) (α : Cochain ((chains R).obj E) I n)
    (z : Cochain ((chains R).obj B) J m) (w w' : ℤ) (hw : w + 1 = w') (p r : ℕ) (x : Sx E p U) (v : Sx B r U)
    (h : (-(p : ℤ) + n) + (-(r : ℤ) + m) = w) :
    Sec.map (K.d w w') (xv μ α z w p r x v) =
      (xv μ (δ n n₁ α) z w' p r x v - sg n₁ • bisimplexFunctionBoundaryFirst (xv μ α z w') p r x v) +
        sg (-(p : ℤ) + n) • (xv μ α (δ m m₁ z) w' p r x v - sg m₁ • bisimplexFunctionBoundarySecond (xv μ α z w') p r x v) := by
  subst hw
  rw [xv_eq μ α z w p r x v _ _ rfl rfl h, μ.leibniz, xv_δ_left μ hn α z _ p r x v _ _ _ rfl rfl rfl,
    xv_δ_right μ hm α z _ p r x v _ _ _ rfl rfl rfl, sg_smul]
end GlobalTheory.PBFc
