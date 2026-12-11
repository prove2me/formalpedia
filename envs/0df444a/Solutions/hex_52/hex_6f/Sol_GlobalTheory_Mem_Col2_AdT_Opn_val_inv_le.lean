-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.Opn.val_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T04:58:27.797313+00:00
-- url     : https://prove2.me/submissions/5b46f4d5-61b5-432b-866e-f481ad124906

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrime
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.Opn
open scoped TensorProduct
open Filter Topology
namespace GlobalTheory.Mem.Col2.AdT.Opn
theorem _root_.solution {K Γ : Type} [CommRing K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) K) (h : (1 + X) * (1 + Y) = 1) (ε : Γ) (hε : ε < 1) (hY : ∀ a b, w (Y a b) ≤ ε) (a b : Fin n) :
    w (X a b) ≤ ε := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n)) (fun p => w (X p.1 p.2)) ⟨(a, b), Finset.mem_univ _⟩
  refine (hp (a, b) (Finset.mem_univ _)).trans ?_
  have e : X = -Y - X * Y := by
    have : X = (1 + X) * (1 + Y) - 1 - Y - X * Y := by noncomm_ring
    rw [h] at this
    exact this.trans (by noncomm_ring)
  have e2 : X p.1 p.2 = -Y p.1 p.2 - ∑ l, X p.1 l * Y l p.2 := by
    conv_lhs => rw [e]
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply]
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : 0 < w (X p.1 p.2) := lt_of_le_of_lt zero_le hlt
  have h1 : w (∑ l, X p.1 l * Y l p.2) < w (X p.1 p.2) := by
    refine w.map_sum_lt hm0.ne' fun l _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' (hp (p.1, l) (Finset.mem_univ _)) (hY l p.2)) (mul_lt_of_lt_one_right hm0 hε)
  have h2 : w (-Y p.1 p.2) < w (X p.1 p.2) := by rw [Valuation.map_neg]; exact lt_of_le_of_lt (hY _ _) hlt
  have h3 := w.map_sub_lt h2 h1
  rw [← e2] at h3
  exact lt_irrefl _ h3
end GlobalTheory.Mem.Col2.AdT.Opn
