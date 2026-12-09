-- Prove2me | solution 1 for GlobalTheory.MajHarnack.herm_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:37:54.960146+00:00
-- url     : https://prove2.me/submissions/36af0fbf-d803-4a35-98cd-4ebca2899ddb

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_83.hex_38.Thm_GlobalTheory_MajHarnack_Hf_pos
import Theorems.hex_d8.hex_94.Thm_GlobalTheory_MajHarnack_herm_right_neg
import Theorems.hex_52.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hermC_ppos_right
import Theorems.hex_3a.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_sub_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.MajHarnack
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (u v : Fin r → ℂ) :
    hermC τ.1 X.Gm u v = X.Hf x τ (X.ppos x τ u) (X.ppos x τ v) -
      X.Hf x τ (u - X.ppos x τ u) (v - X.ppos x τ v) := by
  have h := herm_right_neg X hx τ u v
  rw [hermC_sub_right, X.hermC_ppos_right hx] at h
  rw [Hf_pos X hx]
  linear_combination h
end GlobalTheory.MajHarnack
