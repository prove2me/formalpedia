-- Prove2me | solution 1 for Formalism.L2.Col.isUnimodular_eq_of_sameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:31:04.371604+00:00
-- url     : https://prove2.me/submissions/f4674eb2-f7ca-4235-bd53-6cf9a6af2585

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Theorems.hex_4b.hex_39.Thm_Formalism_L2_Col_mem_one_of_forall_heightOne
import Theorems.hex_39.hex_a5.Thm_P2M_Formalism_L2_Col_hStd_smul_right__e74f6e0175d1
import Theorems.hex_99.hex_d0.Thm_Formalism_L2_Col_unimodular_eq_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {M M' : Submodule (𝓞 E) (Sp E n)} (hM : IsUnimodular (hStd E n) M)
    (hM' : IsUnimodular (hStd E n) M')
    (h : ∀ Q : HeightOneSpectrum (𝓞 E), SameAt Q M M' ∨ SameAt (conjPrime₂ Q) M M') : M = M' := by
  refine unimodular_eq_of_le hM hM' fun x hx => ?_
  rw [← show dual (hStd E n) M' = M' from hM', mem_dual]
  intro y hy
  apply mem_one_of_forall_heightOne
  intro Q
  rcases h Q with ⟨a, ha, a', ha', h1, h2⟩ | ⟨a, ha, a', ha', h1, h2⟩
  · refine ⟨a', ha', ?_⟩
    have h3 : a' • x ∈ dual (hStd E n) M' := by
      rw [show dual (hStd E n) M' = M' from hM']
      exact h2 x hx
    have h4 := (mem_dual M' (a' • x)).1 h3 y hy
    rwa [hStd_smul_right'] at h4
  · refine ⟨cO E a, ha, ?_⟩
    have h3 : x ∈ dual (hStd E n) M := by
      rw [show dual (hStd E n) M = M from hM]
      exact hx
    have h4 := (mem_dual M x).1 h3 (a • y) (h1 y hy)
    rwa [hStd_osmul_left, hStd_smul_right'] at h4
end Formalism.L2.Col
