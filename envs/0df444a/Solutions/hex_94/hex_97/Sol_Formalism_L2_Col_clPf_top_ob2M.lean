-- Prove2me | solution 1 for Formalism.L2.Col.clPf_top_ob2M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:44:04.867824+00:00
-- url     : https://prove2.me/submissions/69d94bd3-3a89-4026-8189-9b86928aa046

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_0e.hex_e4.Thm_Formalism_L2_Col_frameIndex_framePos
import Theorems.hex_54.hex_96.Thm_Formalism_L2_Col_framePos_lt
import Theorems.hex_bd.hex_05.Thm_Formalism_L2_Col_reduction_frameEntry_eq_matrix
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_Col_symFIdx_lt
import Theorems.hex_b2.hex_8e.Thm_Formalism_L2_Col_symFPos_fIdx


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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {k₀ n c : ℕ} (hk : k₀ ≤ n) (γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    (clPfTop (n + c) (clPfRed P q k₀ c n c n γ.toLinearMap)).det = (ob2M P q γ).det := by
  let eσ : Fin (n + c) ≃ Fin (n + c) :=
    { toFun := fun s => ⟨LocE.fIdx k₀ c n s.1, symFIdx_lt hk s.2⟩
      invFun := fun l => ⟨LocE.fPos k₀ c n l.1, framePos_lt hk l.2⟩
      left_inv := fun s => Fin.ext (symFPos_fIdx hk s.2)
      right_inv := fun l => Fin.ext (frameIndex_framePos hk l.2) }
  have h1 : clPfTop (n + c) (clPfRed P q k₀ c n c n γ.toLinearMap) = (ob2M P q γ).submatrix eσ eσ := by
    ext s s'
    exact reduction_frameEntry_eq_matrix hk s.2 s'.2 γ
  rw [h1, Matrix.det_submatrix_equiv_self]
end Formalism.L2.Col
