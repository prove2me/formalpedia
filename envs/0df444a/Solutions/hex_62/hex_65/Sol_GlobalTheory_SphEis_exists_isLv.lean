-- Prove2me | solution 1 for GlobalTheory.SphEis.exists_isLv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:02:43.235486+00:00
-- url     : https://prove2.me/submissions/2c0d35df-30aa-42fc-9a65-304aee57044d

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Definitions.hex_10.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrame
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_67.hex_b4.Thm_GlobalTheory_SphEisModel_isLv_lv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.SphEis
namespace GlobalTheory.SphEis
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∃ lv : GL (Fin j) (AF F ⊗[F] E) →* GAd σ J, IsLv σ J C D Z lv := by
  intro F E _ _ _ _ _ σ n J j m C D Z J₀ f
  exact ⟨GlobalTheory.SphEisModel.lv f, GlobalTheory.SphEisModel.isLv_lv f⟩
end GlobalTheory.SphEis
