-- Prove2me | solution 1 for Formalism.L2.Col.localLevel_le_kOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:28.811303+00:00
-- url     : https://prove2.me/submissions/88045ecb-2891-48ff-b20e-fa0532609b33

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Theorems.hex_e1.hex_a8.Thm_Formalism_L2_Col_mhl_eq_put
import Theorems.hex_41.hex_b1.Thm_Formalism_L2_Col_put_mem_kOne_of_not_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n]
variable {hc n}
variable (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (hST : ∀ P ∈ ST, ¬ IsOver v P) (hSG : ∀ P ∈ SG, ¬ IsOver v P)
    {η : UAd hc n} (hη : η ∈ mhlKv hc n v) : (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ K1 hc n ST SG := by
  have e := mhl_eq_put η.2 hη.1
  rw [e] at ⊢
  exact put_mem_kOne_of_not_over ST SG hST hSG (e ▸ η.2) hη.2
end Formalism.L2.Col
