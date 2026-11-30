-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.uR_mem_KU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:27.729319+00:00
-- url     : https://prove2.me/submissions/8824cd9f-f078-4196-9367-15a72b32882d

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_ec.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootMapMemCompactOfIntegral
import Theorems.hex_42.hex_4c.Thm_GlobalTheory_CompanionTheory_SwapRoot_partner_nU
import Theorems.hex_fe.hex_a2.Thm_GlobalTheory_CompanionTheory_SwapRoot_blockM_int
import Theorems.hex_69.hex_75.Thm_GlobalTheory_CompanionTheory_SwapRoot_val_unip_sub_one_le
import Theorems.hex_2f.hex_14.Thm_Formalism_UG_P_fIwasawa_mem_un
import Theorems.hex_1a.hex_85.Thm_Formalism_UG_P_fIwasawa_mk_mem_K
import Theorems.hex_6f.hex_44.Thm_Formalism_UG_P_fIwasawa_mk_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.CompanionTheory.SwapRoot
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q n : ℕ)
    (hU : IsUnramInv ϖ σ q) (a : ℕ) (h : 2 * (a + 2) ≤ n) (x : L), Valued.v x ≤ 1 → uR σ hU.1 a h x ∈ KU σ n := by
  intro L _ _ ϖ σ q n hU a h x hx
  have hσv := hU.2.1
  have hI : Formalism.UG.P.fIwasawaInt (((uR σ hU.1 a h x : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := by
    show Formalism.UG.P.fIwasawaInt (blockM a h (nU x : GL (Fin 2) L).val (partner σ (nU x)))
    rw [partner_nU]
    refine blockM_int a h _ _ (val_unip_sub_one_le hx) (val_unip_sub_one_le ?_)
    rw [Valuation.map_neg, hσv]
    exact hx
  have hK := Formalism.UG.P.fIwasawa_mk_mem_K σ hσv _ (Formalism.UG.P.fIwasawa_mem_un σ (uR σ hU.1 a h x)) hI
  have he : Formalism.UG.P.fIwasawaMk σ _ (Formalism.UG.P.fIwasawa_mem_un σ (uR σ hU.1 a h x)) = uR σ hU.1 a h x :=
    Subtype.ext (Units.ext (Formalism.UG.P.fIwasawa_mk_val σ _ _))
  rwa [he] at hK
end GlobalTheory.CompanionTheory.SwapRoot
