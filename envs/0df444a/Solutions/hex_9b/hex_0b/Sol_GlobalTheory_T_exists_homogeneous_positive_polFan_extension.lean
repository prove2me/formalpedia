-- Prove2me | solution 1 for GlobalTheory.T.exists_homogeneous_positive_polFan_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:32:15.128486+00:00
-- url     : https://prove2.me/submissions/829b07ee-8ed5-4f71-9a5e-badd99f9626e

import Mathlib
import Definitions.hex_27.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransfer
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_d0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransferStatement
import Theorems.hex_35.hex_33.Thm_GlobalTheory_CentredPlace_exists_extension
import Theorems.hex_08.hex_d8.Thm_GlobalTheory_EtaVal_FiniteExt_exists_extension
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_ExtLB_exists_extension
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_FamSiegel_exists_extension
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_GenericExt_exists_extension
import Theorems.hex_89.hex_55.Thm_GlobalTheory_HomIntegral_exists_extension
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_LN_ArcExtends_exists_extension
import Theorems.hex_12.hex_74.Thm_GlobalTheory_NeutralLevel_exists_extension
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_NormalCubeExt_exists_extension
import Theorems.hex_ad.hex_36.Thm_GlobalTheory_PolFan_OffDom_exists_extension
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_c5.hex_cd.Thm_GlobalTheory_Specialise_exists_extension
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SpreadLevel_exists_extension
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_TorusExtBaseChange_exists_extension
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_ZM_GenericDim_exists_extension
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (φ' : InvFun (𝓞 E)), IsPolFan H.bar q φ' → NoSelfInt H.bar q φ' → IsTwInv H φ' → ∃ φ'' : InvFun (𝓞 E), IsPolFan H.bar q φ'' ∧ NoSelfInt H.bar q φ'' ∧ IsTwInv H φ'' ∧ IsPosFn H φ'' ∧ (∀ (n k : ℕ) (B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ), φ''.toFun n (fun a b => k * B a b) = k * φ''.toFun n B) ∧ ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCone H.bar φ'' γ → IsCone H.bar φ' γ := by
  first | exact @GlobalTheory.PolFan.OffDom.exists_extension | exact GlobalTheory.PolFan.OffDom.exists_extension | (intros; apply GlobalTheory.PolFan.OffDom.exists_extension <;> assumption)
end _root_.GlobalTheory.T
