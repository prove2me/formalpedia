-- Prove2me | solution 2 for GlobalTheory.sameAt_of_localized_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:45:47.587528+00:00
-- url     : https://prove2.me/submissions/c7206dc2-9832-4efa-989e-23193d08a262

import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_cb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameAtOfLocalizationEq
import Theorems.hex_d9.hex_0b.Thm_GlobalTheory_SameAtOfLoc_exists_smul_mem_of_le_locP
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
noncomputable section
open GlobalTheory
open GlobalTheory.SameAtOfLoc
namespace GlobalTheory
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
    (Q : HeightOneSpectrum (𝓞 E)) (A B : Submodule (𝓞 E) (Sp E n)), Submodule.IsLattice E A →
    Submodule.IsLattice E B → localization₂ Q.asIdeal A = localization₂ Q.asIdeal B → SameAt Q A B := by
  intro E _ _ _ n Q A B hA hB h
  obtain ⟨a, ha, h1⟩ := exists_smul_mem_of_le_locP Q hB.fg
    (h ▸ Formalism.L2.DIV.lc_le_locP Q B)
  obtain ⟨a', ha', h2⟩ := exists_smul_mem_of_le_locP Q hA.fg
    (h ▸ Formalism.L2.DIV.lc_le_locP Q A)
  exact ⟨a, ha, a', ha', h1, h2⟩
end GlobalTheory
