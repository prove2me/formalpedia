-- Prove2me | solution 1 for GlobalTheory.FamSep.typesSep_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:34.916371+00:00
-- url     : https://prove2.me/submissions/e8af3408-128d-4c82-b104-6a736473c9f4

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrScaleNeZeroAt
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_FamSep_trScale_ne_zero_at
import Theorems.hex_17.hex_80.Thm_Formalism_L2_DIV_BlockDat_sep_of_mem_ixFin
import Theorems.hex_49.hex_da.Thm_Formalism_L2_DIV_FamIn_const_of
import Theorems.hex_ef.hex_6a.Thm_Formalism_L2_DIV_dualPoly_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.FamSep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
  {m : ℕ} (A : FamIn K G Pl0 T m)
namespace GlobalTheory.FamSep
theorem _root_.solution (hq : ∀ P : (A.fam.R A.fam.μ0).Pl, A.q ((A.fam.R A.fam.μ0).pl P) ≠ 0)
    (h0 : ∀ P, A.heckeR A.μ0 (P, 0) = 1) : A.fam.TypesSep := by
  intro Sg hSg Sg' hSg' hne j
  obtain ⟨P, hP⟩ := (A.fam.R A.fam.μ0).sep_of_mem_ixFin hSg hSg' hne
  exact ⟨P, fun h => hP (dualPoly_inj (trScale_ne_zero_at A (hq P)) (A.const_of h0 Sg hSg _) (A.const_of h0 Sg' hSg' _) h)⟩
end GlobalTheory.FamSep
