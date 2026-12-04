-- Prove2me | solution 1 for Formalism.L2.Col.clX_ent_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:07.800763+00:00
-- url     : https://prove2.me/submissions/5fa28120-8604-4ef2-940f-527569a72a71

import Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Theorems.hex_ba.hex_ba.Thm_Formalism_L2_Col_residue_basisVec_eq_single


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
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {n c : ℕ} (φ : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)) (a : ℕ → ℕ → k)
    (h : ∀ l s, l < n + c → s < n + c → Loc.atN (φ (Loc.eN k (n + c) s)) l = if l < n ∧ s < n then a l s else if l = s then 1 else 0)
    (l s : Fin (n + c)) : φ (Pi.single s 1) l = if l.1 < n ∧ s.1 < n then a l.1 s.1 else if l = s then 1 else 0 := by
  have h1 := h l.1 s.1 l.2 s.2
  rw [residue_basisVec_eq_single s.2] at h1
  unfold Loc.atN at h1
  rw [dif_pos l.2] at h1
  rw [h1]
  by_cases h2 : l.1 < n ∧ s.1 < n
  · rw [if_pos h2, if_pos h2]
  · rw [if_neg h2, if_neg h2]
    by_cases h3 : l = s
    · rw [if_pos h3, if_pos (congrArg Fin.val h3)]
    · rw [if_neg h3, if_neg (fun h4 => h3 (Fin.ext h4))]
end Formalism.L2.Col
