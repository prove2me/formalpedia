-- Prove2me | solution 1 for Formalism.L2.Col.ctl_fixCol_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:38:49.277933+00:00
-- url     : https://prove2.me/submissions/55c9f610-a4d3-4658-b7dc-49a2eaa898a3

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]
namespace Formalism.L2.Col
theorem _root_.solution {N' c : ℕ} {M : GL (Fin (N' + 1)) κ} (hM : M ∈ fixCol (N' + 1) κ c) (hc : N' = c) (p : Fin N') :
    (M : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ) (Fin.castSucc p) (Fin.last N') = 0 := by
  have h : ∀ i j : Fin (N' + 1), j.val = c → (M : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ) i j = (1 : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ) i j := hM
  rw [h (Fin.castSucc p) (Fin.last N') (by rw [Fin.val_last]; exact hc)]
  exact Matrix.one_apply_ne (Fin.castSucc_lt_last p).ne
end Formalism.L2.Col
