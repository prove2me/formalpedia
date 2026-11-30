-- Prove2me | solution 1 for Formalism.L2.NR.rowSig_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:23:02.826714+00:00
-- url     : https://prove2.me/submissions/23a19bbc-29f6-4be2-9318-1807147d964d

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Theorems.hex_e1.hex_18.Thm_Formalism_L2_NR_rowSig_isRowPar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open Formalism Formalism.L2 Formalism.L2.NR
namespace Formalism.L2.NR
theorem _root_.solution (D : D7) (hP : RowPar D) (a : D.nd.Loc) (σ : D.what₂.FT) (hσ : D.what₂.isot (D.nd.j a) σ ≠ ⊥) :
    Formalism.MainNotions.N.HasParamW D.nd D.naut a σ (rowSig D a σ) :=
  (rowSig_isRowPar D hP a σ hσ).1
end Formalism.L2.NR
