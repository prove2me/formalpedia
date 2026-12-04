-- Prove2me | solution 1 for GlobalTheory.FieldBCModel.w_ddBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:00:02.783815+00:00
-- url     : https://prove2.me/submissions/2349855d-2ab2-481d-a821-030beb322d38

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecBCIffSecBCTest
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.FieldBCModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FieldBC
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map evR_map hasBC_of)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l}
namespace GlobalTheory.FieldBCModel
theorem _root_.solution (hle : c.F ≤ c'.F) {n : ℕ} (d : DeltaDat Xo c n) (x0 : Fin n → Dw.La) (q : Fin n → LevQ Dw d.l₂) :
    (ddBC hle d).w x0 q = incF d.c₂ (covCoeff hle d) (le_covCoeff hle d) (d.w x0 q) := by
  apply Subtype.ext
  show ((zetaM c' ^ pairL (l := l) x0 (fun b => levRep (q b)) * incF c c' hle (d.φδ q) : c'.F) : ℂ) =
    ((zetaM c ^ pairL (l := l) x0 (fun b => levRep (q b)) * d.φδ q : c.F) : ℂ)
  have : zetaM c' = incF c c' hle (zetaM c) := by unfold zetaM; rw [map_pow]; rfl
  rw [this, ← map_zpow₀, ← map_mul]
  rfl
end GlobalTheory.FieldBCModel
