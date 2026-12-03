-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.sum_mL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:39.606794+00:00
-- url     : https://prove2.me/submissions/8c077344-057c-407d-b9e1-924acd412af0

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Theorems.hex_4b.hex_5c.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_smul_mL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution {m : ℕ} (c : Fin m → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (b : Fin m → VA X.B.I)
    (hc : ∀ i, ZMod' X.B.I X.B.g (c i)) (hb : ∀ i, b i ∈ X.B.I.Lf) :
    ∑ i, c i • b i ∈ mL X.B.I X.B.g :=
  Submodule.sum_mem _ fun i _ => smul_mL X (hc i) (hb i)
end Formalism.L2.SG.PoincareInHH.Cut.GU
