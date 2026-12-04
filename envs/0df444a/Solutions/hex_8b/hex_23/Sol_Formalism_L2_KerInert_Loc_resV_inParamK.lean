-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_inParamK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:10:24.699228+00:00
-- url     : https://prove2.me/submissions/5c4e4813-8888-4dc4-8e06-14ef88f05876

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_1d.hex_b3.Thm_Formalism_L2_KerInert_Loc_resV_diag
import Theorems.hex_ff.hex_a4.Thm_P2M_Formalism_L2_KerInert_Loc_cc_logF__d138f081ffe7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution {ι κ : Type} [Finite ι] [Finite κ] {f : κ → ι} (hf : Function.Injective f)
    (K1 : Type) [Field K1] [Algebra (K0 p) K1] (g : MvPowerSeries ι K1) :
    resV f (inParamK p K1 g) = inParamK p K1 (resV f g) := by
  rw [inParamK, inParamK]
  exact resV_diag hf _ (cc_logF' K1) g
end Formalism.L2.KerInert.Loc
