-- Prove2me | solution 1 for LocMassOrdND.isOpen_Kv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:59:36.23978+00:00
-- url     : https://prove2.me/submissions/4b7b956b-2250-4b25-8580-1870e0b90eb2

import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Theorems.hex_86.hex_8d.Thm_LocMassOrdND_isOpen_Into
import Theorems.hex_b8.hex_52.Thm_LocMassOrdKv_kv_eq
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdND
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter LocMassOrdLat LocMassOrdKv
open scoped TensorProduct Pointwise
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
namespace LocMassOrdND
theorem _root_.solution (Λ : Set (Fin n → E)) (hSD : IsSDLoc σ J v Λ)
    (hFG : (latLoc (E := E) v Λ).FG) : IsOpen (Formalism.L2.SG.TypedSets.Kv σ J Λ v) := by
  rw [kv_eq]
  exact (isOpen_Into σ J v Λ hSD hFG).inter
    ((isOpen_Into σ J v Λ hSD hFG).preimage continuous_inv)
end LocMassOrdND
