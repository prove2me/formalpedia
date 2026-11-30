-- Prove2me | solution 1 for PI.LocMassTypU.uog_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:21:06.383445+00:00
-- url     : https://prove2.me/submissions/fa79808e-07ce-48a3-b177-5f43d33080dc

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Theorems.hex_71.hex_ae.Thm_PI_LocMassTypU_sc_mul_eq_smul
import Theorems.hex_c1.hex_39.Thm_PI_LocMassTypU_sc_mul_sc
import Theorems.hex_88.hex_8d.Thm_PI_LocMassTypU_oev_smul
import Theorems.hex_0d.hex_de.Thm_PI_LocMassTypU_natCast_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {v}
namespace PI.LocMassTypU
theorem _root_.solution {g : ℕ} (hg : g.Prime) (r : ℕ) : UOg (E := E) v g r ⊆ UO v r := by
  intro x hx p
  have h := hx p
  have e : sc (E := E) v ((alp v r p.1.1)⁻¹ * alp v r p.1.2) * x p =
      (g : Fv F v) • (sc (E := E) v ((alp v r p.1.1)⁻¹ * alp v r p.1.2 * (g : Fv F v)⁻¹) * x p) := by
    rw [← sc_mul_eq_smul, ← mul_assoc, sc_mul_sc]
    congr 2
    field_simp [natCast_ne_zero (F := F) (v := v) hg]
  rw [e]
  exact oev_smul v (natCast_mem _ g) h
end PI.LocMassTypU
