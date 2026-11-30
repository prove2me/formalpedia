-- Prove2me | solution 1 for PI.LocMassTypM.measurableSet_omTyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:03:26.510896+00:00
-- url     : https://prove2.me/submissions/381aee1c-e338-4020-ab7d-adf39bafccdc

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Theorems.hex_a4.hex_af.Thm_PI_LocMassTypM_continuous_locF
import Theorems.hex_17.hex_22.Thm_PI_LocMassTypM_measurableSet_prim
import Theorems.hex_9e.hex_2a.Thm_PI_LocMassTypM_isClosed_cong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.LocMassTypM
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (hSD : IsSDLoc σ J v Λ)
    {g : ℕ} (hg : g.Prime) (hgv : (g : 𝓞 F) ∈ v.asIdeal) (r : ℕ) :
    MeasurableSet (OmTyp v Λ g r) := by
  have hc1 : Continuous fun p : TupV (E := E) v n (r + 1) × TupV (E := E) v n (r + 1) => locF v p.1 :=
    continuous_pi fun a => (continuous_locF v a).comp continuous_fst
  have hc2 : Continuous fun p : TupV (E := E) v n (r + 1) × TupV (E := E) v n (r + 1) => locF v p.2 :=
    continuous_pi fun a => (continuous_locF v a).comp continuous_snd
  have h1 := (measurableSet_prim v Λ σ J hSD hg hgv (r + 1)).preimage hc1.measurable
  have h2 := (measurableSet_prim v Λ σ J hSD hg hgv (r + 1)).preimage hc2.measurable
  have h3 := (isClosed_cong v Λ σ J hSD hg (r := r)
    (Z := TupV (E := E) v n (r + 1) × TupV (E := E) v n (r + 1)) Prod.fst Prod.snd continuous_fst continuous_snd).measurableSet
  exact h1.inter (h2.inter h3)
end PI.LocMassTypM
