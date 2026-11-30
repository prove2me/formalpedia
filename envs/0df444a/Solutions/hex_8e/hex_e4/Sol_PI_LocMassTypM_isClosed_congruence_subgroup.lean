-- Prove2me | solution 1 for PI.LocMassTypM.isClosed_congruence_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:36:58.133297+00:00
-- url     : https://prove2.me/submissions/e19981ef-4117-4027-83f9-98abbfd45ca1

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Theorems.hex_72.hex_44.Thm_PI_LocMassTypM_continuous_smulTup
import Theorems.hex_9e.hex_2a.Thm_PI_LocMassTypM_isClosed_cong
import Theorems.hex_70.hex_5f.Thm_LocMassOrdKv_isClosed_Kv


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
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
namespace PI.LocMassTypM
theorem _root_.solution (hSD : IsSDLoc σ J v Λ) {g : ℕ} (hg : g.Prime) {r : ℕ} (P : Frame E n r) :
    IsClosed (K1 σ J v Λ g P) := by
  exact (LocMassOrdKv.isClosed_Kv (σ := σ) (J := J) (v := v) Λ hSD).inter
    (isClosed_cong v Λ σ J hSD hg (Z := HA (Fv F v) σ J) (fun _ => ratTup (Fv F v) (F0 P))
      (fun k => k • ratTup (Fv F v) (F0 P)) continuous_const (continuous_smulTup σ J v _))
end PI.LocMassTypM
