-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_isom_fc4d565584b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:49.694465+00:00
-- url     : https://prove2.me/submissions/25fbc73b-fb59-4bc2-811c-f56159a217e0

import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_80.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExtendByIdentitySymmFixOrth
import Theorems.hex_26.hex_69.Thm_P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_apply_5fb57f68bffe
import Theorems.hex_99.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__exists_decomp_range_orth_d82eab766797
import Theorems.hex_0c.hex_be.Thm_P2M_Formalism_MainNotions_BridgeLemma__inner_decomp_orth_range_721a655f3edd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (hγ : γ ∈ isom (D.sp.X 0).hT) :
    extendByIdentity D γ ∈ isom (VS D).hT := by
  intro x y
  obtain ⟨w, b, hb, rfl⟩ := exists_decomp_range_orth D x
  obtain ⟨w', b', hb', rfl⟩ := exists_decomp_range_orth D y
  rw [extendByIdentity_apply D γ w b hb, extendByIdentity_apply D γ w' b' hb', inner_decomp_orth_range D _ _ _ _ hb hb',
    inner_decomp_orth_range D _ _ _ _ hb hb', hγ w w']
end Formalism.MainNotions.BridgeLemma₂
