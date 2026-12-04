-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_eMjN_li_1056ea708993
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:53.609875+00:00
-- url     : https://prove2.me/submissions/a07ed38f-6488-4831-ba43-5049b82779ea

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
import Theorems.hex_a3.hex_73.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_b_3679136c4e7a
import Theorems.hex_e4.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sv_li_89c865d27d4c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)
variable (hb : Function.Bijective eI)
include hb
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : LinearIndependent (C.Ok (E.twI w) 1) (fun a => eMjN D C I E M w j eI (M.b a)) := by
  let e := Equiv.ofBijective eI hb
  have h : (fun a => eMjN D C I E M w j eI (M.b a)) = sv D C I E w j ∘ e.symm := funext fun a => by
    have : a = eI (e.symm a) := (e.apply_symm_apply a).symm
    conv_lhs => rw [this]
    exact eMjN_b D C I E M w j eI hb _
  rw [h]
  exact (sv_li D C I E w j).comp _ e.symm.injective
end Formalism.BasicNotions.Examples₂.NZ
