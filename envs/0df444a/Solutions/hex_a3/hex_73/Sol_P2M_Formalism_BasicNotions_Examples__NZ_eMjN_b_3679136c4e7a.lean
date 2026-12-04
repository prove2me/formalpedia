-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_eMjN_b_3679136c4e7a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:55:55.785968+00:00
-- url     : https://prove2.me/submissions/e77fc7e9-96d1-42a5-b3c1-cc4d451ccae8

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
import Theorems.hex_e0.hex_db.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_apply_ca43fd5ddd0a
import Theorems.hex_a9.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_crd_b_1a089ca2fda4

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
theorem _root_.solution (a : I.ix j) : eMjN D C I E M w j eI (M.b (eI a)) = sv D C I E w j a := by
  rw [eMjN_apply, crd_b D C I E M w j eI hb]; rfl
end Formalism.BasicNotions.Examples₂.NZ
