-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.atInf_det_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:17:15.120046+00:00
-- url     : https://prove2.me/submissions/74bfc9b7-2159-47ac-bf65-bd59d952b529

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution {E : Type} [Field E] {Tau : Type} {n : ℕ} (emb : Tau → E →+* ℂ) (B : GL (Fin n) E) (τ : Tau) :
    IsUnit (atInf emb (B : Matrix (Fin n) (Fin n) E) τ).det := by
  have h : (atInf emb (B : Matrix (Fin n) (Fin n) E) τ).det = emb τ (B : Matrix (Fin n) (Fin n) E).det :=
    (RingHom.map_det (emb τ) _).symm
  rw [h]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).map (emb τ)
end Formalism.MainNotions.G.CmpJ
