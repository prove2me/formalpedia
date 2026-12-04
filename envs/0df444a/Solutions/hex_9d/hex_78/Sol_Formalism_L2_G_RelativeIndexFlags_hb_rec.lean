-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.hb_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:13.435632+00:00
-- url     : https://prove2.me/submissions/a6465462-b553-4910-b871-8585a9ad5f3a

import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Theorems.hex_e7.hex_73.Thm_Formalism_L2_G_RelativeIndexFlags_frlat_re
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
set_option maxHeartbeats 4000000
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (I : CmpIn D X) (hJ : ∀ u, Joint0 X.lev0 u (T u)) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (v : Fin (D.gat u w hg).P.nV)
    (t : Fin (D.R.N 0) → ((locAt X u w hg I.B).pl v).1.adicCompletion D.host.F) :
    (∃ x ∈ Formalism.L2.Herm.locL ((locAt X u w hg I.B).pl v).1 ((T u).cls0).lev.Lb,
        ∀ a, ((locAt X u w hg I.B).spl v (x a)).1 = t a) ↔
      ∀ a, (((bc ((locAt X u w hg I.B).phE v) (locAt X u w hg I.B).B)⁻¹ :
        GL (Fin (D.R.N 0)) (((locAt X u w hg I.B).pl v).1.adicCompletion D.host.F)) :
        Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) _).mulVec t a ∈
          ((locAt X u w hg I.B).pl v).1.adicCompletionIntegers D.host.F := by
  exact frlat_re (rank_eq_first_level D.R) ((X.g u w hg).pl v).1 ((X.g u w hg).spl _ ((X.g u w hg).pl v).2) (X.lev0 u).Lb I.B
    ((X.g u w hg).fr _ ((X.g u w hg).pl v).2) (I.fr_B u w hg _ ((X.g u w hg).pl v).2)
    ((X.g u w hg).fr_lat _ ((X.g u w hg).pl v).2) ((T u).cls0).lev.Lb (hJ u).Lb_eq t
end Formalism.L2.G.RelativeIndexFlags
