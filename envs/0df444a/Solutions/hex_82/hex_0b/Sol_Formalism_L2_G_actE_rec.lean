-- Prove2me | solution 1 for Formalism.L2.G.actE_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:57:27.575128+00:00
-- url     : https://prove2.me/submissions/ba0f9000-9bbf-4b9c-8bec-30001adc811e

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLat
import Theorems.hex_5f.hex_fc.Thm_Formalism_L2_G_Cmp_castGL_symm_bc
import Theorems.hex_79.hex_10.Thm_Formalism_L2_G_Cmp_locAt_actB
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
variable {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X}
namespace Formalism.L2.G
theorem _root_.solution (I : CmpIn D X) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    ActE (D.gat u w hg) (locAt X u w hg I.B).iw := by
  intro i γ
  refine ⟨(castGL (locAt X u w hg I.B).rk D.host.E).symm
    ((locAt X u w hg I.B).B⁻¹ * (locAt X u w hg I.B).gamI i γ * (locAt X u w hg I.B).B), fun v => ?_⟩
  have hA := locAt_actB u w hg I.B (I.fr_B u w hg)
  have h1 : ((D.gat u w hg).lev i).act v γ = bc ((locAt X u w hg I.B).iw v)
      ((castGL (locAt X u w hg I.B).rk D.host.E).symm
        ((locAt X u w hg I.B).B⁻¹ * (locAt X u w hg I.B).gamI i γ * (locAt X u w hg I.B).B)) := by
    rw [← castGL_symm_bc, ← hA i v γ, MulEquiv.symm_apply_apply]
  rw [h1]
  apply Units.ext
  ext a b
  rfl
end Formalism.L2.G
