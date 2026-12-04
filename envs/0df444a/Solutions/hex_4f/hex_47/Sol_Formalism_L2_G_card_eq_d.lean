-- Prove2me | solution 1 for Formalism.L2.G.card_eq_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:53.857554+00:00
-- url     : https://prove2.me/submissions/44387693-e5f3-4f10-98a5-a988adb12d8b

import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_96.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieSurj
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
  {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X}
namespace Formalism.L2.G
theorem _root_.solution (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    Fintype.card ((D.fm u).lat 0).ι = Module.finrank (D.gat u w hg).O (D.gat u w hg).M := by
  have h1 : Module.finrank ℂ ((D.fm u).Fi 0) = Fintype.card ((D.fm u).lat 0).ι := by
    rw [← ((D.fm u).emb_basis 0).2]
    exact finrank_span_eq_card ((D.fm u).emb_basis 0).1
  have h2 : Module.finrank ℂ ((D.fm u).Fi 0) = Module.finrank ℂ (D.mem u).A.Mu0 :=
    congrArg (fun S : Submodule ℂ ((D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) => Module.finrank ℂ S) (D.fm u).Fi_zero
  exact h1.symm.trans (h2.trans (D.gat_d u w hg).symm)
end Formalism.L2.G
