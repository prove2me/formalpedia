-- Prove2me | solution 1 for Formalism.L2.Geo.thmBI3R_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:25:02.963023+00:00
-- url     : https://prove2.me/submissions/2f756e13-4d06-4fc7-a3c8-4f013ff54b4d

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_90.hex_83.Def_Formalism_LocalToGlobal_LatticeGeometry_ExtPtHt
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_7e.hex_dc.Def_Formalism_SharpRestriction_Divisibility_HeightShare
import Definitions.hex_f7.hex_a6.Def_Formalism_SharpRestriction_Divisibility_ProductFirstParts
import Definitions.hex_0c.hex_2f.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_StThmB
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MvPolynomial Filter Topology
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {w : Dat D Lev}
variable (U : ShimU D G jC ng w) (h : w.Indef) (lev : Finset ℕ) (hlev : ∀ p ∈ lev, p.Prime)
namespace Formalism.L2.Geo
theorem _root_.solution (E : ExtThmB U) (h3 : ThmBI3 U h lev hlev E) : ThmBI3R U h lev hlev E :=
  fun _ => ⟨1, one_pos, fun B lam s hB hr _ hs _ hd hg => h3 B lam s hB hr hs hd hg⟩
end Formalism.L2.Geo
