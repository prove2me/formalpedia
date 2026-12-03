-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.lvlNab_V0E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:37:25.647171+00:00
-- url     : https://prove2.me/submissions/64c2043c-f641-4536-9962-dd277dfb679a

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Theorems.hex_fd.hex_71.Thm_Formalism_L2_G_ServJoint_lvlE_lvlPr_V0E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) {G : Type} [Group G] [Fintype G]
  (r : Representation K G S.Forms) (X : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ)
namespace Formalism.L2.G.ServJoint
theorem _root_.solution {v0 : InfinitePlace K} (h0 : IsConjAt v0) (hpos : (S.H.map v0.embedding).PosDef) (hr : S.ActGood r)
    (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (F : Fin (S.BaseDimension r X P ψ) → K) :
    (S.lvlPr r P ψ * S.V0E r X P ψ).mulVec F ∈ S.lvlNab r P ψ ↔ F ∈ S.Mt r X P ψ := by
  show (S.lvlE r P ψ).mulVec ((S.lvlPr r P ψ * S.V0E r X P ψ).mulVec F) ∈ S.nabLat ↔ (S.V0E r X P ψ).mulVec F ∈ S.nabLat
  rw [lvlE_lvlPr_V0E S r X P ψ h0 hpos hr hX F]
end Formalism.L2.G.ServJoint
