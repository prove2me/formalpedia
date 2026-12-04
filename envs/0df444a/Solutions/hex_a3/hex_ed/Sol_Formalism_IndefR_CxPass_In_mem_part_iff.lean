-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.mem_part_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:13.178259+00:00
-- url     : https://prove2.me/submissions/013c6fbd-a4d4-4bc0-a2b7-5def8bd85bcd

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) (S : Pl0 → Polynomial K)
    (y : Fin (B.dZ ℓ Z) → K) : y ∈ B.part ℓ Z S ↔ B.toF ℓ Z y ∈ B.partF S := by
  show B.vE ℓ *ᵥ (B.zE ℓ Z *ᵥ y) ∈
      (B.partF S).map (B.S.basis.equivFun : B.S.Forms →ₗ[K] (Fin B.S.dim → K)) ↔ _
  exact Submodule.mem_map_equiv (e := B.S.basis.equivFun) (p := B.partF S)
end Formalism.IndefR.CxPass.In
