-- Prove2me | solution 1 for Formalism.IndefR.U2.sys_of_occ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:18:03.342161+00:00
-- url     : https://prove2.me/submissions/736598e0-ebfa-4aa6-8348-46cacdf687f2

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.IndefR.U2
theorem _root_.solution {I V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {op : I → Module.End ℂ V}
    (hc : Formalism.L2.Col.PairComm op) {S : (I → ℂ) → Prop} {W : Submodule ℂ V} (hW : W ≤ Formalism.L2.Col.eigSum op S)
    {c : I → ℂ} {w : V} (hw : ∀ i, op i w = c i • w) (hwW : w ∈ W) (hw0 : w ≠ 0) : S c := by
  by_contra hn
  have hdis := Formalism.L2.Col.disjoint_eigSum hc (C := fun c' => c' = c) (C' := S) (fun c' hc' hSc => hn (hc' ▸ hSc))
  exact hw0 ((Submodule.disjoint_def.mp hdis) w
    (Formalism.L2.Col.eigAt_le_eigSum (C := fun c' => c' = c) rfl (Formalism.L2.Col.mem_eigAt_of_forall_apply hw)) (hW hwW))
end Formalism.IndefR.U2
