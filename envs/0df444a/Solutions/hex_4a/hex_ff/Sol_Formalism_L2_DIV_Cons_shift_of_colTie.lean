-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.shift_of_colTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:45:32.245627+00:00
-- url     : https://prove2.me/submissions/ddd752a6-750a-4740-a727-c981129e461a

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_c9.hex_85.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie
import Theorems.hex_b3.hex_3e.Thm_Formalism_L2_DIV_Cons_shift_nuOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Indef Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution (L : SizeData₂ D) (hN : NprimeDef D L) {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
    {A : FamIn D.what₂.LL G Pl0 T m} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ} {Zs : DefSub A.fam.amb}
    {S1 : IndefData (A.side Ps ψs Zs)} {Dc : DefCols (A.side Ps ψs Zs)} {Sp : SPer Dc} {C : ColData Dc Sp S1}
    {NuC : ∀ w, Submodule (𝓞 D.what₂.LL) (Fin (Dc.a w) → D.what₂.LL)} {wU : D.what₂.Word → Dc.Mem}
    {eNu : ∀ u, (Fin (Dc.a (wU u)) → D.what₂.LL) ≃ₗ[D.what₂.LL] (D.div.Nu u).V}
    {eRR : (Fin S1.D → D.what₂.LL) ≃ₗ[D.what₂.LL] D.div.RR.V} (h : ColTie D A C NuC wU eNu eRR) (u : D.what₂.Word) :
    NuC (wU u) = shiftLat (nuOf L u (eNu u)) (sgRec L u) :=
  shift_nuOf L hN u (eNu u) (NuC (wU u)) (h.Nu u).lat
end Formalism.L2.DIV.Cons
