-- Prove2me | solution 1 for Formalism.L2.DIV.divTied3_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:12:53.134353+00:00
-- url     : https://prove2.me/submissions/e851f8bf-59e3-4767-a01d-5c6e7d38bcd4

import Mathlib
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_f6.hex_f5.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeMkF
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ} {A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T m}
  {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ} {X0 : Formalism.BasicNotions.BaseLevelRowSide D}
namespace Formalism.L2.DIV
theorem _root_.solution {Zs Zs' : DefSub A3.fam3.amb3} (hZ : Zs = Zs')
    {S0 : IndefData (A3.side3 P0 ψ0 Zs)} {S0' : IndefData (A3.side3 P0 ψ0 Zs')} (h0 : HEq S0 S0')
    {S1 : IndefData (A3.side3 Ps ψs Zs)} {S1' : IndefData (A3.side3 Ps ψs Zs')} (h1 : HEq S1 S1')
    {Dc : DefCols (A3.side3 Ps ψs Zs)} {Dc' : DefCols (A3.side3 Ps ψs Zs')} (hD : HEq Dc Dc')
    {Sp : SPer Dc} {Sp' : SPer Dc'} (hS : HEq Sp Sp') {C : ColData Dc Sp S1} {C' : ColData Dc' Sp' S1'} (hC : HEq C C')
    {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin (Dc.a u) → D.what₂.LL)} {I : DivisionCompatibilityDataThreeSided D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 Dc}
    (hT : DivTied3 D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 C NuC I) :
    ∃ (NuC' : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin (Dc'.a u) → D.what₂.LL)) (I' : DivisionCompatibilityDataThreeSided D A3 P0 ψ0 Ps ψs Zs' S0' S1' X0 Dc'),
      DivTied3 D A3 P0 ψ0 Ps ψs Zs' S0' S1' X0 C' NuC' I' ∧ HEq NuC' NuC ∧ HEq I' I := by
  subst hZ
  cases h0
  cases h1
  cases hD
  cases hS
  cases hC
  exact ⟨NuC, I, hT, HEq.rfl, HEq.rfl⟩
end Formalism.L2.DIV
