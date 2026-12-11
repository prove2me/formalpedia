-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.column_word_mem_polynomials_of_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:26:10.982828+00:00
-- url     : https://prove2.me/submissions/b82cd797-665c-4676-94e3-c58e677e14b4

import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Theorems.hex_4d.hex_e2.Thm_Formalism_L2_G_Model_Pol_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (Cs : ∀ j, ColSys C0 CE1 CE2 X O w mu β L j (G j)) (j : Fin (numSeg X.TT)) :
    G j ∈ Pol (KK O) X.m (L.LL j).deg := by
  have h := Formalism.L2.G.Model.Pol_prod (R := KK O) (k := X.m) Finset.univ (Cs j).dK (Cs j).Kc
    (fun a _ => (Cs j).KPol a)
  rw [(Cs j).Kprod] at h
  have hd : ∑ a, (Cs j).dK a = (L.LL j).deg := funext fun i => by rw [Finset.sum_apply, (Cs j).dKsum i]
  rwa [hd] at h
end Formalism.MainNotions.ColumnSystems.Pf
