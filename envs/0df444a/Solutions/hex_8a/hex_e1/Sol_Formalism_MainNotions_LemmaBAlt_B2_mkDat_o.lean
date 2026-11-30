-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.mkDat_o
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:07:41.209245+00:00
-- url     : https://prove2.me/submissions/50f5de1c-ab40-4925-815c-1a0b12536d83

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable (R : Type*) [CommRing R] {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution (LL : Letters (Fin N)) (B : Fin N → ℕ) (om : Fin N → ℕ) (hom : StrictAnti om) (hpos : ∀ i, 0 < om i)
    (P : PPath (r + K) N LL B) (c : ℤ) : (mkDat R LL B om hom hpos P c).o N = oc om P.mu c := by
  classical
  rw [Dat.o, Finset.sum_range, oc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (mkDat R LL B om hom hpos P c).hs i = colH (P.mu i.castSucc) c := hsOf_eq P.mu c i (by omega)
  have e2 : (mkDat R LL B om hom hpos P c).hs (i + 1) = colH (P.mu i.succ) c := hsOf_eq P.mu c (i + 1) (by omega)
  have e3 : (mkDat R LL B om hom hpos P c).om i = om i := dif_pos i.2
  rw [Dat.cost, e1, e2, e3]
  by_cases hC : IsCostly P.mu c i
  · rw [if_pos hC]; exact if_pos hC
  · rw [if_neg hC]; exact if_neg hC
end Formalism.MainNotions.LemmaBAlt.B2
