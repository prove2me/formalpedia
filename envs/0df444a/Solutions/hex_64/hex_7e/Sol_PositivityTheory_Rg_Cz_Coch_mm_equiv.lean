-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.Coch.mm_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:03:13.864376+00:00
-- url     : https://prove2.me/submissions/3e52bb2c-ea51-4bab-8196-28104f443d79

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_6a.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_SumSumProd
import Definitions.hex_97.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_EtaExpand
import Theorems.hex_8d.hex_a6.Thm_PositivityTheory_Rg_Cz_Coch_mm_apply
import Theorems.hex_99.hex_b3.Thm_PositivityTheory_Rg_Cz_Coch_eta_expand
import Theorems.hex_f8.hex_ce.Thm_PositivityTheory_Rg_Cz_Coch_coef_id
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_c6.hex_7c.Thm_PositivityTheory_Rg_Cz_actT_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.Coch
open PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] {q N : ℕ}
namespace PositivityTheory.Rg.Cz.Coch
theorem _root_.solution [IsTotallyComplex E] (lab : Fin q → (E →+* ℂ)) (tl : Fin N → (E →+* ℂ)) (ρ : Kinf E a → Module.End ℂ M)
    (η : TV a M (Fin q ⊕ (Fin N ⊕ Fin N)))
    (h2 : ∀ γ, actT (lab3 (barE E) lab tl) (kap E a) ρ γ η = η) (k : Kinf E a) (Y : Fin N → Herm E a) :
    mm tl η (fun i => adHerm k (Y i)) = actT lab (kap E a) ρ k (mm tl η Y) := by
  funext I
  rw [mm_apply, actT_apply]
  calc _ = ∑ I' : Fin N → Fin a, ∑ I'' : Fin N → Fin a, ∑ w : (Fin q → Fin a) × ((Fin N → Fin a) × (Fin N → Fin a)),
        ((∏ j, coord (tl j) ((adHerm k (Y j)).1 (I'' j) (I' j))) *
          ((∏ p, kap E a (lab p) k (I p) (w.1 p)) * ((∏ j, kap E a (tl j) k (I' j) (w.2.1 j)) *
            ∏ j, star (kap E a (tl j) k (I'' j) (w.2.2 j))))) • ρ k (η (Sum.elim w.1 (Sum.elim w.2.1 w.2.2))) := by
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun I'' _ => ?_
        rw [eta_expand lab tl ρ η h2 k I I' I'', Finset.smul_sum]
        simp_rw [smul_smul]
    _ = ∑ w : (Fin q → Fin a) × ((Fin N → Fin a) × (Fin N → Fin a)),
        (∑ I' : Fin N → Fin a, ∑ I'' : Fin N → Fin a, (∏ j, coord (tl j) ((adHerm k (Y j)).1 (I'' j) (I' j))) *
          ((∏ p, kap E a (lab p) k (I p) (w.1 p)) * ((∏ j, kap E a (tl j) k (I' j) (w.2.1 j)) *
            ∏ j, star (kap E a (tl j) k (I'' j) (w.2.2 j))))) • ρ k (η (Sum.elim w.1 (Sum.elim w.2.1 w.2.2))) := by
        simp_rw [Finset.sum_smul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ w : (Fin q → Fin a) × ((Fin N → Fin a) × (Fin N → Fin a)),
        ((∏ p, kap E a (lab p) k (I p) (w.1 p)) * ∏ j, coord (tl j) ((Y j).1 (w.2.2 j) (w.2.1 j))) •
          ρ k (η (Sum.elim w.1 (Sum.elim w.2.1 w.2.2))) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [coef_id]
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun J1 _ => ?_
        rw [mm_apply, map_sum, Finset.smul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun B' _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun A' _ => ?_
        rw [map_smul, smul_smul]
end PositivityTheory.Rg.Cz.Coch
