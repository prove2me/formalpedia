-- Prove2me | solution 1 for P2M_UpperTheory_Ru_crystallineComparison_Th_tPull_t__e65f4e3973dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:36:29.589944+00:00
-- url     : https://prove2.me/submissions/c316017a-6c28-4215-bedc-b1ec7eb9a0a8

import Definitions.hex_13.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ZeroPull
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap
import Theorems.hex_c7.hex_a2.Thm_P2M_UpperTheory_Ru_crystallineComparison_Th_t__spec_b74818c425ce
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
namespace UpperTheory.Ru.crystallineComparison.Th
theorem _root_.solution {Q P : C ⥤ Type} (u : Q ⟶ P) (S : ShortComplex (Coef C)) (h : S.ShortExact) (j : ℕ) (x : TH P S.X₃ j) :
    tPull u S.X₁ (j + 1) (tδ P S h j x) = tδ Q S h j (tPull u S.X₃ j x) := by
  obtain ⟨hi, he, hs⟩ := ses_app S h
  obtain ⟨c, hc, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cx (elF P (zm S.X₃))) j).1 x
  obtain ⟨h1, h2, h3⟩ := CrystallineSemistableComparison.P.ses_cochains (Functor.whiskerLeft (CategoryOfElements.π P) (zmMap S.f))
    (Functor.whiskerLeft (CategoryOfElements.π P) (zmMap S.g))
    (fun T => hi T.1) (fun T => he T.1) (fun T => hs T.1)
  obtain ⟨y, rfl⟩ := h3 j c
  have hdy : (Mor.ofNatTrans (Functor.whiskerLeft (CategoryOfElements.π P) (zmMap S.g))).hom.f (j + 1)
      ((cx (elF P (zm S.X₂))).d j y) = 0 := by
    rw [← Cx.Hom.comm]; exact hc
  obtain ⟨x, hx⟩ := ((h2 (j + 1)) _).1 hdy
  have hxz : (cx (elF P (zm S.X₁))).d (j + 1) x = 0 := by
    apply h1 (j + 1 + 1)
    rw [map_zero, ← Cx.Hom.comm, hx]
    exact (cx (elF P (zm S.X₂))).dd j y
  have e1 : tPull u S.X₃ j ((cx (elF P (zm S.X₃))).cls ((elCoef P (zmMap S.g)).hom.f j y) hc) =
      (cx (elF Q (zm S.X₃))).cls ((elCoef Q (zmMap S.g)).hom.f j ((elMor u (zm S.X₂)).hom.f j y))
        (by
          exact ((elMor u (zm S.X₃)).hom.comm j ((elCoef P (zmMap S.g)).hom.f j y)).trans
            ((congrArg _ hc).trans (map_zero _))) := rfl
  have e2 : tPull u S.X₁ (j + 1) ((cx (elF P (zm S.X₁))).cls x hxz) =
      (cx (elF Q (zm S.X₁))).cls ((elMor u (zm S.X₁)).hom.f (j + 1) x) (by
        rw [Cx.Hom.comm, hxz, map_zero]) := rfl
  refine (congrArg (tPull u S.X₁ (j + 1)) (tδ_spec P S h j y x hc hxz hx)).trans ?_
  refine e2.trans (Eq.trans ?_ (congrArg (tδ Q S h j) e1).symm)
  refine (tδ_spec Q S h j _ _ _ _ ?_).symm
  refine Eq.trans ?_ ((elMor u (zm S.X₂)).hom.comm j y).symm
  exact congrArg ((elMor u (zm S.X₂)).hom.f (j + 1)) hx
end UpperTheory.Ru.crystallineComparison.Th
