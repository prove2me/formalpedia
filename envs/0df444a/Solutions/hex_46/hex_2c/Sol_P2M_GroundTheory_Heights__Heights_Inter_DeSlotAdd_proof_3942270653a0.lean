-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DeSlotAdd_proof_3942270653a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:03:58.906248+00:00
-- url     : https://prove2.me/submissions/91e4e5c4-a614-4b7f-83fd-37bf72cccf4a

import Mathlib
import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
import Definitions.hex_7d.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDeSlotAdd
import Theorems.hex_55.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_eq_zero_of_vanish_5a53e0f01f97
import Theorems.hex_10.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_update_tensor_82be194f3bfb
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
namespace DeSlotAdd
theorem _root_.solution (hE : ResExistsStatement) : DeSlotAdd.Statement := by
  intro K _ ι _ P n L j M N A A' s s' hP hL hM hN hA hA' hs hs' _

  have hZ : ∀ (B C : HermLine ι) (t : MRing ι), IsSmoothHerm B → IsSmoothHerm C →
      IsSectionOn P C t →
      ptsIntegral P (Fin.cons (fun z => Real.log (B.h z)) (pot (Function.update L j (M.tensor N))))
          (logNorm C t) =
        ptsIntegral P (Fin.cons (fun z => Real.log (B.h z)) (pot (Function.update L j M)))
            (logNorm C t) +
          ptsIntegral P (Fin.cons (fun z => Real.log (B.h z)) (pot (Function.update L j N)))
            (logNorm C t) := by
    intro B C t hB hC ht
    have hc : ∀ X : HermLine ι,
        (Fin.cons (fun z => Real.log (B.h z)) (pot (Function.update L j X)) :
          Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) =
          pot (Function.update (Fin.cons B L : Fin (n + 1) → HermLine ι) j.succ X) := by
      intro X
      rw [← Fin.cons_update]
      funext i
      exact Fin.cases rfl (fun i => rfl) i
    rw [hc, hc, hc]
    exact ptsIntegral_update_tensor hE hP j.succ (fun i => Fin.cases hB hL i) hM hN hC ht

  have hW : ∀ (t t' : MRing ι) (C C' : HermLine ι), IsSectionOn P C t → IsSmoothHerm C' →
      IsSectionOn P C' t' →
      (∑ᶠ (W) (_ : W ∈ divSupp P t ∧ IsHorizontal W), (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
          ptsIntegral W (pot (Function.update L j (M.tensor N))) (logNorm C' t')) =
        (∑ᶠ (W) (_ : W ∈ divSupp P t ∧ IsHorizontal W), (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
            ptsIntegral W (pot (Function.update L j M)) (logNorm C' t')) +
          (∑ᶠ (W) (_ : W ∈ divSupp P t ∧ IsHorizontal W), (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
            ptsIntegral W (pot (Function.update L j N)) (logNorm C' t')) := by
    intro t t' C C' ht hC' ht'
    have hfin : {W | W ∈ divSupp P t ∧ IsHorizontal W}.Finite :=
      (divSupp_finite P t).subset fun W hW => hW.1
    have hpt : ∀ W ∈ {W | W ∈ divSupp P t ∧ IsHorizontal W},
        (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
            ptsIntegral W (pot (Function.update L j (M.tensor N))) (logNorm C' t') =
          (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
              ptsIntegral W (pot (Function.update L j M)) (logNorm C' t') +
            (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
              ptsIntegral W (pot (Function.update L j N)) (logNorm C' t') := by
      intro W hW
      rw [← mul_add]
      congr 1
      have hWa : IsArithVar W (n + 1) := (divSuppArith K ι P (n + 1) C t W hP ht hW.1).1 hW.2
      by_cases hsW : t' ∈ W
      · have h0 : ∀ z ∈ mcPts W, logNorm C' t' z = 0 := by
          intro z hz
          simp [logNorm, hz.2 t' hsW]
        rw [ptsIntegral_eq_zero_of_vanish W _ h0, ptsIntegral_eq_zero_of_vanish W _ h0,
          ptsIntegral_eq_zero_of_vanish W _ h0, add_zero]
      · obtain ⟨a, ha, hta, -⟩ := ht'
        exact ptsIntegral_update_tensor hE hWa j hL hM hN hC' ⟨a, ha, hta, hsW⟩
    show ∑ᶠ W ∈ {W | W ∈ divSupp P t ∧ IsHorizontal W}, (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
          ptsIntegral W (pot (Function.update L j (M.tensor N))) (logNorm C' t') =
        ∑ᶠ W ∈ {W | W ∈ divSupp P t ∧ IsHorizontal W}, (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
            ptsIntegral W (pot (Function.update L j M)) (logNorm C' t') +
          ∑ᶠ W ∈ {W | W ∈ divSupp P t ∧ IsHorizontal W}, (multAt (P ⊔ Ideal.span {t}) W : ℝ) *
            ptsIntegral W (pot (Function.update L j N)) (logNorm C' t')
    rw [← finsum_mem_add_distrib hfin]
    exact finsum_mem_congr rfl hpt
  unfold De
  rw [hW s s' A A' hs hA' hs', hW s' s A' A hs' hA hs, hZ A' A s hA' hA hs, hZ A A' s' hA hA' hs']
  ring
end DeSlotAdd
end GroundTheory.Heights₂.Heights.Inter
