-- Prove2me | solution 1 for GlobalTheory.TopSteps.ChiOne.cls_eq_homModInertia
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:04:02.701156+00:00
-- url     : https://prove2.me/submissions/29910860-04e9-42d6-9d1f-f8865984f3d2

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Theorems.hex_06.hex_ed.Thm_GlobalTheory_T_exists_frobenius_gen_degree_hom_to_Zl
import Theorems.hex_72.hex_fb.Thm_GlobalTheory_TopSteps_ChiOne_eq_hom_of_res
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_TopSteps_ChiOne_local_res
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.Lem0 (S.Γ.Wchi 1) →
    S.ResBound (S.Γ.Wchi 1) 1 → S.UnrAdm → ∀ (X : Type) [AddCommGroup X] [Module S.O X] [Finite X],
    S.cls (S.Γ.Wchi 1) X = GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.homModInertia S.Γ X (IK S.K) := by
  intro l _ P S h0 hb hu X _ _ _
  obtain ⟨F, ν, hν, hI, hF, -⟩ := GlobalTheory.T.exists_frobenius_gen_degree_hom_to_Zl S.K
  have hst : Standing P S.K S.LL S.emb S.Γ.lam := S.hyp.1
  obtain ⟨_, hm, hfin⟩ := local_res S.LL hst.2.2.2.2.2
  refine eq_hom_of_res S.Γ hm (IK S.K) F ν hν hI hF (fun X _ _ => S.cls (S.Γ.Wchi 1) X) ?_ ?_ hb hu X
  · intro X _ _ _
    exact (h0 X).1
  · intro X _ _ _ X' _ _ _ f c
    exact (h0 X).2.2 X' f c
