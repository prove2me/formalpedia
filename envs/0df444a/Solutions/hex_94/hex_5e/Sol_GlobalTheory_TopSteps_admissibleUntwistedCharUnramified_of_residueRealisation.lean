-- Prove2me | solution 1 for GlobalTheory.TopSteps.admissibleUntwistedCharUnramified_of_residueRealisation
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:04:29.354789+00:00
-- url     : https://prove2.me/submissions/aa304b7f-653e-4ad7-9d3a-6e33cee471e2

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfIndepMod
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumpsStatement
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Definitions.hex_0e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleUntwistedCharUnramifiedOfResidueRealis
import Theorems.hex_f5.hex_d1.Thm_GlobalTheory_AdmClasses_admissibleLocalSituation_admissible_classes
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_AdmClasses_not_isUnit_integers
import Theorems.hex_81.hex_9b.Thm_GlobalTheory_AdmClosure_admissible_closed
import Theorems.hex_bb.hex_30.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantsVanishing_letters_ne_zero
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_84.hex_e4.Thm_GlobalTheory_T_crystalline_sums_twists_characters_expected_jumps
import Theorems.hex_06.hex_ed.Thm_GlobalTheory_T_exists_frobenius_gen_degree_hom_to_Zl
import Theorems.hex_3d.hex_b3.Thm_GlobalTheory_TopSteps_CharBound_resBound_chars
import Theorems.hex_72.hex_fb.Thm_GlobalTheory_TopSteps_ChiOne_eq_hom_of_res
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_TopSteps_ChiOne_local_res
import Theorems.hex_57.hex_69.Thm_GlobalTheory_TopSteps_StdAdm_stdAdm
import Theorems.hex_38.hex_3b.Thm_GlobalTheory_UnramAdm_continuous_padicInt
import Theorems.hex_e8.hex_ac.Thm_GlobalTheory_UnramAdm_unr_subset
import Theorems.hex_3e.hex_9f.Thm_GlobalTheory_UnramGen_exists_gen_degree
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
theorem cls_eq_homModInertia : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.Lem0 (S.Γ.Wchi 1) →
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
end GlobalTheory.TopSteps.ChiOne
end
end
section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
namespace GlobalTheory.UnramAdm
theorem unramified_admissible : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P),
    S.CrysCalc → S.Closed → S.StdAdm → S.Lem0 (S.Γ.Wchi 1) → S.UnrAdm := by
  intro l _ P S hX hC hA _ X _ _ _
  obtain ⟨⟨⟨hO, hD, hFr⟩, -, -, hR, -⟩, hfin⟩ := GlobalTheory.LocalIntegers.good_integers l S.LL
  exact unr_subset (P.PD S.K) S.emb S.Γ hR hO hD hFr inferInstance (GlobalTheory.AdmClasses.not_isUnit_integers l S.LL) hfin
    (continuous_padicInt S.LL) (IK S.K) (GlobalTheory.UnramGen.exists_gen_degree S.K) S.D S.hyp.1.2.2.2.2.2 S.hyp.2.1 hX.1 hX.2.1 hX.2.2.1
    hX.2.2.2 ⟨fun f hf => ((hC _ _ _ _).1 f hf).1, fun f hf => ((hC _ _ _ _).1 f hf).2, (hC _ _ _ _).2⟩ X
    (hA.2 1 le_rfl S.D.one_le_letterBlockLength X)
end GlobalTheory.UnramAdm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopSteps
theorem solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (hT : Nonempty (LocTied l P AI)) (hR : ∀ S : TopSit P, S.Real) :
    GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.AdmChiOneUnramified P := by
  intro K LL n r emb D Γ hst hgal h1 h2 h3 X _ _ _
  let S : TopSit P :=
    { K := K, LL := LL, n := n, r := r, nz := ⟨GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.letters_ne_zero hst⟩, emb := emb, D := D, Γ := Γ,
      hyp := ⟨hst, hgal, h1, h2, h3⟩ }
  have hcrys : S.CrysCalc := GlobalTheory.T.crystalline_sums_twists_characters_expected_jumps AI hT S
  have hcl : S.Closed := GlobalTheory.AdmClosure.admissible_closed S
  have hstd : S.StdAdm := StdAdm.stdAdm S hcrys hcl
  have hL : S.Lem0 (S.Γ.Wchi 1) := (GlobalTheory.AdmClasses.admissibleLocalSituation_admissible_classes S hcl hstd).2 1 le_rfl S.D.one_le_letterBlockLength
  have hb : S.ResBound (S.Γ.Wchi 1) 1 := (CharBound.resBound_chars S (hR S)).2 hL
  have hu : S.UnrAdm := GlobalTheory.UnramAdm.unramified_admissible S hcrys hcl hstd hL
  exact ChiOne.cls_eq_homModInertia S hL hb hu X
