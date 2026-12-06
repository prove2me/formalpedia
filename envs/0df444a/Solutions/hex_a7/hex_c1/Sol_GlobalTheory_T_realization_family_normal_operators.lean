-- Prove2me | solution 1 for GlobalTheory.T.realization_family_normal_operators
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:10:38.36584+00:00
-- url     : https://prove2.me/submissions/067a6e87-128d-450d-a144-738af5afac87

import Mathlib
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Theorems.hex_76.hex_f5.Thm_GlobalTheory_DefiniteOps_exists_normalFam
import Theorems.hex_a6.hex_6c.Thm_GlobalTheory_DefiniteOps_fixed_of_mem
import Theorems.hex_23.hex_97.Thm_GlobalTheory_DefiniteOps_hkF_eq
import Theorems.hex_15.hex_fd.Thm_GlobalTheory_DefiniteOps_opOf_add
import Theorems.hex_38.hex_03.Thm_GlobalTheory_DefiniteOps_opOf_single_smul
import Theorems.hex_bd.hex_71.Thm_GlobalTheory_DefiniteOps_opOf_zero
import Theorems.hex_fe.hex_10.Thm_GlobalTheory_DefiniteOps_single_mem_adj
import Theorems.hex_bf.hex_29.Thm_GlobalTheory_DefiniteOps_supp_rep
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_IdemSupport_commute_of_suppF
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_1f.hex_4f.Thm_GlobalTheory_SplitHeckeAdj_eq_conj_of_isConjPl
import Theorems.hex_95.hex_06.Thm_GlobalTheory_T_sphericalHeckeCombinations_commute_fixedVectors
import Theorems.hex_a3.hex_c7.Thm_GlobalTheory_T_sphericalHecke_conjPlace_eq_dualLabel
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_T_spherical_label_operators_on_hyperspecial_fixed_vectors
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
theorem opOf_comm {V : HSp D} {M : Type} [AddCommGroup M] [Module ℂ M] (π : GA D V →* Module.End ℂ M) (P P' : Pl D.host.E)
    (c c' : List ℤ →₀ ℂ) (u : M) (hu : ∀ k ∈ hyp V P, π k u = u) :
    opOf π P c (opOf π P' c' u) = opOf π P' c' (opOf π P c u) := by
  obtain ⟨e, f, hP⟩ := (supported_group_and_prime_idempotents V).2.1 P
  obtain ⟨e', f', hP'⟩ := (supported_group_and_prime_idempotents V).2.1 P'
  rcases ((supported_group_and_prime_idempotents V).2.2.1 P e f hP).2.2.2.2 P' e' f' hP' with h | ⟨-, h | h⟩
  · have : Commute (opOf π P c) (opOf π P' c') := by
      refine Commute.sum_left _ _ _ fun d _ => Commute.sum_right _ _ _ fun d' _ => ?_
      refine Commute.smul_left (Commute.smul_right ?_ _) _
      refine Commute.sum_left _ _ _ fun γ hγ => Commute.sum_right _ _ _ fun γ' hγ' => ?_
      exact (commute_of_suppF V h (supp_rep d hP γ hγ) (supp_rep d' hP' γ' hγ')).map π
    exact LinearMap.congr_fun this.eq u
  · rw [h]; exact GlobalTheory.T.sphericalHeckeCombinations_commute_fixedVectors V P c c' M π u hu
  · rw [eq_conj_of_isConjPl h, (GlobalTheory.T.sphericalHecke_conjPlace_eq_dualLabel V P).2.2 c' M π u hu,
      (GlobalTheory.T.sphericalHecke_conjPlace_eq_dualLabel V P).2.2 c' M π _ ((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).2.1 c M π u hu)]
    exact GlobalTheory.T.sphericalHeckeCombinations_commute_fixedVectors V P c _ M π u hu
end GlobalTheory.DefiniteOps
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
theorem side (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (L : LevDat D.host.E ℂ V.rank) (hβ : IsSDFrame V β Λ 1) (ok : Pl D.host.E → Prop)
    (hok : ∀ P, ok P → ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ P ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP P)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (ρ : GQ V →* Module.End ℂ W)
    (hρ : ∀ γ u u', inner ℂ (ρ γ u) (ρ γ u') = inner ℂ u u') {I : Type} [Fintype I] (y : I → Bridge.Gf V)
    (hy : Bridge.IsReps (Bridge.ratF V) (levEnv V β L).J y)
    (hfin : ∀ i, Finite (Bridge.stab (Bridge.ratF V) (levEnv V β L).J (y i))) (M : HMod (Bridge.Gf V → W))
    (hM : M.Is (Bridge.AdForms (Bridge.ratF V) ρ (levEnv V β L).J (levEnv V β L).χ)
      (Bridge.adInner (Bridge.ratF V) (levEnv V β L).J y)) :
    ∃ h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ M.H,
      (∀ P, ok P → ∀ c x, M.e (h P c x) = hkF V P c (M.e x)) ∧ NormalFam ok h := by
  refine hβ.elim fun n hn => ?_
  have hn' : IsBaseFrame V β Λ 1 := (one_pow n : (1 : ℕ) ^ n = 1) ▸ hn
  refine (exists_normalFam M _ _ hM ok (opOf (rtr (fin V) W)) (opOf_zero _) (opOf_add _) (opOf_single_smul _)
    (fun P P' hP c c' F hF => opOf_comm _ P P' c c' F (fixed_of_mem V β Λ L hn' P (hok P hP) ρ F hF))
    (fun P hP d F hF => single_mem_adj V β Λ L hn' P (hok P hP) ρ hρ y hy hfin d F hF)).imp fun h hh => ?_
  exact ⟨fun P hP c x => (hh.1 P hP c x).trans (hkF_eq V P c _).symm, hh.2⟩
end GlobalTheory.DefiniteOps
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
theorem definite_ops : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (_F : Face D A), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → (∀ t, ∃ h, IsOpsX R t h ∧ NormalFam (Good R t) h) ∧ ∀ i t, ∃ h, IsOpsV R i t h ∧ NormalFam (Good R t) h := by
  intro D G _ _ Pl0 T A Ks _ _ _ R _ hL _ hM
  refine ⟨fun t => ?_, fun i t => ?_⟩
  · exact side D.sp.X' R.βX R.ΛX (R.datXt t) hL.βX (Good R t) (fun _ h => h) R.cX.coef.ρ (fun γ => hM.cX.2.1 γ)
      (R.B.R t).pres.y (R.B.R t).pres.reps (fun c => Finite.of_equiv _ ((R.B.R t).pres.stabI c).toEquiv) (R.HX t) (hM.HX t)
  · exact side (Vc D i) (R.βV i) (R.ΛV i) (R.datVt i t) (hL.βV i) (Good R t) (fun _ h => h) (R.cV i).coef.ρ
      (fun γ => (hM.cV i).2.1 γ) (R.B.L i t).pres.y (R.B.L i t).pres.reps
      (fun c => Finite.of_equiv _ ((R.B.L i t).pres.stabI c).toEquiv) (R.HV i t) (hM.HV i t)
end GlobalTheory.DefiniteOps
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → (∀ t, ∃ h, IsOpsX R t h ∧ NormalFam (Good R t) h) ∧ ∀ i t, ∃ h, IsOpsV R i t h ∧ NormalFam (Good R t) h := by
  first | exact @GlobalTheory.DefiniteOps.definite_ops | exact GlobalTheory.DefiniteOps.definite_ops | (intros; apply GlobalTheory.DefiniteOps.definite_ops <;> assumption)
