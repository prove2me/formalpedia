-- Prove2me | solution 1 for UpperTheory.equiv_of_affine_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:28:19.175189+00:00
-- url     : https://prove2.me/submissions/f1e4e351-72bb-474c-abb4-6691bc9cb2bc

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafMapMonoEpiIsoStatement
import Definitions.hex_f9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIsoStatement
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfAffineBijective
import Theorems.hex_c9.hex_a5.Thm_GlobalTheory_T_chains_iso_of_free_iso
import Theorems.hex_76.hex_2e.Thm_GlobalTheory_T_freeEtaleModuleSheaf_map_mono_epi_iso
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
open CochainComplex CochainComplex.HomComplex
namespace UpperTheory.EquivOfAffineBijective₂
private lemma hk_id (R : Type) [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ) (x : HK R K F n) :
    HK.pull R (𝟙 K) F n x = x := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  refine congrArg CohomologyClass.mk (Cocycle.ext ?_)
  simp [zcomp]
private lemma hk_comp (R : Type) [CommRing R] {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ)
    (x : HK R M F n) : HK.pull R (f ≫ g) F n x = HK.pull R f F n (HK.pull R g F n x) := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  refine congrArg CohomologyClass.mk (Cocycle.ext ?_)
  simp [zcomp, Cochain.ofHom_comp]
private lemma loc_of_affine (U : Scheme.{0}) (p : ∀ V : Scheme.{0}, (V ⟶ U) → Prop)
    (h : ∀ (A : Scheme.{0}), IsAffine A → ∀ (c : A ⟶ U) (W : Scheme.{0}) (k : W ⟶ A), p W (k ≫ c)) : Loc U p := by
  refine ⟨Sieve.ofArrows _ U.affineCover.f,
    Scheme.zariskiTopology_le_etaleTopology _ U.affineCover.mem_grothendieckTopology, ?_⟩
  rintro V g ⟨A, k, c, ⟨i⟩, rfl⟩
  exact h _ (by dsimp [Scheme.affineCover]; infer_instance) _ _ _
end UpperTheory.EquivOfAffineBijective₂
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
open CochainComplex CochainComplex.HomComplex
open UpperTheory.EquivOfAffineBijective₂
namespace UpperTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (F : Shv R) {P Q : PSh} (f : P ⟶ Q), (∀ T : Scheme.{0}, IsAffine T → Function.Bijective (f.app (op T))) → Eqv R (disc.map f) F := by
  intro R _ F P Q f hf
  have hiso : IsIso ((free R).map f) := by
    refine (GlobalTheory.T.freeEtaleModuleSheaf_map_mono_epi_iso R f).2.2 (fun U y => ?_) (fun U x x' hxx => ?_)
    · refine loc_of_affine U _ fun A hA c W k => ?_
      obtain ⟨x, hx⟩ := (hf A hA).2 (Q.map c.op y)
      refine ⟨P.map k.op x, ?_⟩
      rw [FunctorToTypes.naturality, hx, op_comp, FunctorToTypes.map_comp_apply]
    · refine loc_of_affine U _ fun A hA c W k => ?_
      have h1 : P.map c.op x = P.map c.op x' := by
        apply (hf A hA).1
        rw [FunctorToTypes.naturality, FunctorToTypes.naturality, hxx]
      rw [op_comp, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply, h1]
  have hc : IsIso ((chains R).map (disc.map f)) := GlobalTheory.T.chains_iso_of_free_iso R _ fun _ => hiso
  intro n
  refine Function.bijective_iff_has_inverse.2 ⟨HK.pull R (inv ((chains R).map (disc.map f))) F n, fun x => ?_, fun x => ?_⟩
  · change HK.pull R (inv ((chains R).map (disc.map f))) F n (HK.pull R ((chains R).map (disc.map f)) F n x) = x
    rw [← hk_comp, IsIso.inv_hom_id, hk_id]
  · change HK.pull R ((chains R).map (disc.map f)) F n (HK.pull R (inv ((chains R).map (disc.map f))) F n x) = x
    rw [← hk_comp, IsIso.hom_inv_id, hk_id]
end UpperTheory
