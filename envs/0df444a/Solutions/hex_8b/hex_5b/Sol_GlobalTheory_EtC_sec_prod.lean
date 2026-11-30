-- Prove2me | solution 1 for GlobalTheory.EtC.sec_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:25.984653+00:00
-- url     : https://prove2.me/submissions/2dae00f2-b365-4036-92c9-911510291ab0

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_c4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSpecProdBijective
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_EtC_SecProd_res_comp
import Theorems.hex_f2.hex_14.Thm_GlobalTheory_EtC_SecProd_res_id
import Theorems.hex_3d.hex_26.Thm_GlobalTheory_EtC_SecProd_sec_empty
import Theorems.hex_70.hex_1d.Thm_GlobalTheory_EtC_SecProd_empty_of_fac
import Theorems.hex_97.hex_56.Thm_GlobalTheory_EtC_SecProd_facSieve_mem
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_EtC_sec_ext_glue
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



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open SecProd
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A B : Type) [CommRing A] [CommRing B] (F : Shv R),
    Function.Bijective fun s : Sec F (Spec (CommRingCat.of (A × B))) =>
      (Sec.res (Spec.map (CommRingCat.ofHom (RingHom.fst A B))) s,
        Sec.res (Spec.map (CommRingCat.ofHom (RingHom.snd A B))) s) := by
  intro R _ A B _ _ F
  constructor
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    apply (sec_ext_glue R F _).1 a b
    refine ⟨facSieve A B, facSieve_mem A B, ?_⟩
    rintro W g (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · rw [res_comp, res_comp, hab.1]
    · rw [res_comp, res_comp, hab.2]
  · rintro ⟨s1, s2⟩
    classical
    let i1 := Spec.map (CommRingCat.ofHom (RingHom.fst A B))
    let i2 := Spec.map (CommRingCat.ofHom (RingHom.snd A B))
    let s : ∀ (V : Scheme.{0}) (g : V ⟶ Spec (CommRingCat.of (A × B))), (facSieve A B).arrows g → Sec F V :=
      fun V g hg => if h : ∃ w, g = w ≫ i1 then Sec.res h.choose s1 else Sec.res (hg.resolve_left h).choose s2
    have key1 : ∀ V g (w : V ⟶ Spec (CommRingCat.of A)) (e : g = w ≫ i1) hg, s V g hg = Sec.res w s1 := by
      intro V g w e hg
      have h : ∃ w', g = w' ≫ i1 := ⟨w, e⟩
      simp only [s, dif_pos h]
      congr 1
      exact (cancel_mono i1).1 (h.choose_spec.symm.trans e)
    have key2 : ∀ V g (w : V ⟶ Spec (CommRingCat.of B)) (e : g = w ≫ i2) hg, s V g hg = Sec.res w s2 := by
      intro V g w e hg
      by_cases h : ∃ w', g = w' ≫ i1
      · haveI := empty_of_fac A B h.choose w (h.choose_spec.symm.trans e)
        exact sec_empty F V _ _
      · simp only [s, dif_neg h]
        congr 1
        exact (cancel_mono i2).1 ((hg.resolve_left h).choose_spec.symm.trans e)
    have hs : ∀ (V W : Scheme.{0}) (g : V ⟶ _) (k : W ⟶ V) (hg : (facSieve A B).arrows g),
        Sec.res k (s V g hg) = s W (k ≫ g) ((facSieve A B).downward_closed hg k) := by
      intro V W g k hg
      have hg' := hg
      rcases hg' with ⟨w, e⟩ | ⟨w, e⟩
      · rw [key1 V g w e hg, key1 W _ (k ≫ w) (by rw [e, Category.assoc]) ((facSieve A B).downward_closed hg k), res_comp]
      · rw [key2 V g w e hg, key2 W _ (k ≫ w) (by rw [e, Category.assoc]) ((facSieve A B).downward_closed hg k), res_comp]
    obtain ⟨a, ha⟩ := (sec_ext_glue R F _).2 _ (facSieve_mem A B) s hs
    refine ⟨a, Prod.ext ?_ ?_⟩
    · change Sec.res i1 a = s1
      have h1 : (facSieve A B).arrows i1 := Or.inl ⟨𝟙 _, (Category.id_comp _).symm⟩
      rw [ha _ i1 h1, key1 _ i1 (𝟙 _) (Category.id_comp _).symm h1, res_id]
    · change Sec.res i2 a = s2
      have h2 : (facSieve A B).arrows i2 := Or.inr ⟨𝟙 _, (Category.id_comp _).symm⟩
      rw [ha _ i2 h2, key2 _ i2 (𝟙 _) (Category.id_comp _).symm h2, res_id]
end GlobalTheory.EtC
