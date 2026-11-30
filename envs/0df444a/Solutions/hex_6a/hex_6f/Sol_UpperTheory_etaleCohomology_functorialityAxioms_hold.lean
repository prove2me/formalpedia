-- Prove2me | solution 1 for UpperTheory.etaleCohomology_functorialityAxioms_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:42:33.574453+00:00
-- url     : https://prove2.me/submissions/0e1fdde9-7b85-43e1-adc2-150c899cf98c

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCoverStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff
import Definitions.hex_53.hex_e3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomologyFunctorialityAxiomsHold
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_1a.hex_ea.Thm_GlobalTheory_EtC_SchCls_res_comp
import Theorems.hex_e8.hex_49.Thm_GlobalTheory_StrictHensel_strictlyHenselian_iff
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_sections_exactness
import Theorems.hex_78.hex_ac.Thm_GlobalTheory_T_cocycle_ev_d_eq_zero_and_mk_eq_zero_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_T_etaleLocally_iff_affine_etale_point_cover
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace UpperTheory.Cb.SHAcyc
private theorem map_res {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U)
    (x : Sec F U) : Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) :=
  congrArg (fun h => h.hom x) (φ.hom.naturality g.op)
private theorem res_comp {R : Type} [CommRing R] {F : Shv R} {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U)
    (x : Sec F U) : Sec.res (k ≫ g) x = Sec.res k (Sec.res g x) := by
  change (F.obj.map (k ≫ g).op).hom x = _
  rw [op_comp, Functor.map_comp]
  rfl
private theorem res_id {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.res (𝟙 U) x = x := by
  change (F.obj.map (𝟙 U).op).hom x = x
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl
private theorem exists_section (A : Type) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {V : Scheme.{0}} [IsAffine V]
    (g : V ⟶ Spec (CommRingCat.of A)) [Etale g] (v : V)
    (hv : g v = (IsLocalRing.closedPoint A : PrimeSpectrum A)) :
    ∃ σ : Spec (CommRingCat.of A) ⟶ V, σ ≫ g = 𝟙 _ := by
  let φ : CommRingCat.of A ⟶ Γ(V, ⊤) := Spec.preimage (V.isoSpec.inv ≫ g)
  have hφ : Spec.map φ = V.isoSpec.inv ≫ g := Spec.map_preimage _
  have hE : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  letI : Algebra A Γ(V, ⊤) := φ.hom.toAlgebra
  haveI : Algebra.Etale A Γ(V, ⊤) :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hE)
  let y : Spec Γ(V, ⊤) := V.isoSpec.hom v
  have hy : Spec.map φ y = (IsLocalRing.closedPoint A : PrimeSpectrum A) := by
    rw [hφ, Scheme.Hom.comp_apply, ← hv]
    congr 1
    change (V.isoSpec.hom ≫ V.isoSpec.inv) v = v
    simp
  have hq : (PrimeSpectrum.asIdeal y).comap (algebraMap A Γ(V, ⊤)) = IsLocalRing.maximalIdeal A :=
    congrArg PrimeSpectrum.asIdeal hy
  haveI : (PrimeSpectrum.asIdeal y).IsPrime := PrimeSpectrum.isPrime y
  obtain ⟨s, -⟩ := (GlobalTheory.StrictHensel.strictlyHenselian_iff A).2 ⟨inferInstance, inferInstance⟩
    Γ(V, ⊤) (PrimeSpectrum.asIdeal y) hq
  refine ⟨Spec.map (CommRingCat.ofHom s.toRingHom) ≫ V.isoSpec.inv, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  have : φ ≫ CommRingCat.ofHom s.toRingHom = 𝟙 _ := by
    ext a
    exact s.commutes a
  rw [this, Spec.map_id]
end UpperTheory.Cb.SHAcyc
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open UpperTheory.Cb.SHAcyc
namespace UpperTheory
theorem _root_.solution : GlobalTheory.EtC.B2 := by
  intro R _ A _ hA F n hn
  obtain ⟨hH, hS⟩ := hA
  haveI := hH
  suffices h : ∀ x : H R (sp A) F n, x = 0 from ⟨fun a b => by rw [h a, h b]⟩
  intro x
  obtain ⟨α, rfl⟩ := x.mk_surjective
  have hz := (GlobalTheory.T.cocycle_ev_d_eq_zero_and_mk_eq_zero_iff R (Spec (CommRingCat.of A)) (res R F) (n - 1) n (n + 1) (by ring) rfl).2 α
  have hloc := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness R F (Spec (CommRingCat.of A))).2.2.1 (n - 1) n (n + 1) hn (by ring) _ rfl hz.1
  have hpts := (GlobalTheory.T.etaleLocally_iff_affine_etale_point_cover (Spec (CommRingCat.of A)) _ (by
    rintro V W g k ⟨y, hy⟩
    refine ⟨Sec.res k y, ?_⟩
    rw [map_res, hy, res_comp])).1 hloc
  obtain ⟨V, g, hV, hg, ⟨v, hv⟩, y, hy⟩ := hpts (IsLocalRing.closedPoint A : PrimeSpectrum A)
  obtain ⟨σ, hσ⟩ := exists_section A g v hv
  refine hz.2.2 ⟨Sec.res σ y, ?_⟩
  rw [map_res, hy, ← res_comp, hσ, res_id]
end UpperTheory
