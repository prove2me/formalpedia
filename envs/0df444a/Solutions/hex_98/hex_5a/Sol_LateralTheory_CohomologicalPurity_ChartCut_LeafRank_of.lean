-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ChartCut.LeafRank_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:40:51.038131+00:00
-- url     : https://prove2.me/submissions/fb77c85e-993e-4327-be25-5dc5fcd4bff2

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
import Theorems.hex_2c.hex_ae.Thm_LateralTheory_CohomologicalPurity_LeafRankPf_finrank_tensor_surj
import Theorems.hex_96.hex_2b.Thm_LateralTheory_CohomologicalPurity_LeafRankPf_finrank_tensor_cotangent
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
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafRankPf
namespace LateralTheory.CohomologicalPurity.LeafRankPf
namespace _root_.LateralTheory.CohomologicalPurity.ChartCut
theorem _root_.solution : LateralTheory.CohomologicalPurity.ChartCut.LeafRank := by
  intro e d R A _ _ _ I p _ hIp hA hB
  have hk : ∀ a ∈ I, algebraMap A p.ResidueField a = 0 := fun a ha =>
    Ideal.algebraMap_residueField_eq_zero.mpr (hIp ha)
  letI : Algebra (A ⧸ I) p.ResidueField := (Ideal.Quotient.lift I (algebraMap A p.ResidueField) hk).toAlgebra
  haveI : IsScalarTower A (A ⧸ I) p.ResidueField := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  have hsurj : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) hIp)
  haveI : Nontrivial A := (Ideal.Quotient.mk I).domain_nontrivial
  haveI : Algebra.IsStandardSmooth R A := hA.isStandardSmooth
  haveI : Algebra.IsStandardSmooth R (A ⧸ I) := hB.isStandardSmooth
  have rA : Module.finrank A Ω[A⁄R] = e + d := Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (e + d))
  have rB : Module.finrank (A ⧸ I) Ω[(A ⧸ I)⁄R] = e := Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential e)
  have eqv := AlgebraTensorModule.cancelBaseChange A (A ⧸ I) p.ResidueField p.ResidueField Ω[A⁄R]
  have h1 : Module.finrank p.ResidueField (p.ResidueField ⊗[A] ((A ⧸ I) ⊗[A] Ω[A⁄R])) = e + d := by
    rw [finrank_tensor_surj hsurj, LinearEquiv.finrank_eq eqv, Module.finrank_baseChange, rA]
  have h2 : Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[(A ⧸ I)⁄R]) = e := by
    rw [finrank_tensor_surj hsurj, Module.finrank_baseChange, rB]
  have hK : RingHom.ker (algebraMap A (A ⧸ I)) = I := Ideal.mk_ker
  have h3 : Module.finrank p.ResidueField (p.ResidueField ⊗[A] I) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[A] (RingHom.ker (algebraMap A (A ⧸ I))).Cotangent) := by
    rw [← finrank_tensor_cotangent _ (by rw [hK]; exact hk), hK]
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := R) (P := A) (A := A ⧸ I) hsurj).mp inferInstance
  have e0 : Function.Exact (KaehlerDifferential.kerCotangentToTensor R A (A ⧸ I))
      ((KaehlerDifferential.mapBaseChange R A (A ⧸ I)).restrictScalars A) :=
    KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R A (A ⧸ I) hsurj
  have s0 : Function.Surjective ((KaehlerDifferential.mapBaseChange R A (A ⧸ I)).restrictScalars A) :=
    KaehlerDifferential.mapBaseChange_surjective R A (A ⧸ I) hsurj
  set f := (KaehlerDifferential.kerCotangentToTensor R A (A ⧸ I)).baseChange p.ResidueField
  set g := ((KaehlerDifferential.mapBaseChange R A (A ⧸ I)).restrictScalars A).baseChange p.ResidueField
  have hex : Function.Exact f g := by
    simpa only [f, g, LinearMap.baseChange_eq_ltensor] using lTensor_exact p.ResidueField e0 s0
  have hg : Function.Surjective g := by
    simpa only [g, LinearMap.baseChange_eq_ltensor] using LinearMap.lTensor_surjective p.ResidueField s0
  have hf : Function.Injective f := by
    have hc : (l.baseChange p.ResidueField).comp f = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hl, LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (g := l.baseChange p.ResidueField) (fun x => by
      simpa using LinearMap.congr_fun hc x)
  have : CompatibleSMul A (A ⧸ I) p.ResidueField ((A ⧸ I) ⊗[A] Ω[A⁄R]) :=
    CompatibleSMul.of_algebraMap_surjective _ _ hsurj
  haveI : Module.Finite p.ResidueField (p.ResidueField ⊗[A] ((A ⧸ I) ⊗[A] Ω[A⁄R])) :=
    Module.Finite.equiv ((LinearEquiv.restrictScalars p.ResidueField
      (equivOfCompatibleSMul A (A ⧸ I) p.ResidueField p.ResidueField ((A ⧸ I) ⊗[A] Ω[A⁄R])).symm).trans
      eqv).symm
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, hex.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf,
    h1, h2] at hrk
  rw [h3]; omega
end _root_.LateralTheory.CohomologicalPurity.ChartCut
end LateralTheory.CohomologicalPurity.LeafRankPf
