-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:19:51.561105+00:00
-- url     : https://prove2.me/submissions/b0ae61d3-f584-4161-b325-6d14a6c4bfe3

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
namespace GlobalTheory.Cut.ShaBound
theorem _root_.solution : ∃ p : KOG O 1 →+ (Fin (finrank ℤ_[l] O) → QZ l), Function.Bijective p ∧
    ∀ (z : ℤ_[l]) (x : KOG O 1), p (algebraMap ℤ_[l] O z • x) = z • p x := by
  let K := FractionRing O
  have hi : Function.Injective (algebraMap ℤ_[l] K) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[l] O K]
    exact (IsFractionRing.injective O K).comp (algebraMap_inj O)
  letI : Algebra ℚ_[l] K := (IsFractionRing.lift (K := ℚ_[l]) hi).toAlgebra
  haveI : IsScalarTower ℤ_[l] ℚ_[l] K := IsScalarTower.of_algebraMap_eq fun z =>
    (IsFractionRing.lift_algebraMap hi z).symm
  let b := Module.finBasis ℤ_[l] O
  let B := b.localizationLocalization ℚ_[l] (nonZeroDivisors ℤ_[l]) K
  let φ : (Fin 1 → K) →+ (Fin (finrank ℤ_[l] O) → QZ l) :=
    { toFun := fun v j => QZ.mk l (B.repr (v 0) j)
      map_zero' := by funext j; simp [QZ.mk]; rfl
      map_add' := fun u v => by funext j; simp [QZ.mk]; rfl }
  have hφ : ∀ v, φ v = 0 ↔ v ∈ stdG O K 1 := by
    intro v
    have h1 : φ v = 0 ↔ ∀ j, B.repr (v 0) j ∈ Set.range (algebraMap ℤ_[l] ℚ_[l]) := by
      rw [funext_iff]
      exact forall_congr' fun j => Submodule.Quotient.mk_eq_zero _
    rw [h1, ← B.mem_span_iff_repr_mem ℤ_[l], Basis.localizationLocalization_span]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨fun _ => u, ?_⟩
      funext j
      rw [Subsingleton.elim j 0]
      exact hu
    · rintro ⟨u, rfl⟩
      exact ⟨u 0, rfl⟩
  let p : KOG O 1 →+ (Fin (finrank ℤ_[l] O) → QZ l) :=
    QuotientAddGroup.lift (stdG O K 1).toAddSubgroup φ fun v hv => (hφ v).2 hv
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · refine (injective_iff_map_eq_zero p).2 ?_
    intro x hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hφ v).1 hx)
  · intro y
    choose x hx using fun j => Submodule.Quotient.mk_surjective (ZlSub l) (y j)
    refine ⟨Submodule.Quotient.mk fun _ => B.equivFun.symm x, ?_⟩
    funext j
    show QZ.mk l (B.equivFun (B.equivFun.symm x) j) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hx j
  · intro z x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    funext j
    show QZ.mk l (B.repr (algebraMap ℤ_[l] O z • v 0) j) = QZ.mk l (z • B.repr (v 0) j)
    rw [algebraMap_smul, ← algebraMap_smul ℚ_[l] z, map_smul, Finsupp.smul_apply, algebraMap_smul]
end GlobalTheory.Cut.ShaBound
