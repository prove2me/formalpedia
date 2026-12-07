-- Prove2me | solution 1 for GlobalTheory.SeriesTie.nonempty_algHom_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:30.382883+00:00
-- url     : https://prove2.me/submissions/645a26fa-7f4e-46b5-826e-22755bb3af28

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeRealRdIff
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeriesTie
theorem _root_.solution (R S κ : Type) [CommRing R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [FaithfulSMul R S] [Field κ] [IsAlgClosed κ] [Algebra R κ] : Nonempty (S →ₐ[R] κ) := by
  let p : Ideal R := RingHom.ker (algebraMap R κ)
  haveI : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S) p (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective R S)]; exact bot_le)
  haveI : P.LiesOver p := ⟨hPp.symm⟩
  letI : Algebra (R ⧸ p) κ := (RingHom.kerLift (algebraMap R κ)).toAlgebra
  haveI : FaithfulSMul (R ⧸ p) κ := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective _)
  haveI : IsScalarTower R (R ⧸ p) κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral (R ⧸ p) (S ⧸ P) := inferInstance
  let f : (S ⧸ P) →ₐ[R ⧸ p] κ := IsAlgClosed.lift
  exact ⟨(f.restrictScalars R).comp (Ideal.Quotient.mkₐ R P)⟩
end GlobalTheory.SeriesTie
