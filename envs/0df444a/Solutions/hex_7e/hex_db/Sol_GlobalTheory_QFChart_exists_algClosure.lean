-- Prove2me | solution 1 for GlobalTheory.QFChart.exists_algClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:07:48.805667+00:00
-- url     : https://prove2.me/submissions/ad39c4c4-5451-4327-9cd7-abd7414e8b8f

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensOfDataFrom
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiFiniteTautologicalChartOfSeparation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.QFChart
variable {O V K : Type} [CommRing O] [CommRing V] [Field K]
namespace GlobalTheory.QFChart
theorem _root_.solution [IsLocalRing O] [IsAlgClosed K] (θ : O →+* K) (hθ : ∀ a ∈ maximalIdeal O, θ a = 0) :
    ∃ k₀ : Subfield K, IsAlgClosed k₀ ∧ (∀ a, θ a ∈ k₀) ∧
      ∀ z ∈ k₀, θ.IsIntegralElem z ∧ ∀ A : Subring K, (∀ a, θ a ∈ A) → z ∈ A → z⁻¹ ∈ A := by
  let : Algebra (ResidueField O) K := (Ideal.Quotient.lift (maximalIdeal O) θ hθ).toAlgebra
  have e : ∀ a, algebraMap (ResidueField O) K (residue O a) = θ a := fun _ => rfl
  refine ⟨(algebraicClosure (ResidueField O) K).toSubfield, (algebraicClosure.isAlgClosure (ResidueField O) K).isAlgClosed,
    fun a => e a ▸ (algebraicClosure (ResidueField O) K).algebraMap_mem _, fun z hz => ⟨?_, fun A hA hzA => ?_⟩⟩
  · have h : IsIntegral (ResidueField O) z := (mem_algebraicClosure_iff'.1 hz)
    obtain ⟨P, hP, hPz⟩ := h
    obtain ⟨P₀, h₀, -, h₂⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.mem_lifts_of_surjective (residue_surjective (R := O)) P) hP
    refine ⟨P₀, h₂, ?_⟩
    rw [← h₀, Polynomial.eval₂_map] at hPz
    exact hPz
  · let B : Subalgebra (ResidueField O) K :=
      { A with algebraMap_mem' := fun r => by obtain ⟨a, rfl⟩ := residue_surjective r; exact hA a }
    exact B.inv_mem_of_algebraic (x := ⟨z, hzA⟩) (mem_algebraicClosure_iff.1 hz)
end GlobalTheory.QFChart
