-- Prove2me | solution 1 for P2M_GlobalTheory_ProdSubquot_nontrivial_of_prod__a68ac37b7d22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:25:08.377735+00:00
-- url     : https://prove2.me/submissions/abc398ad-e02b-4953-9d9a-59a3097bfd3e

import Mathlib
import Definitions.hex_b7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSubquotientOfExactMiddleIrreducibleStatement
import Definitions.hex_30.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PropertyDescendsFiniteLengthToIrreducibleSubquotStatement
import Definitions.hex_8f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesInjectiveAndExactnessStatement
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ProdSubquot
namespace GlobalTheory.ProdSubquot
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ} (π : Irr k (r + t)) {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (σ₁ : Representation ℂ (GL (Fin r) k) X) (σ₂ : Representation ℂ (GL (Fin t) k) Y)
    (h : IsSubquotient π.π (prod₂ σ₁ σ₂)) : Nontrivial X ∧ Nontrivial Y := by
  obtain ⟨S, f, hf⟩ := h
  have := nontrivial_of_irreducible π.irr
  obtain ⟨w, hw⟩ := exists_ne (0 : π.V)
  obtain ⟨φ, rfl⟩ := hf w
  by_contra hc
  rw [not_and_or, not_nontrivial_iff_subsingleton, not_nontrivial_iff_subsingleton] at hc
  have hsub : Subsingleton (TensorProduct ℂ X Y) := by
    rcases hc with hc | hc
    · haveI := hc; infer_instance
    · haveI := hc; infer_instance
  apply hw
  have h0 : φ = 0 := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext g
    exact Subsingleton.elim _ _
  rw [h0, map_zero]
end GlobalTheory.ProdSubquot
