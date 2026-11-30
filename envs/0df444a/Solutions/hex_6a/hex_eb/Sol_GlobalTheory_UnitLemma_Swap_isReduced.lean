-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.isReduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:09:06.141143+00:00
-- url     : https://prove2.me/submissions/4ed00059-e83a-4321-bfb5-beaf9b233387

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_bd.hex_84.Thm_GlobalTheory_UnitLemma_Swap_chi_dvd
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (g : C) (hs : (LinearMap.mulLeft E g).charpoly.Separable) : IsReduced C := by
  classical
  have hint : IsIntegral E g := IsIntegral.of_finite E g

  have hμ : (LinearMap.mulLeft E g).charpoly ∣ minpoly E g := chi_dvd g hs _ (minpoly.aeval E g)
  have hdeg : Module.finrank E C ≤ (minpoly E g).natDegree := by
    rw [← LinearMap.charpoly_natDegree (LinearMap.mulLeft E g)]
    exact Polynomial.natDegree_le_of_dvd hμ (minpoly.ne_zero hint)
  have htop : Algebra.adjoin E ({g} : Set C) = ⊤ := by
    have h1 : Module.finrank E (Algebra.adjoin E ({g} : Set C)) = (minpoly E g).natDegree :=
      (Algebra.adjoin.powerBasis hint).finrank
    have h2 : Module.finrank E (Subalgebra.toSubmodule (Algebra.adjoin E ({g} : Set C))) =
        (minpoly E g).natDegree := (Subalgebra.finrank_toSubmodule _).trans h1
    apply Algebra.toSubmodule_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (hdeg.trans h2.ge)

  have hss : Module.End.IsSemisimple (LinearMap.mulLeft E g) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree (LinearMap.aeval_self_charpoly _)
  have hlm : Algebra.lmul E C g = LinearMap.mulLeft E g := by
    ext x
    simp
  refine ⟨fun x hx => ?_⟩
  have hxmem : x ∈ Algebra.adjoin E ({g} : Set C) := by
    rw [htop]
    exact Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hxmem
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hxmem
  have hsp : Module.End.IsSemisimple (Algebra.lmul E C (aeval g p)) := by
    rw [← Polynomial.aeval_algHom_apply, hlm]
    exact Module.End.IsSemisimple.aeval hss p
  have hnil : IsNilpotent (Algebra.lmul E C (aeval g p)) := hx.map (Algebra.lmul E C)
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hsp
  exact Algebra.lmul_injective (h0.trans (map_zero _).symm)
end GlobalTheory.UnitLemma.Swap
