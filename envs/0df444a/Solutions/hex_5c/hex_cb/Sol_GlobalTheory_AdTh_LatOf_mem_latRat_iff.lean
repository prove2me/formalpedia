-- Prove2me | solution 1 for GlobalTheory.AdTh.LatOf.mem_latRat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:53:55.859683+00:00
-- url     : https://prove2.me/submissions/14dfbb26-2470-4256-988a-d94ae54b2711

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Theorems.hex_c6.hex_a3.Thm_GlobalTheory_AdTh_LatOf_smul_mem_aMul
import Theorems.hex_ca.hex_e2.Thm_GlobalTheory_AdTh_LatOf_aMul_induction
import Theorems.hex_07.hex_73.Thm_GlobalTheory_AdTh_LatOf_genMap_transpose
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.LatOf
open GlobalTheory.LatVac
variable {D : D7}
namespace GlobalTheory.AdTh.LatOf
theorem _root_.solution (S T : HSp D) (hS : S.gram = 1) {Λ Λ' : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (hs : ∀ v, v ∈ Λ' ↔ star v ∈ Λ)
    (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    γ ∈ latRat S T (Λ : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) ↔
      γᵀ ∈ tens Λ' (aMul ΛT) := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨a, ha, s, hs', t, ht, rfl⟩ := hw
      rw [genMap_transpose S T hS]
      exact AddSubgroup.subset_closure ⟨_, (hs _).2 (by rwa [star_star]), _, smul_mem_aMul ha ht, rfl⟩
    | zero => rw [transpose_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [transpose_add]; exact add_mem hx hy
    | neg x _ hx => rw [transpose_neg]; exact neg_mem hx
  · intro h
    have key : ∀ y ∈ tens Λ' (aMul ΛT),
        yᵀ ∈ latRat S T (Λ : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) := by
      intro y h
      induction h using AddSubgroup.closure_induction with
      | mem w hw =>
        obtain ⟨v, hv, u, hu, rfl⟩ := hw
        refine aMul_induction (p := fun u => (vecMulVec v u)ᵀ ∈
          latRat S T (Λ : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))) ?_ ?_ ?_ hu
        · intro a ha t ht
          have e := genMap_transpose S T hS a (star v) t
          rw [star_star] at e
          rw [← e, transpose_transpose]
          exact AddSubgroup.subset_closure ⟨a, ha, _, (hs v).1 hv, t, ht, rfl⟩
        · have e : (vecMulVec v (0 : Fin T.rank → D.host.E))ᵀ = 0 := Matrix.ext fun _ _ => mul_zero _
          rw [e]; exact zero_mem _
        · intro x y hx hy
          rw [vecMulVec_add, transpose_add]; exact add_mem hx hy
      | zero => rw [transpose_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [transpose_add]; exact add_mem hx hy
      | neg x _ hx => rw [transpose_neg]; exact neg_mem hx
    exact key _ h
end GlobalTheory.AdTh.LatOf
