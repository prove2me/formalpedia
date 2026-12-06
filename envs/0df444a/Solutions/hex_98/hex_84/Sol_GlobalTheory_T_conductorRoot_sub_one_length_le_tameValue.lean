-- Prove2me | solution 1 for GlobalTheory.T.conductorRoot_sub_one_length_le_tameValue
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:26:35.898246+00:00
-- url     : https://prove2.me/submissions/e24bdcbf-3988-45f6-b7d3-e413ad11df5f

import Mathlib
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_20.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValueStatement
import Theorems.hex_a9.hex_d0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_ne_zero
import Theorems.hex_cd.hex_70.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_not_unit
import Theorems.hex_b7.hex_60.Thm_Formalism_MainNotions_TwOe_nval_map
import Theorems.hex_c8.hex_d4.Thm_GlobalTheory_CondTieChoice_l_mem_maximalIdeal
import Theorems.hex_08.hex_89.Thm_GlobalTheory_CondTieChoice_lenUnit_quot_eq
import Theorems.hex_c8.hex_08.Thm_GlobalTheory_CondTieChoice_normVal_eq_of_places
import Theorems.hex_6c.hex_62.Thm_GlobalTheory_CondTieChoice_normVal_le_tameVal
import Theorems.hex_82.hex_86.Thm_GlobalTheory_CondTieChoice_tameVal_inv_eq
import Theorems.hex_ff.hex_d7.Thm_GlobalTheory_CondTieChoice_zeta_eq_locChar
import Theorems.hex_58.hex_f7.Thm_GlobalTheory_TameCycChoice_tameCyc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
namespace GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
theorem conductor_le_tameVal : ∀ (D : D7) (C : NChoice D), NChTie D C → ∀ i : D.nd.Loc, ∀ v ∈ D.nd.Q i,
    ((lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {D.nd.zeta i v - 1}) : ℚ) : ℝ) ≤
      BlochKatoReduction.Gen.tameVal (D.ntw.l (C.twI (D.nd.w i))) (KillingConditions.psiW C (D.nd.w i)) (D.nd.plOm.1 v) := by
  intro D C hT i v hv
  obtain ⟨ψ0, -, hW, hK⟩ := hT.psi_eq
  have hl' : D.ntw.l (C.twI (D.nd.w i)) = D.nd.l i := by rw [C.twI_l, D.nd.w_l]
  have hl10 : ((D.nd.l i : ℕ) : D.nd.O i) ≠ 0 := Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.l_ne_zero D.nd i
  have hl1 : ((D.nd.l i : ℕ) : D.nd.O i) ∈ IsLocalRing.maximalIdeal (D.nd.O i) :=
    (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.l_not_unit D.nd i))
  have hl2k : ((D.nd.l i : ℕ) : D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) ∈
      IsLocalRing.maximalIdeal (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) := by
    rw [← hl']
    exact l_mem_maximalIdeal (C.twI (D.nd.w i)) (C.k' (D.nd.w i))
  haveI := C.Oe_loc (D.nd.w i)
  haveI := C.Oe_fin (D.nd.w i)
  have hl2 : ((D.nd.l i : ℕ) : C.Oe (D.nd.w i)) ∈ IsLocalRing.maximalIdeal (C.Oe (D.nd.w i)) := by
    rw [← map_natCast (algebraMap (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) (C.Oe (D.nd.w i)))]
    refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
    exact (IsLocalRing.mem_maximalIdeal _).1 hl2k (isUnit_of_map_unit _ _ hu)
  have hlO : ((D.nd.l i : ℕ) : D.ntw.O (C.twI (D.nd.w i))) ≠ 0 := by
    intro h0
    have h1 : ((D.nd.l i : ℕ) : FractionRing (D.ntw.O (C.twI (D.nd.w i)))) = 0 := by
      rw [← map_natCast (algebraMap (D.ntw.O (C.twI (D.nd.w i))) (FractionRing (D.ntw.O (C.twI (D.nd.w i))))), h0,
        map_zero]
    exact (Nat.cast_ne_zero.2 (D.nd.lPrime i).out.ne_zero) h1
  have hl20k : ((D.nd.l i : ℕ) : D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) ≠ 0 := by
    rw [← map_natCast (algebraMap (D.ntw.O (C.twI (D.nd.w i))) (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))))]
    exact (map_ne_zero_iff _ (D.ntw.Ok_inj _ _)).2 hlO
  have hl20 : ((D.nd.l i : ℕ) : C.Oe (D.nd.w i)) ≠ 0 := by
    rw [← map_natCast (algebraMap (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) (C.Oe (D.nd.w i)))]
    exact (map_ne_zero_iff _ (C.Oe_inj _)).2 hl20k
  set γ := D.nd.gam0 i v with hγ
  set φ := (C.psi' (D.nd.w i)).comp (D.ntw.art (C.twI (D.nd.w i)) (C.Q (D.nd.w i))) with hφ
  have hx1 : D.nd.embK i (((ψ0 (D.nd.w i) γ : (D.what₂.LL)ˣ) : D.what₂.LL) - 1) =
      algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) (((D.ntw.psiL i γ : (D.nd.O i)ˣ) : D.nd.O i) - 1) := by
    rw [map_sub, map_one, hK i γ, map_sub, map_one]
  have hx2 : C.embW (D.nd.w i) (((ψ0 (D.nd.w i) γ : (D.what₂.LL)ˣ) : D.what₂.LL) - 1) =
      algebraMap (C.Oe (D.nd.w i)) (FractionRing (C.Oe (D.nd.w i)))
        (algebraMap (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) (C.Oe (D.nd.w i))
          (((φ γ : (D.ntw.Ok _ _)ˣ)) - 1)) := by
    rw [map_sub, map_one, hW (D.nd.w i) γ, map_sub (algebraMap (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) (C.Oe (D.nd.w i))),
      map_one (algebraMap (D.ntw.Ok (C.twI (D.nd.w i)) (C.k' (D.nd.w i))) (C.Oe (D.nd.w i))),
      map_sub (algebraMap (C.Oe (D.nd.w i)) (FractionRing (C.Oe (D.nd.w i)))),
      map_one (algebraMap (C.Oe (D.nd.w i)) (FractionRing (C.Oe (D.nd.w i))))]
    rfl
  have htr0 := normVal_eq_of_places (D.what₂.places.val (D.nd.w i)) (D.nd.embK i) (C.embW (D.nd.w i))
    (D.nd.embK_w i) (C.embW_w (D.nd.w i)) (D.nd.l i) hl1 hl2 hl10 hl20 _ _ _ hx1 hx2
  have htr := htr0.trans (Formalism.MainNotions.TwOe.nval_map (C.Oe_inj (D.nd.w i)) (D.nd.l i) _)
  have htame : Formalism.MainNotions.BlochKatoReduction.Gen.tameVal (D.nd.l i) (KillingConditions.psiW C (D.nd.w i)) (D.nd.plOm.1 v) =
      Formalism.MainNotions.BlochKatoReduction.Gen.tameVal (D.nd.l i) φ (D.nd.plOm.1 v) := by
    unfold KillingConditions.psiW Formalism.MainNotions.BlochKatoReduction.Gen.psiAt
    split_ifs
    · rfl
    · have : (C.psi' (D.nd.w i))⁻¹.comp (D.ntw.art (C.twI (D.nd.w i)) (C.Q (D.nd.w i))) = φ⁻¹ := by
        ext g
        rfl
      rw [this, tameVal_inv_eq]
  have hcyc : ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), ∃ m : ℤ, φ σ = φ γ ^ m :=
    fun σ hσ => GlobalTheory.TameCycChoice.tameCyc D C hT i v hv σ hσ
  rw [lenUnit_quot_eq, zeta_eq_locChar i v hv, htr, hl', htame]
  exact normVal_le_tameVal (D.nd.l i) φ (D.nd.plOm.1 v) γ (D.nd.locNd_chebotarevPlace_mem i v) hcyc
end GlobalTheory.CondTieChoice
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (C : NChoice D), NChTie D C → ∀ i : D.nd.Loc, ∀ v ∈ D.nd.Q i, ((lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {D.nd.zeta i v - 1}) : ℚ) : ℝ) ≤ BlochKatoReduction.Gen.tameVal (D.ntw.l (C.twI (D.nd.w i))) (KillingConditions.psiW C (D.nd.w i)) (D.nd.plOm.1 v) := by
  first | exact @GlobalTheory.CondTieChoice.conductor_le_tameVal | exact GlobalTheory.CondTieChoice.conductor_le_tameVal | (intros; apply GlobalTheory.CondTieChoice.conductor_le_tameVal <;> assumption)
