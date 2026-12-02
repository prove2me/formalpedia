-- Prove2me | solution 1 for UpperTheory.V.Fr.sharp2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:31:43.222182+00:00
-- url     : https://prove2.me/submissions/042bc865-74c6-43c8-878c-b5c429a2bc36

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_b5.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HasObs
import Definitions.hex_ec.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EnnrealVolumeRatioStepCancel
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_KrullDimLtOfNotLeTriangular
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_09.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CmOfRegular
import Definitions.hex_18.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ChainedBot
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
import Theorems.hex_d2.hex_74.Thm_UpperTheory_V_CA_cl_cm
import Theorems.hex_93.hex_cd.Thm_UpperTheory_V_Fr_c1ch
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_bb.hex_19.Thm_UpperTheory_V_Fr_krull_dim_lt_of_not_le_triangular
import Theorems.hex_58.hex_de.Thm_UpperTheory_V_Fr_loc_rho
import Theorems.hex_12.hex_4b.Thm_UpperTheory_V_Fr_pres
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
private theorem ringKrullDim_quotient_eq_quotient_comap_of_surjective' {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (hp : Function.Surjective p) (Q : Ideal B) :
    ringKrullDim (B ⧸ Q) = ringKrullDim (A ⧸ Q.comap p) := by
  have hs : Function.Surjective ((Ideal.Quotient.mk Q).comp p) :=
    Ideal.Quotient.mk_surjective.comp hp
  have hk : RingHom.ker ((Ideal.Quotient.mk Q).comp p) = Q.comap p := by
    ext a
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs).symm,
    ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hk)]
private theorem chained_bot_of_chained_ker_of_surjective {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (hp : Function.Surjective p) (D : ℕ) (h : Chained (RingHom.ker p) D) :
    Chained (⊥ : Ideal B) D := by
  have hmin : (RingHom.ker p).minimalPrimes = Ideal.comap p '' (⊥ : Ideal B).minimalPrimes := by
    rw [← Ideal.comap_minimalPrimes_eq_of_surjective hp]
    rfl
  have hc : ∀ Q ∈ (⊥ : Ideal B).minimalPrimes, Q.comap p ∈ (RingHom.ker p).minimalPrimes :=
    fun Q hQ => hmin ▸ ⟨Q, hQ, rfl⟩
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun Q hQ => ?_, fun P hP Q hQ => ?_⟩
  · rw [ringKrullDim_quotient_eq_quotient_comap_of_surjective' p hp]
    exact h1 _ (hc Q hQ)
  · have key := h2 _ (hc P hP) _ (hc Q hQ)
    rw [← Ideal.map_comap_of_surjective p hp P, ← Ideal.map_comap_of_surjective p hp Q]
    refine Relation.ReflTransGen.lift (Ideal.map p) (fun a b hab => ?_) _ _ key
    obtain ⟨ha, hb, hd⟩ := hab
    rw [hmin] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    show _ ∈ _ ∧ _ ∈ _ ∧ _
    rw [Ideal.map_comap_of_surjective p hp, Ideal.map_comap_of_surjective p hp]
    refine ⟨ha', hb', ?_⟩
    have hsup : (a' ⊔ b').comap p = a'.comap p ⊔ b'.comap p := by
      conv_lhs => rw [← Ideal.map_comap_of_surjective p hp a', ← Ideal.map_comap_of_surjective p hp b',
        ← Ideal.map_sup, Ideal.comap_map_of_surjective p hp]
      exact sup_eq_left.mpr (le_trans (Ideal.comap_mono bot_le) le_sup_left)
    rw [ringKrullDim_quotient_eq_quotient_comap_of_surjective' p hp, hsup]
    exact hd
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ S : Space O F 2, ∀ (x : Ideal S.A) (L : S.Loc x), F.Big C₀ → ¬ S.u.triP ≤ x → Chained (⊥ : Ideal L.R) (2 * F.d + 1) ∧ ∀ P ∈ minimalPrimes L.R, L.ρ.TI P := by
  intro l _ O _ _ _ _ F C₀ hok S x L hbig hx
  obtain ⟨N, N', p, f, hN, hs, hk⟩ := pres hok (Or.inl rfl) S x L
  haveI : IsAdicComplete (maximalIdeal L.O') L.O' := IsCoef.complete (l := l)
  haveI : IsCO L.O' (MvPowerSeries (Fin N) L.O') := co_mvps _ _ _
  have hdim := ((UpperTheory.V.CA.cl_cm).1 L.O' N).2
  have hch : Chained (Ideal.span (Set.range f)) (2 * F.d + 1) := by
    apply c1ch _ N' (2 * F.d + 1) f
    · rw [nilradical_eq_zero, Ideal.zero_eq_bot]
      exact Ideal.bot_prime
    · exact ⟨L.O', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
    · intro i
      have hi : f i ∈ RingHom.ker p := hk ▸ Ideal.subset_span ⟨i, rfl⟩
      exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top p) hi
    · rw [hdim]
      exact le_of_eq (congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (by omega))
  have h1 : Chained (⊥ : Ideal L.R) (2 * F.d + 1) := by
    refine chained_bot_of_chained_ker_of_surjective (p : MvPowerSeries (Fin N) L.O' →+* L.R) hs _ ?_
    rw [← hk] at hch
    exact hch
  refine ⟨h1, fun P hP => ?_⟩
  have hr := (loc_rho hok (Or.inl rfl) S x L).2.2.2 hx
  have hl := (krull_dim_lt_of_not_le_triangular hok (Or.inl rfl) S x L hbig hx).1
  have hPp : P.IsPrime := hP.1.1
  refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide)⟩
  · rw [hr.1, top_le_iff]
    exact hPp.ne_top
  · intro hle
    have hge := h1.1 P hP
    have hmono : ringKrullDim (L.R ⧸ P) ≤ ringKrullDim (L.R ⧸ L.ρ.triM) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    have hlt : ((2 * F.d + 1 + 1 : ℕ) : WithBot ℕ∞) < ((2 * F.d : ℕ) : WithBot ℕ∞) :=
      lt_of_le_of_lt (hge.trans hmono) hl
    have : 2 * F.d + 1 + 1 < 2 * F.d := by exact_mod_cast hlt
    omega
end UpperTheory.V.Fr
