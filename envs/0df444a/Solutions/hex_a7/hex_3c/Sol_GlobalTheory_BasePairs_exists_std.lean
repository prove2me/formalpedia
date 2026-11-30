-- Prove2me | solution 1 for GlobalTheory.BasePairs.exists_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:54:57.261659+00:00
-- url     : https://prove2.me/submissions/c7b01fbe-3445-43cb-86f1-777274f85e0f

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuotOfAdmissible
import Theorems.hex_78.hex_81.Thm_GlobalTheory_BasePairs_exists_chi_reduction
import Theorems.hex_3b.hex_30.Thm_GlobalTheory_BasePairs_exists_eps_reduction
import Theorems.hex_60.hex_ed.Thm_GlobalTheory_BasePairs_crys_tw
import Theorems.hex_74.hex_57.Thm_GlobalTheory_BasePairs_exists_red_sum
import Theorems.hex_33.hex_40.Thm_GlobalTheory_BasePairs_char_props
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_f3.Thm_GlobalTheory_AdmLoc_Full_sumFull
import Theorems.hex_62.hex_15.Thm_GlobalTheory_AdmLoc_SameSS_refl
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_ba.hex_28.Thm_GlobalTheory_BasePairs_IsTrace_isModel
import Theorems.hex_e7.hex_0a.Thm_GlobalTheory_BasePairs_IsTrace_refl
import Theorems.hex_05.hex_3f.Thm_GlobalTheory_BasePairs_IsTrace_trans
import Theorems.hex_23.hex_7e.Thm_GlobalTheory_BasePairs_exists_sum_ind
import Theorems.hex_35.hex_39.Thm_GlobalTheory_BasePairs_isTrace_sum
import Theorems.hex_2a.hex_1f.Thm_GlobalTheory_TopSteps_StdAdm_full_of_equiv
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_TopSteps_StdAdm_isCrysChar_chi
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {k : Type} [Field k] [Algebra O k] {l : ℕ} {R : RingPG k l} {F : DFun R n G}
    {r₀ : ℕ} {D : TopData n r₀}
    {RN : ∀ (T : LocLat G Qp LL O) (A : Ob k G), (↥T.L.T →ₗ[O] (Fin A.m → k)) → Lats k n A.m → Prop}
variable [IsTopologicalRing LL] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
  (hθ : IsCrysChar PD emb Γ.χ₁⁻¹ fun i => -D.w i)
  (hk : Function.Surjective (algebraMap O k) ∧ ∀ x, algebraMap O k x = 0 ↔ Γ.lam ∣ x) (hlam : Irreducible Γ.lam)
  (hsum : StdAdm.SumRule PD emb O) (htw : StdAdm.TwistRule PD emb O)
  (hobj : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q, Onto T A q → F.Obj A)
  (hex : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∃ N : Lats k n A.m, RN T A q N ∧ ∀ i, IsLat (N i))
  (habc : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ w w' : ZMod n → ℕ, (∀ i, ∀ u ∈ U i, -(w i : ℤ) ≤ u ∧ u ≤ w' i) →
    ABC (F.D A) (fun i => w i) (fun i => w' i) N)
  (hsen : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ i x, sen ((F.D A).γ i) (N i) x = resCount (U i) 0 x)
  (hpoly : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ (i : ZMod n) (s : ℕ),
    (∀ u ∈ U i, ∀ a : ℕ, a < s → (l : ℤ) ∣ (a : ℤ) - u → (a : ℤ) = u) → EPoly ((F.D A).γ i) (N i) s)
  (hrk : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ a : ZMod n → ℤ, A.m = 1 → (∀ i, U i = {a i}) →
    ∀ i, pull ((F.D A).φ i) (N (i - 1)) = sh (a i) (N i))
  (hadd : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ (T' : LocLat G Qp LL O) (A' : Ob k G) q' (U' : ZMod n → Multiset ℤ),
    Onto T' A' q' → KerIs Γ.lam q' → CrysWith PD emb T'.ρ U' →
    ∀ (Z : LocLat G Qp LL O) (C : Ob k G) r (V : ZMod n → Multiset ℤ),
    Onto Z C r → KerIs Γ.lam r → CrysWith PD emb Z.ρ V →
    ∀ (f : LatHom T.L Z.L) (g : LatHom T'.L Z.L) (a : (Fin A.m → k) →ₗ[k] (Fin C.m → k))
    (b : (Fin A'.m → k) →ₗ[k] (Fin C.m → k)), Function.Bijective (f.f.coprod g.f) →
    (∀ z ∈ Z.L.T, ∃ x ∈ T.L.T, ∃ y ∈ T'.L.T, z = f.f x + g.f y) → IsHom A C a → IsHom A' C b →
    (∀ (x : ↥T.L.T) (x' : ↥Z.L.T), (x' : Z.V) = f.f x → r x' = a (q x)) →
    (∀ (x : ↥T'.L.T) (x' : ↥Z.L.T), (x' : Z.V) = g.f x → r x' = b (q' x)) →
    ∀ (N : Lats k n A.m) (N' : Lats k n A'.m) (L : Lats k n C.m), RN T A q N → RN T' A' q' N' → RN Z C r L →
    ∀ i, L i = F.push A C a N i ⊔ F.push A' C b N' i)
set_option linter.unusedSectionVars false
include hθ hk hlam hsum htw hobj hex habc hsen hpoly hrk hadd
namespace GlobalTheory.BasePairs
theorem _root_.solution (hD : IsTopGal PD emb D Γ) (hε : IsCrysChar PD emb Γ.ε fun _ => -1)
    {A₀ : Ob k G} {q₀ N₀} (h₀ : Red Γ RN (tw hθ Γ.T₀) A₀ q₀ N₀) (ω : G →* kˣ)
    (hω : ∀ g, (ω g : k) = algebraMap O k (Γ.ε g)) :
    IsModel F (Base RN hθ) A₀ N₀ ∧ ∀ e : ℤ, ∃ N : Lats k n 1,
      (-1 ≤ e → F.Obj (chr (ω ^ (-e))) ∧ ∀ i, IsLat (N i) ∧ CondC ((F.D (chr (ω ^ (-e)))).γ i) (N i) ∧
        pull ((F.D (chr (ω ^ (-e)))).φ i) (N (i - 1)) = sh e (N i) ∧
        ∀ x, sen ((F.D (chr (ω ^ (-e)))).γ i) (N i) x = resCount {e} 0 x) ∧
      (0 ≤ e → e < D.t → IsModel F (Base RN hθ) (chr (ω ^ (-e))) N) := by
  have hinj := IsFractionRing.injective O LL
  have hχ := StdAdm.isCrysChar_chi hinj htw hD.2.2.1 hε
  let X : ℕ → LocLat G Qp LL O := fun c => charLat Qp hinj _ (hχ c).1
  have hX₀ : ∀ c : ℕ, CrysWith PD emb (X c).ρ fun i => {D.w i + c} := fun c => (hχ c).2
  have hX : ∀ c : ℕ, CrysWith PD emb (tw hθ (X c)).ρ fun _ => {(c : ℤ)} := fun c => by
    have h := crys_tw htw hθ (T := X c) (hX₀ c)
    simpa using h
  have hXr : ∀ c : ℕ, ∃ q N, Red Γ RN (tw hθ (X c)) (chr (ω ^ (-(c : ℤ)))) q N := fun c => by
    obtain ⟨q, hq, hK⟩ := exists_chi_reduction (Qp := Qp) hinj hk.1 hk.2 hθ.1 c (hχ c).1 ω hω
    obtain ⟨N, hN, -⟩ := hex (tw hθ (X c)) (chr (ω ^ (-(c : ℤ)))) q _ hq hK (hX c)
    exact ⟨q, N, hq, hK, hN⟩
  choose q N hr using hXr
  obtain ⟨T, e, hT, ⟨C, r, L, hL, t0, t1⟩, he⟩ := exists_sum_ind hinj hsum hD.2.1 hχ
    (fun j T => ∃ C r L, Red Γ RN (tw hθ T) C r L ∧ IsTrace F A₀ N₀ C L ∧
      ∀ c : ℕ, c < j → IsTrace F (chr (ω ^ (-(c : ℤ)))) (N c) C L)
    ⟨A₀, q₀, N₀, h₀, IsTrace.refl F A₀ (hobj _ _ _ h₀.1) N₀, fun c hc => absurd hc (Nat.not_lt_zero c)⟩
    (fun j T hT ⟨C, r, L, hL, t0, t1⟩ => by
      obtain ⟨C', r', a, b, ha, hb, hab, hL'⟩ :=
        exists_red_sum hθ hk hlam hsum htw hobj hex habc hsen hpoly hrk hadd (T := T) (T' := X j) hT (hX₀ j) hL (hr j)
      have hC' := hobj _ _ _ hL'.1
      obtain ⟨s0, s1⟩ := isTrace_sum F _ _ C' a b hC' ha hb hab L (N j)
      refine ⟨C', r', _, hL', t0.trans hC' s0, fun c hc => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
      · exact (t1 c hc).trans hC' s0
      · exact s1) D.t
  have hB : Base RN hθ C L := ⟨1, T, r, (StdAdm.full_of_equiv hlam T e hT he).sumFull, hL⟩
  have hC' := hobj _ _ _ hL.1
  refine ⟨t0.isModel hC' hB, fun e => ?_⟩
  rcases le_or_gt 0 e with he | he
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le he
    exact ⟨N c, fun _ => ⟨hobj _ _ _ (hr c).1, char_props hθ hk hlam hsum htw hobj hex habc hsen hpoly hrk hadd (hX c) (hr c)⟩,
      fun _ hc => (t1 c (by exact_mod_cast hc)).isModel hC' hB⟩
  · obtain ⟨q', hq, hK⟩ := exists_eps_reduction (Qp := Qp) hinj hk.1 hk.2 hε.1 ω hω
    let Y : LocLat G Qp LL O := charLat Qp hinj _ hε.1
    have hY : CrysWith PD emb Y.ρ fun _ => {-1} := hε.2
    obtain ⟨N', hN, -⟩ := hex Y (chr (ω ^ (-(-1 : ℤ)))) q' _ hq hK hY
    refine ⟨N', fun h => ?_, fun h => absurd h (not_le.2 he)⟩
    obtain rfl : e = -1 := by omega
    exact ⟨hobj Y _ _ hq, char_props hθ hk hlam hsum htw hobj hex habc hsen hpoly hrk hadd (T := Y) hY ⟨hq, hK, hN⟩⟩
end GlobalTheory.BasePairs
