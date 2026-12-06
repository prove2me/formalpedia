-- Prove2me | solution 1 for GlobalTheory.AdTh.SplitClass.om_reads_projA
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:54:15.939642+00:00
-- url     : https://prove2.me/submissions/3a013113-3f10-4494-8408-f2d27e8dcf7f

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_27.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassicallyStatement
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicVacuumReadsMultipleClassicalVacuumStatement
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_29.hex_d8.Thm_GlobalTheory_AdTh_LatOf_isLatOf_tens
import Theorems.hex_0e.hex_51.Thm_GlobalTheory_AdTh_SplitClass_alg_parts
import Theorems.hex_1e.hex_bf.Thm_GlobalTheory_AdTh_SplitClass_conj_std
import Theorems.hex_a8.hex_27.Thm_GlobalTheory_AdTh_SplitClass_exists_conj
import Theorems.hex_4f.hex_87.Thm_GlobalTheory_AdTh_SplitClass_exists_detAt
import Theorems.hex_03.hex_74.Thm_GlobalTheory_AdTh_SplitClass_exists_part
import Theorems.hex_48.hex_b8.Thm_GlobalTheory_AdTh_SplitClass_hLat_split
import Theorems.hex_20.hex_85.Thm_GlobalTheory_AdTh_SplitClass_latO_move
import Theorems.hex_ae.hex_3c.Thm_GlobalTheory_AdTh_SplitClass_mt_inj
import Theorems.hex_4a.hex_6a.Thm_GlobalTheory_AdTh_SplitClass_projA_smul
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_AdTh_SplitClass_projA_vac
import Theorems.hex_58.hex_63.Thm_GlobalTheory_AdTh_SplitClass_proj_step
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_AdTh_SplitClass_suppAt_iff
import Theorems.hex_84.hex_f9.Thm_GlobalTheory_AdTh_SplitClass_tens_le
import Theorems.hex_bc.hex_f9.Thm_GlobalTheory_AdTh_VacProj_mem_vset
import Theorems.hex_59.hex_00.Thm_GlobalTheory_AdTh_reads_linear_injective
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_Member_coe_selfDualLatticeInFrameCoordinates_eq
import Theorems.hex_af.hex_d4.Thm_GlobalTheory_MovedLat_hLat_one
import Theorems.hex_c6.hex_60.Thm_GlobalTheory_MovedLat_isSelfDualC_hLat
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_bb.hex_c6.Thm_GlobalTheory_T_adelicVacuum_reads_multiple_classicalVacuum
import Theorems.hex_36.hex_61.Thm_GlobalTheory_T_weilDatum_split_place_reads_theta_classically
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_WeilVacMove_isVacO_om
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000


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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open Formalism.IndefR
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsPair ψ θ V W χV χW om → ∀ (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (Λ₁ : Lt D.host.E V.rank) (L : Lt D.host.E r), (ΛV : Set (Fin V.rank → D.host.E)) = L0c D V → IsSelfDualC V ΛV → IsSelfDualC W ΛW → (ΛV : Set (Fin V.rank → D.host.E)) = (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E)) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ φ : TF V.rank g, Reads θ V W hr X bas idx f φ x → ∀ (e : AE D) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (h : GA D V) (y : (AE D)ˣ), IsIdemSum e P → SuppAt e V h → IsDetAt e V h y → (∀ v : Fin V.rank → D.host.E, v ∈ Λ₁ ↔ (fun j => star (v j)) ∈ (Formalism.IndefR.Bridge.hLat V (Formalism.IndefR.FWT.fin V h))) → Reads θ V W hr X bas idx (om (h, 1) f) ((((χW y : Circle) : ℂ)⁻¹ * (Real.sqrt ((((Λ₁ ⊓ Formalism.L2.Pj.stdLat D.host.E V.rank).toAddSubgroup.addSubgroupOf Λ₁.toAddSubgroup).index : ℝ) ^ r) : ℂ)) • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) φ) x := by
  intro D ψ θ V W χV χW om hP r g hr X bas idx hX hs H hH ΛV ΛW Λ₁ L hV0 hV hW hstd hL x s hx hinv f hf φ hφ
    e P h y he hsupp hdet hΛ₁
  have hV1 : Bridge.hLat V (FWT.fin V 1) = ΛV := by
    have : FWT.fin V 1 = 1 := map_one (finHom V).rangeRestrict
    rw [this, MovedLat.hLat_one]
    exact SetLike.coe_injective ((GlobalTheory.Member.coe_selfDualLatticeInFrameCoordinates_eq V).trans hV0.symm)
  have hVs : ΛV = Formalism.L2.Pj.stdLat D.host.E V.rank := SetLike.coe_injective hstd
  set S := Formalism.L2.Pj.stdLat D.host.E V.rank with hS
  have hS1 : ∀ v : Fin V.rank → D.host.E, v ∈ S ↔ (fun j => star (v j)) ∈ Bridge.hLat V (FWT.fin V 1) := fun v => by
    rw [hV1, hVs]; exact conj_std v
  have hw0 : (H.w0 : D.host.E) + cc (H.w0 : D.host.E) = 1 := by
    have h1 : 2 * (H.w0 : D.host.E) = 1 + D.host.sqrtMinusD := by
      rw [← hH]; exact congrArg Subtype.val H.two_weight_eq_one_add_root
    have h2 := congrArg star h1
    rw [star_mul', star_add, star_one, star_ofNat, SplitIdem.star_eq_conj D D.host.sqrtMinusD,
      D.host.conj_sqrtMinusD] at h2
    change _ + star (H.w0 : D.host.E) = 1
    linear_combination (1 / 2 : D.host.E) * h1 + (1 / 2 : D.host.E) * h2
  have hlat : ∀ (k : GA D V) (Λ : Lt D.host.E V.rank),
      (∀ v : Fin V.rank → D.host.E, v ∈ Λ ↔ (fun j => star (v j)) ∈ Bridge.hLat V (FWT.fin V k)) →
      SelfD X L ∧ Λ ∈ Vset D.host.E V.rank 1 := fun k Λ hΛ => by
    obtain ⟨-, a, b, c⟩ := LatOf.isLatOf_tens D ψ θ V W r g hr X bas idx hP.weil.std hP.inf hP.std hP.even hX hs _ ΛW Λ L
      (MovedLat.isSelfDualC_hLat V _) hW hΛ hL
    exact ⟨a, VacProj.mem_vset ⟨Λ⟩ b c⟩
  have hLs := (hlat 1 S hS1).1
  have hgood : ∀ Λ ∈ Vset D.host.E V.rank 1, TensVac.Good X (H.w0 : D.host.E) (tens Λ L) := fun Λ hΛ => by
    obtain ⟨a1, a2, a3, -⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hP.even _
      H.w0.isIntegral_coe hw0 L hLs 1 _ hΛ
    exact ⟨a1, a2, a3⟩
  have hidx : ∀ Λ ∈ Vset D.host.E V.rank 1, ∀ Λ' ∈ Vset D.host.E V.rank 1,
      (((Λ ⊓ Λ').toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index : ℝ) ^ r = ((tens Λ' L).relIndex (tens Λ L) : ℝ) := by
    intro Λ hΛ Λ' hΛ'
    obtain ⟨-, -, -, -, -, a4⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hP.even _
      H.w0.isIntegral_coe hw0 L hLs 1 _ hΛ
    rw [a4 _ hΛ', ← AddSubgroup.inf_relIndex_left, Nat.cast_pow]
    rfl
  have hSv := (hlat 1 S hS1).2
  obtain ⟨v, hv, -⟩ := (hgood S hSv).vac hs
  obtain ⟨κ, -, hκ⟩ := GlobalTheory.T.adelicVacuum_reads_multiple_classicalVacuum D ψ θ V W r g hr X bas idx hP.weil.std hP.inf hP.std hP.even hX hs H hH ΛV ΛW S L
    hP.sigV hP.sigW hV hW (hV1 ▸ hS1) hL x s hx hinv f hf v hv
  obtain rfl : φ = κ • v := (reads_linear_injective D ψ θ V W r g hr X bas idx hP.weil.std hP.inf hP.std hP.even hX hs
    x hx f f _ _ hφ hκ).2.1 rfl
  rw [hidx _ (hlat h Λ₁ hΛ₁).2 _ hSv]
  obtain ⟨ι, Q, es, h1, h2, rfl⟩ := PlaceModelSum.isOrthSum_of_isIdemSum he
  have h3 := he.2
  clear he
  induction Q using Finset.induction_on generalizing h y Λ₁ with
  | empty =>
    rw [Finset.sum_empty] at hsupp hdet
    obtain rfl : h = 1 := mt_inj (by
      have := (suppAt_iff _ _ _).1 hsupp
      rw [RingHom.map_zero, add_zero, zero_smul, eq_comm, sub_eq_zero] at this
      exact this)
    obtain rfl : y = 1 := Units.ext (by
      have : (y : AE D) = _ := hdet
      rw [this, zero_mul, zero_add, sub_zero, Units.val_one])
    obtain rfl : Λ₁ = S := Submodule.ext fun v => (hΛ₁ v).trans (hS1 v).symm
    have e1 : om (1, 1) f = f := by
      rw [show ((1, 1) : GA D V × GA D W) = 1 from rfl, map_one]; rfl
    rw [e1, AddSubgroup.relIndex_self, map_one, projA_smul idx hs hP.even (hgood _ hSv) _ hv.1,
      projA_vac idx hs hP.even (hgood _ hSv) hv]
    simpa using hφ
  | insert i Q hi ih =>
    rw [Finset.sum_insert hi] at hsupp hdet h3
    have hsp := h1 i (Finset.mem_insert_self _ _)
    have h1' : ∀ j ∈ Q, IsSplitIdem D (es j) := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h2' : ∀ j ∈ Q, ∀ k ∈ Q, k ≠ j → es j * es k = 0 := fun j hj k hk =>
      h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have o4 : (∑ j ∈ Q, es j) * (∑ j ∈ Q, es j) = ∑ j ∈ Q, es j :=
      PlaceModelSum.IsOrthSum.idem ⟨ι, Q, es, h1', h2', rfl⟩
    have o7 : es i * ∑ j ∈ Q, es j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h2 i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        fun hji => hi (hji ▸ hj)
    set a := es i with ha
    set a' := ∑ j ∈ Q, es j with ha'
    have o1 : a * a = a := hsp.1
    have o3 : a * cA D a = 0 := hsp.2.1
    have o2 : cA D a * cA D a = cA D a := by rw [← RingHom.map_mul, o1]
    have o5 : cA D a' * cA D a' = cA D a' := by rw [← RingHom.map_mul, o4]
    have o8 : cA D a * cA D a' = 0 := by rw [← RingHom.map_mul, o7, RingHom.map_zero]
    rw [RingHom.map_add] at h3
    have o9 : a * cA D a' = 0 := by
      linear_combination (a * cA D a') * h3 - (cA D a' * (cA D a + cA D a')) * o1 -
        (cA D a' * (cA D a + cA D a')) * o7 - a * o8 - a * o5
    have o10 : cA D a * a' = 0 := by
      have := congrArg (cA D) o9
      rwa [RingHom.map_mul, cA_cA, RingHom.map_zero] at this
    have o6 : a' * cA D a' = 0 := by linear_combination h3 - o3 - o9 - o10
    have hε : (a + cA D a) * (a + cA D a) = a + cA D a := by linear_combination o1 + o2 + 2 * o3
    have hcε : cA D (a + cA D a) = a + cA D a := by rw [RingHom.map_add, cA_cA, add_comm]
    obtain ⟨h₀, e₀⟩ := exists_part V hε hcε h
    obtain ⟨h', e'⟩ := exists_part V (ε := 1 - (a + cA D a)) (by linear_combination hε)
      (by rw [RingHom.map_sub, RingHom.map_one, hcε]) h
    have hsupp' := (suppAt_iff _ _ _).1 hsupp
    rw [RingHom.map_add] at hsupp'
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := alg_parts o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 hsupp' e₀ e'
    obtain ⟨y₀, hy₀⟩ := exists_detAt V o1 h₀
    obtain ⟨y', hy'⟩ := exists_detAt V o4 h'
    obtain rfl : y = y₀ * y' := Units.ext (by
      rw [Units.val_mul, show (y : AE D) = _ from hdet, show (y₀ : AE D) = _ from hy₀, show (y' : AE D) = _ from hy', b4])
    have hsplit := hLat_split V hsp b5 b6
    clear e₀ e' b4 b5 b6 hsupp' hsupp hdet
    obtain rfl : h = h₀ * h' := mt_inj (b1.trans (AdelicLatMove.mt_mul V h₀ h').symm)
    obtain ⟨Λ', hΛ'⟩ := exists_conj (Bridge.hLat V (FWT.fin V h'))
    have ih' := ih Λ' h' y' hΛ' h1' h2' ((suppAt_iff _ _ _).2 b3) hy' o6
    have hmv := latO_move V W ΛW h' 1
    rw [mul_one, hV1] at hmv
    have hvac := WeilVacMove.isVacO_om D ψ θ V W χV χW om hP.weil hP.inf (fun _ => 1) (fun _ => 1) s s _ _ _ _ h' 1
      (fun τ => by rw [Matrix.one_mul, Matrix.mul_one]) (fun τ => by
        have : compAt θ τ (Formalism.L2.Theta.mt W 1) = 1 := by
          rw [AdelicLatMove.mt_one]
          exact Matrix.map_one _ (RingHom.map_zero ((θ τ).comp (infPart D))) (RingHom.map_one ((θ τ).comp (infPart D)))
        rw [this, Matrix.one_mul, Matrix.mul_one]) hmv f hf
    have hc := GlobalTheory.T.weilDatum_split_place_reads_theta_classically D ψ θ V W χV χW om hP r g hr X bas idx hX hs H hH _ ΛW _ Λ' Λ₁ L
      (MovedLat.isSelfDualC_hLat V _) (MovedLat.isSelfDualC_hLat V _) hW hΛ' hΛ₁ hL x s hx hinv _ hvac _ ih' a h₀ y₀ hsp
      ((suppAt_iff _ _ _).2 b2) hy₀ (latO_move V W ΛW h₀ h')
    have hle : tens Λ' L ≤ (tens Λ' L ⊓ tens S L) ⊔ (tens Λ' L ⊓ tens Λ₁ L) := tens_le L fun u hu => by
      obtain ⟨t, t1, t2, t3⟩ := hsplit _ ((hΛ' u).1 hu)
      refine ⟨fun j => star (t j), (hS1 _).2 ?_, (hΛ' _).2 ?_, (hΛ₁ _).2 ?_⟩
      · simpa only [star_star] using t1
      · simpa only [star_star] using t2
      · convert t3 using 1
        funext j
        simp only [Pi.sub_apply, star_sub, star_star]
    rw [hidx _ (hlat _ Λ₁ hΛ₁).2 _ (hlat _ Λ' hΛ').2, proj_step idx hs hP.even (hgood _ hSv) (hgood _ (hlat _ Λ' hΛ').2)
      (hgood _ (hlat _ Λ₁ hΛ₁).2) hle hv] at hc
    have e1 : om (h₀ * h', 1) f = om (h₀, 1) (om (h', 1) f) := by
      rw [show ((h₀ * h', 1) : GA D V × GA D W) = (h₀, 1) * (h', 1) from Prod.ext rfl (mul_one _).symm, map_mul]; rfl
    rw [e1, map_mul, Circle.coe_mul, mul_inv]
    exact hc
