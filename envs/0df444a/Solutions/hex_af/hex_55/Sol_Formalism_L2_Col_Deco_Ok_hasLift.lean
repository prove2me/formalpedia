-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.hasLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:44.350466+00:00
-- url     : https://prove2.me/submissions/8274b13e-8ef2-43f0-b2b3-4e31140ff525

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Theorems.hex_8e.hex_e7.Thm_Formalism_L2_Col_Deco_Ok_be_sum
import Theorems.hex_88.hex_e8.Thm_Formalism_L2_Col_yInt_smul_mem
import Theorems.hex_b9.hex_d3.Thm_Formalism_L2_Col_Deco_Ok_be_int_smul
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (w : SG) : d.HasLift w := by
  classical
  haveI : w.1.asIdeal.IsPrime := w.1.isPrime
  choose y hyN hyb using fun i : Fin n => hd.be_surj w (Pi.single i 1)
  have hNat : ∀ z ∈ d.N, z ∈ d.at w.1 := fun z hz => by
    show ∃ t ∈ w.1.asIdeal.primeCompl, t • z ∈ d.N
    exact ⟨1, w.1.asIdeal.primeCompl.one_mem, by rwa [one_smul]⟩
  have hat : ∀ z : Sp E n, z ∈ d.at w.1 ↔ ∃ t : 𝓞 E, t ∉ w.1.asIdeal ∧ t • z ∈ d.N := by
    intro z
    show (∃ t ∈ w.1.asIdeal.primeCompl, t • z ∈ d.N) ↔ _
    simp only [Ideal.mem_primeCompl_iff]
  have hstd : ∀ x : Sp E n, x ∈ stdAt E n w.1 ↔ ∃ t : 𝓞 E, t ∉ w.1.asIdeal ∧
      ∃ b : Fin n → 𝓞 E, ∀ i, algebraMap (𝓞 E) E (b i) = algebraMap (𝓞 E) E t * x i := by
    intro x
    show (∃ t ∈ w.1.asIdeal.primeCompl, t • x ∈ stdLat E n) ↔ _
    simp only [stdLat, Submodule.mem_pi, Set.mem_univ, true_implies, forall_const, Submodule.mem_one,
      Pi.smul_apply, Algebra.smul_def, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨t, ht, h⟩
      choose b hb using h
      exact ⟨t, ht, b, hb⟩
    · rintro ⟨t, ht, b, hb⟩
      exact ⟨t, ht, fun i => ⟨b i, hb i⟩⟩
  let g : Sp E n →ₗ[E] Sp E n :=
    { toFun := fun x => ∑ i, x i • y i
      map_add' := fun x x' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hg : ∀ x, g x = ∑ i, x i • y i := fun x => rfl
  let L : Submodule (𝓞 E) (Sp E n) := Submodule.span (𝓞 E) (Set.range y)
  have hneg : ∀ v ∈ d.at w.1, d.be w (-v) = -d.be w v := fun v hv => by
    simpa using hd.be_smul w (-1) v hv
  have hN1 : d.N ≤ L ⊔ w.1.asIdeal • d.N := by
    intro z hz
    choose a ha using fun i => Ideal.Quotient.mk_surjective (I := w.1.asIdeal) (d.be w z i)
    have hsN : (∑ i, a i • y i) ∈ d.N := Submodule.sum_mem _ fun i _ => d.N.smul_mem _ (hyN i)
    have hL : (∑ i, a i • y i) ∈ L :=
      Submodule.sum_mem _ fun i _ => L.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hbe : d.be w (∑ i, a i • y i) = d.be w z := by
      rw [hd.be_sum w _ _ (fun i _ => hNat _ (d.N.smul_mem _ (hyN i)))]
      have e : ∀ i, d.be w (a i • y i) = Ideal.Quotient.mk w.1.asIdeal (a i) • Pi.single i 1 := fun i => by
        rw [hd.be_smul w _ _ (hNat _ (hyN i)), hyb]
      simp only [e]
      funext j
      simp [Finset.sum_apply, Pi.single_apply, ha]
    have hker : z - ∑ i, a i • y i ∈ w.1.asIdeal • d.N := by
      refine hd.be_ker w _ (d.N.sub_mem hz hsN) ?_
      rw [sub_eq_add_neg, hd.be_add w _ (hNat _ hz) _ (hNat _ (d.N.neg_mem hsN)), hneg _ (hNat _ hsN), hbe]
      simp
    exact Submodule.mem_sup.mpr ⟨_, hL, _, hker, by abel⟩
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul w.1.asIdeal
    (d.N.map L.mkQ) (hd.lat.fg.map _) (by
      calc d.N.map L.mkQ ≤ (L ⊔ w.1.asIdeal • d.N).map L.mkQ := Submodule.map_mono hN1
        _ = w.1.asIdeal • d.N.map L.mkQ := by
          rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_smul''])
  have hrN : ∀ z ∈ d.N, r • z ∈ L := fun z hz => by
    have h0 := hr (L.mkQ z) (Submodule.mem_map_of_mem hz)
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have hrP : r ∉ w.1.asIdeal := fun h =>
    w.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using w.1.asIdeal.sub_mem h hr1))
  have hr0 : algebraMap (𝓞 E) E r ≠ 0 := fun h0 => hrP (by
    have : r = 0 := IsFractionRing.injective (𝓞 E) E (by rw [h0, map_zero])
    rw [this]
    exact Ideal.zero_mem _)
  have hLg : ∀ v ∈ L, ∃ c : Fin n → 𝓞 E, v = g (fun i => algebraMap (𝓞 E) E (c i)) := fun v hv => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := 𝓞 E)).mp hv
    refine ⟨c, ?_⟩
    rw [hg, ← hc]
    simp only [algebraMap_smul]
  have hNg : ∀ z ∈ d.N, ∃ c : Fin n → 𝓞 E,
      z = g ((algebraMap (𝓞 E) E r)⁻¹ • fun i => algebraMap (𝓞 E) E (c i)) := fun z hz => by
    obtain ⟨c, hc⟩ := hLg _ (hrN z hz)
    refine ⟨c, ?_⟩
    rw [map_smul, ← hc, ← algebraMap_smul E r z, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hd.lat.span_eq_top, Submodule.span_le]
    intro z hz
    obtain ⟨c, hc⟩ := hNg z hz
    exact LinearMap.mem_range.mpr ⟨_, hc.symm⟩
  have hinj : Function.Injective g := LinearMap.injective_iff_surjective.mpr hsurj
  refine ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ?_, fun x hx => ?_⟩
  · show g x ∈ d.at w.1 ↔ x ∈ stdAt E n w.1
    constructor
    · intro hgx
      obtain ⟨t, ht, htN⟩ := (hat _).mp hgx
      rw [← LinearMap.map_smul_of_tower g t x] at htN
      obtain ⟨c, hc⟩ := hNg _ htN
      have e := hinj hc
      refine (hstd x).mpr ⟨r * t, fun h => (w.1.isPrime.mem_or_mem h).elim hrP ht, c, fun i => ?_⟩
      have hi := congr_fun e i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def] at hi
      rw [map_mul, mul_assoc, hi, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    · intro hx
      obtain ⟨t, ht, b, hb⟩ := (hstd x).mp hx
      refine (hat _).mpr ⟨t, ht, ?_⟩
      have e : t • x = fun i => algebraMap (𝓞 E) E (b i) := by
        funext i
        rw [Pi.smul_apply, Algebra.smul_def, hb]
      rw [← LinearMap.map_smul_of_tower g t x, hg, e]
      exact Submodule.sum_mem _ fun i _ => by
        simp only [algebraMap_smul]
        exact d.N.smul_mem _ (hyN i)
  · show d.be w (g x) = redV w.1 x
    rw [hg]
    obtain ⟨t, ht, b, hb⟩ := (hstd x).mp hx
    have hint : ∀ i, IntAt w.1 (x i) := fun i => ⟨b i, t, ht, (hb i).symm⟩
    rw [hd.be_sum w _ _ (fun i _ => yInt_smul_mem (hint i) (hNat _ (hyN i)))]
    have e : ∀ i, d.be w (x i • y i) = redP w.1 (x i) • Pi.single i 1 := fun i => by
      rw [hd.be_int_smul w (hint i) (hNat _ (hyN i)), hyb]
    simp only [e]
    funext j
    simp [Finset.sum_apply, Pi.single_apply, redV]
end Deco.Ok
end Formalism.L2.Col
